plugins {
    id("com.android.library")
    `maven-publish`
}

// AGP 9 compiles Kotlin itself. AGP 8, and AGP 9 with built-in Kotlin
// turned off, need the Kotlin Android plugin from the app's classpath.
if (extensions.findByName("kotlin") == null) {
    apply(plugin = "org.jetbrains.kotlin.android")
}

// The repository root, whose Cargo workspace builds the C ABI.
val repositoryRoot: File = projectDir.resolve("../../..").canonicalFile
val cargoTarget = repositoryRoot.resolve("target")
val cAbiInclude = repositoryRoot.resolve("crates/anon-rpc-c-abi/include")

// The Rust target of each Android ABI the library supports.
val supportedRustTargets = mapOf(
    "arm64-v8a" to "aarch64-linux-android",
    "armeabi-v7a" to "armv7-linux-androideabi",
    "x86" to "i686-linux-android",
    "x86_64" to "x86_64-linux-android",
)

// The ABIs to build: all of them, or those a React Native app names in its
// `reactNativeArchitectures` property, as `-PreactNativeArchitectures=x86_64`.
val rustTargets: Map<String, String> =
    (findProperty("reactNativeArchitectures") as String?)
        ?.split(",")
        ?.map(String::trim)
        ?.let { abis ->
            supportedRustTargets.filterKeys(abis::contains).ifEmpty {
                throw GradleException(
                    "reactNativeArchitectures names none of the ABIs anon-rpc supports: ${supportedRustTargets.keys}",
                )
            }
        }
        ?: supportedRustTargets

android {
    namespace = "anonrpc"
    compileSdk = 36
    ndkVersion = "30.0.16248370"

    defaultConfig {
        minSdk = 23
        // Consumers compile against any SDK level, as AGP 8 declared; AGP 9
        // would otherwise require the library's compileSdk.
        aarMetadata { minCompileSdk = 1 }
        testInstrumentationRunner = "androidx.test.runner.AndroidJUnitRunner"
        ndk { abiFilters += rustTargets.keys }
        externalNativeBuild {
            cmake {
                arguments += listOf(
                    "-DANON_RPC_TARGET_DIR=$cargoTarget",
                    "-DANON_RPC_INCLUDE_DIR=$cAbiInclude",
                    "-DANDROID_SUPPORT_FLEXIBLE_PAGE_SIZES=ON",
                )
            }
        }
    }

    externalNativeBuild {
        cmake {
            path = file("src/main/cpp/CMakeLists.txt")
            version = "4.1.2"
        }
    }

    // The worker host and wire tests run on the host JVM and on a device,
    // with the anon-rpc crate's worker fixtures, the wire conformance cases
    // and ct-base64's known answers as resources. The local server they
    // run against is in src/testSupport, which the OkHttp adapter's tests
    // share.
    sourceSets {
        for (name in listOf("test", "androidTest")) {
            getByName(name) {
                kotlin.directories += listOf("src/sharedTest/kotlin", "src/testSupport/kotlin")
                resources.directories += repositoryRoot.resolve("crates/anon-rpc/src/tests/fixtures").path
                resources.directories += repositoryRoot.resolve("crates/anon-rpc-wire/conformance").path
                resources.directories += repositoryRoot.resolve("libs/ct/vectors").path
            }
        }
    }

    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }

    publishing {
        singleVariant("release")
    }
}

configure<org.jetbrains.kotlin.gradle.dsl.KotlinAndroidProjectExtension> {
    // Consumers compile against Kotlin 2.2: the metadata, the API surface,
    // and the kotlin-stdlib the POM declares.
    coreLibrariesVersion = "2.2.21"
    compilerOptions {
        languageVersion.set(org.jetbrains.kotlin.gradle.dsl.KotlinVersion.KOTLIN_2_2)
        apiVersion.set(org.jetbrains.kotlin.gradle.dsl.KotlinVersion.KOTLIN_2_2)
        jvmTarget.set(org.jetbrains.kotlin.gradle.dsl.JvmTarget.JVM_17)
        // The library's own sources use its wire codec.
        optIn.add("anonrpc.AnonRpcWireApi")
    }
}

// The release AAR as io.0xbow:anon-rpc-rs, which the React Native package
// bundles: `publishReleasePublicationToBundleRepository` writes it to the
// Maven repository directory `anonRpcRepository` names, at version
// `anonRpcVersion`.
publishing {
    publications {
        register<MavenPublication>("release") {
            groupId = "io.0xbow"
            artifactId = "anon-rpc-rs"
            version = findProperty("anonRpcVersion") as String?
            afterEvaluate { from(components["release"]) }
            pom {
                url = "https://0xbow-io.github.io/anon-rpc-rs/packages/kotlin/"
                licenses {
                    license {
                        name = "MIT License"
                        url = "https://opensource.org/license/mit"
                    }
                }
            }
        }
    }
    repositories {
        maven {
            name = "bundle"
            url = uri(findProperty("anonRpcRepository") ?: layout.buildDirectory.dir("repository"))
        }
    }
}

// gradle.lockfile pins what the library and its tests resolve, so that
// `cargo xtask audit` checks those versions against the advisory databases.
// Refresh it with `gradle -p packages/kotlin :anon-rpc:dependencies
// --write-locks` after changing a dependency.
val lockedConfigurations = setOf(
    "releaseCompileClasspath",
    "releaseRuntimeClasspath",
    "debugUnitTestRuntimeClasspath",
    "debugAndroidTestRuntimeClasspath",
)
configurations.matching { it.name in lockedConfigurations }.configureEach {
    resolutionStrategy.activateDependencyLocking()
}

dependencies {
    implementation("org.jetbrains.kotlinx:kotlinx-coroutines-android:1.10.2")

    testImplementation("junit:junit:4.13.2")
    // Android's org.json, which the host JVM lacks.
    testImplementation("org.json:json:20260814")

    androidTestImplementation("androidx.test.ext:junit:1.3.0")
    androidTestImplementation("androidx.test:runner:1.7.0")
}

// The static C ABI library for each Android ABI, which CMake links into
// libanon_rpc_jni.so with the NDK at minSdk. A static library needs no
// linker, so Cargo builds it without the NDK, one target per task: Cargo
// takes `--crate-type` for one target only. Building it alone lets the
// release profile's LTO run, which Cargo skips while the crate's rlib is
// built in the same step.
//
// The standard library's panic messages name its sources, which a toolchain
// with the rust-src component has under the builder's home directory, so the
// build maps the toolchain's directory to /rust.
val rustSysroot = providers.exec {
    workingDir = repositoryRoot
    commandLine("rustc", "--print", "sysroot")
}.standardOutput.asText.map(String::trim)
val cargoAndroid = rustTargets.values.map { target ->
    val name = "cargo" + target.split("-").joinToString("") { it.replaceFirstChar(Char::uppercase) }
    tasks.register<Exec>(name) {
        workingDir = repositoryRoot
        commandLine(
            "cargo", "rustc", "--release", "--locked", "-p", "anon-rpc-c-abi",
            "--target", target, "--crate-type", "staticlib",
        )
        argumentProviders.add {
            listOf("--config", "target.'cfg(all())'.rustflags=['--remap-path-prefix=${rustSysroot.get()}=/rust']")
        }
    }
}
tasks.matching { it.name.startsWith("configureCMake") || it.name.startsWith("buildCMake") }
    .configureEach { dependsOn(cargoAndroid) }

// The host build of the C ABI and its JNI adapter, for JVM unit tests.
val hostJniDir = layout.buildDirectory.dir("host-jni").get().asFile
val cargoHost = tasks.register<Exec>("cargoHost") {
    workingDir = repositoryRoot
    commandLine("cargo", "build", "--locked", "-p", "anon-rpc-c-abi")
}
val hostJni = tasks.register<Exec>("hostJni") {
    dependsOn(cargoHost)
    val mac = System.getProperty("os.name").startsWith("Mac")
    val javaHome = System.getProperty("java.home")
    val library = hostJniDir.resolve(if (mac) "libanon_rpc_jni.dylib" else "libanon_rpc_jni.so")
    doFirst { hostJniDir.mkdirs() }
    commandLine(
        "cc", "-shared", "-fPIC",
        "-I$cAbiInclude", "-I$javaHome/include", "-I$javaHome/include/${if (mac) "darwin" else "linux"}",
        file("src/main/cpp/anon_rpc_jni.c").path,
        "-L${cargoTarget.resolve("debug")}", "-lanon_rpc_c_abi",
        "-Wl,-rpath,${cargoTarget.resolve("debug")}",
        "-o", library.path,
    )
}
tasks.withType<Test>().configureEach {
    dependsOn(hostJni)
    systemProperty("java.library.path", hostJniDir.path)
    // The libraries the tests load, so that a Rust change reruns them.
    inputs.files(hostJniDir, fileTree(cargoTarget.resolve("debug")) { include("libanon_rpc_c_abi.*") })
}
