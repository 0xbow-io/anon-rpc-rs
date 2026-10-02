plugins {
    id("com.android.library")
    id("org.jetbrains.kotlin.android")
    `maven-publish`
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
    namespace = "io.anonrpc"
    compileSdk = 36
    ndkVersion = "27.1.12297006"

    defaultConfig {
        minSdk = 23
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
            version = "3.22.1"
        }
    }

    // The worker host and wire tests run on the host JVM and on a device,
    // with the anon-rpc crate's worker fixtures and the wire conformance
    // cases as resources.
    sourceSets {
        for (name in listOf("test", "androidTest")) {
            getByName(name) {
                java.srcDir("src/sharedTest/kotlin")
                resources.srcDir(repositoryRoot.resolve("crates/anon-rpc/src/tests/fixtures"))
                resources.srcDir(repositoryRoot.resolve("crates/anon-rpc-wire/conformance"))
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

kotlin {
    compilerOptions {
        jvmTarget.set(org.jetbrains.kotlin.gradle.dsl.JvmTarget.JVM_17)
        // The library's own sources use its wire codec.
        optIn.add("io.anonrpc.AnonRpcWireApi")
    }
}

// The release AAR as io.anonrpc:anon-rpc, which the React Native package
// bundles: `publishReleasePublicationToBundleRepository` writes it to the
// Maven repository directory `anonRpcRepository` names, at version
// `anonRpcVersion`.
publishing {
    publications {
        register<MavenPublication>("release") {
            groupId = "io.anonrpc"
            artifactId = "anon-rpc"
            version = findProperty("anonRpcVersion") as String?
            afterEvaluate { from(components["release"]) }
        }
    }
    repositories {
        maven {
            name = "bundle"
            url = uri(findProperty("anonRpcRepository") ?: layout.buildDirectory.dir("repository"))
        }
    }
}

dependencies {
    api("com.squareup.okhttp3:okhttp:4.12.0")
    implementation("org.jetbrains.kotlinx:kotlinx-coroutines-android:1.10.2")

    testImplementation("junit:junit:4.13.2")
    testImplementation("org.jetbrains.kotlinx:kotlinx-coroutines-test:1.10.2")
    // Android's org.json, which the host JVM lacks.
    testImplementation("org.json:json:20260522")

    androidTestImplementation("androidx.test.ext:junit:1.3.0")
    androidTestImplementation("androidx.test:runner:1.7.0")
}

// The static C ABI library for each Android ABI, which CMake links into
// libanon_rpc_jni.so. Building it alone lets the release profile's LTO run,
// which Cargo skips while the crate's rlib is built in the same step.
val cargoNdk = tasks.register<Exec>("cargoNdk") {
    workingDir = repositoryRoot
    environment("ANDROID_NDK_HOME", android.ndkDirectory.absolutePath)
    commandLine(
        listOf("cargo", "ndk", "--platform", "23") +
            rustTargets.keys.flatMap { listOf("-t", it) } +
            listOf("rustc", "--release", "--locked", "-p", "anon-rpc-c-abi", "--crate-type", "staticlib"),
    )
}
tasks.matching { it.name.startsWith("configureCMake") || it.name.startsWith("buildCMake") }
    .configureEach { dependsOn(cargoNdk) }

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
}
