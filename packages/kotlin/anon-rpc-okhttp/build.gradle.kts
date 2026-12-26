plugins {
    id("com.android.library")
    `maven-publish`
}

// AGP 9 compiles Kotlin itself. AGP 8, and AGP 9 with built-in Kotlin
// turned off, need the Kotlin Android plugin from the app's classpath.
if (extensions.findByName("kotlin") == null) {
    apply(plugin = "org.jetbrains.kotlin.android")
}

val core = project(":anon-rpc")

android {
    namespace = "anonrpc.okhttp"
    compileSdk = 36

    defaultConfig {
        minSdk = 23
        // Consumers compile against any SDK level, as the core module allows.
        aarMetadata { minCompileSdk = 1 }
        testInstrumentationRunner = "androidx.test.runner.AndroidJUnitRunner"
    }

    // The adapter tests run on the host JVM and on a device, against the
    // core module's local server.
    sourceSets {
        for (name in listOf("test", "androidTest")) {
            getByName(name) {
                kotlin.directories += listOf("src/sharedTest/kotlin", core.file("src/testSupport/kotlin").path)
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
    // As the core module: consumers compile against Kotlin 2.2.
    coreLibrariesVersion = "2.2.21"
    compilerOptions {
        languageVersion.set(org.jetbrains.kotlin.gradle.dsl.KotlinVersion.KOTLIN_2_2)
        apiVersion.set(org.jetbrains.kotlin.gradle.dsl.KotlinVersion.KOTLIN_2_2)
        jvmTarget.set(org.jetbrains.kotlin.gradle.dsl.JvmTarget.JVM_17)
    }
}

// The release AAR as io.0xbow:anon-rpc-rs-okhttp, beside io.0xbow:anon-rpc-rs
// in the same Maven repository directory and at the same version.
publishing {
    publications {
        register<MavenPublication>("release") {
            groupId = "io.0xbow"
            artifactId = "anon-rpc-rs-okhttp"
            version = findProperty("anonRpcVersion") as String?
            afterEvaluate { from(components["release"]) }
            pom {
                url = "https://0xbow-io.github.io/anon-rpc-rs/packages/kotlin/#okhttp"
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

// gradle.lockfile pins what the adapter and its tests resolve, as the core
// module's does. Refresh it with `gradle -p packages/kotlin
// :anon-rpc-okhttp:dependencies --write-locks` after changing a dependency.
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
    api(core)
    api("com.squareup.okhttp3:okhttp:4.12.0")
    implementation("org.jetbrains.kotlinx:kotlinx-coroutines-android:1.10.2")

    testImplementation("junit:junit:4.13.2")
    // Android's org.json, which the host JVM lacks.
    testImplementation("org.json:json:20260814")

    androidTestImplementation("androidx.test.ext:junit:1.3.0")
    androidTestImplementation("androidx.test:runner:1.7.0")
}

// The host JVM tests load the core module's host build of the C ABI.
tasks.withType<Test>().configureEach {
    dependsOn(":anon-rpc:hostJni")
    val hostJniDir = core.layout.buildDirectory.dir("host-jni").get().asFile
    systemProperty("java.library.path", hostJniDir.path)
    inputs.files(hostJniDir)
}
