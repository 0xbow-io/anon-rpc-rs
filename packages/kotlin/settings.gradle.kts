pluginManagement {
    repositories {
        google()
        mavenCentral()
        gradlePluginPortal()
    }
    // AGP 9.4.1, or the version -PagpVersion names, as 8.11.0 to build the
    // module the way an AGP 8 app does.
    plugins {
        id("com.android.library") version providers.gradleProperty("agpVersion").getOrElse("9.4.1")
        id("org.jetbrains.kotlin.android") version "2.4.21"
    }
}

dependencyResolutionManagement {
    repositoriesMode.set(RepositoriesMode.FAIL_ON_PROJECT_REPOS)
    repositories {
        google()
        mavenCentral()
    }
}

rootProject.name = "anon-rpc-kotlin"
include(":anon-rpc", ":anon-rpc-okhttp")
