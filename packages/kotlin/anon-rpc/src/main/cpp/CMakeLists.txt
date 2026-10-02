cmake_minimum_required(VERSION 3.22.1)
project(anon_rpc_jni C)

# The Rust target of each Android ABI.
set(RUST_TARGET_arm64-v8a aarch64-linux-android)
set(RUST_TARGET_armeabi-v7a armv7-linux-androideabi)
set(RUST_TARGET_x86 i686-linux-android)
set(RUST_TARGET_x86_64 x86_64-linux-android)

add_library(anon_rpc_jni SHARED anon_rpc_jni.c)
target_include_directories(anon_rpc_jni PRIVATE ${ANON_RPC_INCLUDE_DIR})
target_link_libraries(anon_rpc_jni
    ${ANON_RPC_TARGET_DIR}/${RUST_TARGET_${ANDROID_ABI}}/release/libanon_rpc_c_abi.a
    log dl m)
# Export only the JNI functions.
target_link_options(anon_rpc_jni PRIVATE -Wl,--exclude-libs,ALL -Wl,--gc-sections)
