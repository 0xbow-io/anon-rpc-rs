// Expo config plugin: points the generated native projects at the Swift and
// Kotlin SDKs this module calls, from this repository's packages/swift and
// packages/kotlin.
const fs = require("fs");
const path = require("path");
// The app's own copy of Expo, which this linked package does not install.
const { withDangerousMod, withSettingsGradle } = require(
  require.resolve("expo/config-plugins", { paths: [process.cwd()] }),
);

const swift = path.resolve(__dirname, "../swift");
const kotlin = path.resolve(__dirname, "../kotlin");

function withSwiftSdk(config) {
  return withDangerousMod(config, [
    "ios",
    (config) => {
      const podfile = path.join(config.modRequest.platformProjectRoot, "Podfile");
      const contents = fs.readFileSync(podfile, "utf8");
      const relative = path.relative(config.modRequest.platformProjectRoot, swift);
      const line = `  pod 'AnonRpc', :path => '${relative}'`;
      if (!contents.includes(line)) {
        fs.writeFileSync(podfile, contents.replace(/^(target '[^']+' do\n)/m, `$1${line}\n`));
      }
      return config;
    },
  ]);
}

function withKotlinSdk(config) {
  return withSettingsGradle(config, (config) => {
    // A subproject, so the library builds with the app's Android Gradle plugin.
    const relative = path.relative(config.modRequest.platformProjectRoot, path.join(kotlin, "anon-rpc"));
    const block = `include(':anon-rpc')\nproject(':anon-rpc').projectDir = new File(rootDir, '${relative}')`;
    if (!config.modResults.contents.includes(block)) {
      config.modResults.contents += `\n${block}\n`;
    }
    return config;
  });
}

module.exports = (config) => withKotlinSdk(withSwiftSdk(config));
