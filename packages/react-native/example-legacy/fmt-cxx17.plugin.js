// Compiles React Native 0.81's fmt pod as C++17. fmt 11.0.2's own sources
// fail as C++20 under Xcode 27's clang (a consteval format string that is
// not a constant expression); C++17 builds them without consteval.
const fs = require("fs");
const path = require("path");
const { withDangerousMod } = require(require.resolve("expo/config-plugins", { paths: [__dirname] }));

const marker = "# fmt as C++17";
const snippet = `    ${marker}
    installer.pods_project.targets.select { |target| target.name == 'fmt' }.each do |target|
      target.build_configurations.each { |config| config.build_settings['CLANG_CXX_LANGUAGE_STANDARD'] = 'c++17' }
    end
`;

module.exports = (config) =>
  withDangerousMod(config, [
    "ios",
    (config) => {
      const podfile = path.join(config.modRequest.platformProjectRoot, "Podfile");
      const contents = fs.readFileSync(podfile, "utf8");
      if (!contents.includes(marker)) {
        const patched = contents.replace(/^(  post_install do \|installer\|\n(?:.*\n)*?    \)\n)/m, `$1${snippet}`);
        if (patched === contents) throw new Error("fmt-cxx17: no react_native_post_install call in the Podfile");
        fs.writeFileSync(podfile, patched);
      }
      return config;
    },
  ]);
