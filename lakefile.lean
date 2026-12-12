import Lake
open Lake DSL

-- 定理库依赖 Mathlib（reproduce-all 按文件编译 lean/ 下全部 50+ 个文件）。
-- 干净 clone 步骤见 INSTALL.md：elan 装 v4.37.0-rc2 → lake exe cache get → node scripts/reproduce-all.mjs
package «su-laws» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.0"
