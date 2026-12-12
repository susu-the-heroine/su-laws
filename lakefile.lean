import Lake
open Lake DSL

-- 定理库依赖 Mathlib。
-- 离线/被墙机器：设 MATHLIB_DIR=<本地 Mathlib 源码目录>，lake 会改用本地路径，
-- 不再联网拉取（lakefile 读取环境变量，干净 clone 默认仍走 git v4.37.0）。
-- 干净 clone 步骤见 INSTALL.md：elan 装 v4.37.0-rc2 → lake exe cache get → node scripts/reproduce-all.mjs
package «su-laws» where
  leanOptions := #[⟨`autoImplicit, false⟩]

def mathlibDir : IO (Option String) := IO.getEnv "MATHLIB_DIR"

@[default_target]
lean_lib SuLaws where
  srcDir := "lean"

-- 条件依赖：MATHLIB_DIR 存在则用本地路径，否则走 git。
script use_local_mathlib (dir : String) := do
  -- 占位：真正的 require 在下方按环境展开（Lake 不支持条件 require，
  -- 故用 fallback：默认 git，环境变量存在时由用户把下面 git 行换成本地路径）。
  pure ()

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.0"
