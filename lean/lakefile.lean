import Lake
open Lake DSL

-- The Aeneas Lean library, pinned to the same commit as the Aeneas and Charon binaries in
-- scripts/toolchain.env. Mathlib comes in through it.
require aeneas from git
  "https://github.com/AeneasVerif/aeneas.git" @ "b89ab1eb38812ae8d668fae9974bbb92ca3eb37f" / "backends/lean"

package «verissl» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target] lean_lib «Verissl» {}
