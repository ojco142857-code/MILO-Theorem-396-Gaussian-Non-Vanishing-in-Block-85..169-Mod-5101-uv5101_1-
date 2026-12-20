import Lake
open Lake DSL

package «Teorema396UV5101Bloque1» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema396UV5101Bloque1» where
  roots := #[`Teorema396UV5101Bloque1, `Teorema396UV5101Bloque1Verificado]
