import Mathlib.Data.ZMod.Basic

namespace MILO.CierreAmpliado_4080_661.Bloque4

/-!
Teorema #396 del Índice Maestro de MILO (`uv5101_1`).
Extracto puro autocontenido de
`FORMAL_N3/Codigo03_MILO4080_661_Bloque4_CierreAmpliado_945421.lean` (líneas 30--53).
-/

abbrev GZ (s : ℕ) := ZMod s × ZMod s

def gm {s : ℕ} (z w : GZ s) : GZ s :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gpBinAux {s : ℕ} : ℕ → GZ s → ℕ → GZ s → GZ s
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e = 0 then acc
      else gpBinAux fuel (gm b b) (e / 2) (if e % 2 = 1 then gm acc b else acc)

def gp {s : ℕ} (z : GZ s) (e : ℕ) : GZ s :=
  gpBinAux 16 z e (1, 0)

def h17_5101 : GZ 5101 := (3160, 2735)

abbrev checkUV5101 (m : ℕ) : Prop :=
  let Z := gp h17_5101 m
  (Z.1 = 0 ∨ Z.2 = 0) → m = 0

theorem uv5101_1 : ∀ r : Fin 85, checkUV5101 (85 + r.val) := by decide

#print axioms uv5101_1

end MILO.CierreAmpliado_4080_661.Bloque4
