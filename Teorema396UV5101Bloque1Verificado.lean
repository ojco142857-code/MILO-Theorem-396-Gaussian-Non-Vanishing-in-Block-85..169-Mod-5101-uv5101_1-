import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MILO.Teorema396

/-!
Teorema #396 del Índice Maestro de MILO (`uv5101_1`, Código #3,
`FORMAL_N3/Codigo03_MILO4080_661_Bloque4_CierreAmpliado_945421.lean` línea 53).
Integra el extracto puro `uv5101_1` con cuatro motores estructurales:
1. Norma gaussiana multiplicativa, primalidad de `5101 = 50^2 + 51^2` y orden `425` de `h17_5101`.
2. Puente de no anulación explícita de ambas coordenadas para todo `85 ≤ m < 170`.
3. Reducción algebraica exacta de `D = Dp ∨ D + Dp = 0 ↔ u = 0 ∨ v = 0` en `ZMod 5101`.
4. Cierre de las `5 × 85 = 425` parejas `(k, m)` (`k : Fin 5`, `85 ≤ m < 170`) con `h661_5101`.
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

def gnorm {s : ℕ} (z : GZ s) : ZMod s :=
  z.1 ^ 2 + z.2 ^ 2

def h17_5101 : GZ 5101 := (3160, 2735)
def h661_5101 : GZ 5101 := (681, 995)

abbrev checkUV5101 (m : ℕ) : Prop :=
  let Z := gp h17_5101 m
  (Z.1 = 0 ∨ Z.2 = 0) → m = 0

/-- Teorema #396 del Índice Maestro de MILO (`uv5101_1`). -/
theorem uv5101_1 : ∀ r : Fin 85, checkUV5101 (85 + r.val) := by decide

private theorem prime_5101 : Nat.Prime 5101 := by norm_num

private lemma gnorm_gm {s : ℕ} (z w : GZ s) :
    gnorm (gm z w) = gnorm z * gnorm w := by
  dsimp [gnorm, gm]
  ring

private lemma gnorm_gpBinAux {s : ℕ} :
    ∀ (fuel : ℕ) (b acc : GZ s) (e : ℕ),
      gnorm b = 1 → gnorm acc = 1 → gnorm (gpBinAux fuel b e acc) = 1
  | 0, _, acc, _, _, hacc => hacc
  | fuel + 1, b, acc, e, hb, hacc => by
      dsimp [gpBinAux]
      split_ifs with he0 hmod
      · exact hacc
      · apply gnorm_gpBinAux fuel (gm b b) (gm acc b) (e / 2)
        · rw [gnorm_gm, hb, mul_one]
        · rw [gnorm_gm, hacc, hb, mul_one]
      · apply gnorm_gpBinAux fuel (gm b b) acc (e / 2)
        · rw [gnorm_gm, hb, mul_one]
        · exact hacc

/--
Motor 1 (Aritmética de `ZMod 5101`, norma unitaria invariante y período `425`):
`5101 = 50^2 + 51^2` es primo, tanto `h17_5101` como `h661_5101` tienen norma `1` en
`ZMod 5101`, toda potencia `gp h17_5101 m` conserva norma `1`, y `h17_5101^425 = (1, 0)`.
-/
theorem norma_unitaria_y_orden_425_h17_5101 :
    Nat.Prime 5101 ∧
    50 ^ 2 + 51 ^ 2 = 5101 ∧
    gnorm h17_5101 = 1 ∧
    gnorm h661_5101 = 1 ∧
    (∀ m : ℕ, gnorm (gp h17_5101 m) = 1) ∧
    gp h17_5101 425 = (1, 0) := by
  have hn17 : gnorm h17_5101 = 1 := by decide
  have hn661 : gnorm h661_5101 = 1 := by decide
  have h1 : gnorm ((1, 0) : GZ 5101) = 1 := by decide
  refine ⟨prime_5101, by norm_num, hn17, hn661, ?_, by decide⟩
  intro m
  exact gnorm_gpBinAux 16 h17_5101 (1, 0) m hn17 h1

/--
Motor 2 (Puente de no anulación explícita de coordenadas en el bloque `85 ≤ m < 170`):
Traduce `uv5101_1` en la no anulación simultánea de la parte real e imaginaria de
`gp h17_5101 m` para todo entero `m` en el segundo quinto `[85, 169]` del período `425`.
-/
theorem no_anulacion_coordenadas_bloque_85_169 :
    ∀ m : ℕ, 85 ≤ m → m < 170 →
      (gp h17_5101 m).1 ≠ 0 ∧ (gp h17_5101 m).2 ≠ 0 := by
  intro m hm1 hm2
  have hr : checkUV5101 (85 + (m - 85)) := uv5101_1 ⟨m - 85, by omega⟩
  have heq : 85 + (m - 85) = m := by omega
  rw [heq] at hr
  constructor
  · intro h1
    have h0 : m = 0 := hr (Or.inl h1)
    omega
  · intro h2
    have h0 : m = 0 := hr (Or.inr h2)
    omega

/--
Motor 3 (Reducción algebraica exacta en el cuerpo `ZMod 5101`):
Si `U ≠ 0` y `V ≠ 0` en `ZMod 5101`, entonces con `D = v * U + u * V` y
`Dp = v * U - u * V` se cumple `(D = Dp ∨ D + Dp = 0) ↔ (u = 0 ∨ v = 0)`.
-/
theorem reduccion_algebraica_D_Dp_5101
    (u v U V : ZMod 5101) (hU : U ≠ 0) (hV : V ≠ 0) :
    let D := v * U + u * V
    let Dp := v * U - u * V
    (D = Dp ∨ D + Dp = 0) ↔ (u = 0 ∨ v = 0) := by
  have h2ne : (2 : ZMod 5101) ≠ 0 := by decide
  have : Fact (Nat.Prime 5101) := ⟨prime_5101⟩
  intro D Dp
  constructor
  · rintro (heq | hsum)
    · left
      have h1 : (2 : ZMod 5101) * (u * V) = 0 := by
        have : D - Dp = 0 := sub_eq_zero.mpr heq
        linear_combination this
      have h2 : u * V = 0 := (mul_eq_zero.mp h1).resolve_left h2ne
      exact (mul_eq_zero.mp h2).resolve_right hV
    · right
      have h1 : (2 : ZMod 5101) * (v * U) = 0 := by linear_combination hsum
      have h2 : v * U = 0 := (mul_eq_zero.mp h1).resolve_left h2ne
      exact (mul_eq_zero.mp h2).resolve_right hU
  · rintro (hu | hv)
    · left; simp [D, Dp, hu]
    · right; simp [D, Dp, hv]

private theorem no_anulacion_clases_h661_5101 :
    ∀ k : Fin 5,
      let UV := gp h661_5101 (255 * k.val + 2)
      UV.1 ≠ 0 ∧ UV.2 ≠ 0 := by
  decide

/--
Motor 4 (Cierre completo de las `5 × 85 = 425` parejas `(k, m)` asociadas al Teorema #396):
Para las `5` clases alcanzables `d = 255 * k + 2` (`k : Fin 5`) de `h661_5101` y los `85`
exponentes `85 ≤ m < 170` cubiertos por `uv5101_1`, nunca se anulan `D - Dp` ni `D + Dp`
en `ZMod 5101`.
-/
theorem cierre_425_parejas_bloque_uv5101_1 :
    ∀ k : Fin 5, ∀ m : ℕ, 85 ≤ m → m < 170 →
      let UV := gp h661_5101 (255 * k.val + 2)
      let Z := gp h17_5101 m
      let D := Z.2 * UV.1 + Z.1 * UV.2
      let Dp := Z.2 * UV.1 - Z.1 * UV.2
      D ≠ Dp ∧ D + Dp ≠ 0 := by
  intro k m hm1 hm2
  dsimp only
  obtain ⟨hU, hV⟩ := no_anulacion_clases_h661_5101 k
  obtain ⟨hu, hv⟩ := no_anulacion_coordenadas_bloque_85_169 m hm1 hm2
  have hiff := reduccion_algebraica_D_Dp_5101 (gp h17_5101 m).1 (gp h17_5101 m).2
    (gp h661_5101 (255 * k.val + 2)).1 (gp h661_5101 (255 * k.val + 2)).2 hU hV
  constructor
  · intro heq
    rcases hiff.mp (Or.inl heq) with h1 | h2
    · exact hu h1
    · exact hv h2
  · intro hsum
    rcases hiff.mp (Or.inr hsum) with h1 | h2
    · exact hu h1
    · exact hv h2

/--
Teorema Maestro integrado del Teorema #396 (`uv5101_1`):
Reúne el extracto puro `uv5101_1`, la norma unitaria invariante y período `425`,
la no anulación explícita en `85 ≤ m < 170` y el cierre de las `425` parejas `(k, m)`.
-/
theorem teorema_396_maestro :
    (∀ r : Fin 85, checkUV5101 (85 + r.val)) ∧
    (Nat.Prime 5101 ∧ gp h17_5101 425 = (1, 0) ∧ ∀ m : ℕ, gnorm (gp h17_5101 m) = 1) ∧
    (∀ m : ℕ, 85 ≤ m → m < 170 →
      (gp h17_5101 m).1 ≠ 0 ∧ (gp h17_5101 m).2 ≠ 0) ∧
    (∀ k : Fin 5, ∀ m : ℕ, 85 ≤ m → m < 170 →
      let UV := gp h661_5101 (255 * k.val + 2)
      let Z := gp h17_5101 m
      let D := Z.2 * UV.1 + Z.1 * UV.2
      let Dp := Z.2 * UV.1 - Z.1 * UV.2
      D ≠ Dp ∧ D + Dp ≠ 0) :=
  ⟨uv5101_1,
   ⟨norma_unitaria_y_orden_425_h17_5101.1,
    norma_unitaria_y_orden_425_h17_5101.2.2.2.2.2,
    norma_unitaria_y_orden_425_h17_5101.2.2.2.2.1⟩,
   no_anulacion_coordenadas_bloque_85_169,
   cierre_425_parejas_bloque_uv5101_1⟩

#print axioms uv5101_1
#print axioms norma_unitaria_y_orden_425_h17_5101
#print axioms no_anulacion_coordenadas_bloque_85_169
#print axioms reduccion_algebraica_D_Dp_5101
#print axioms cierre_425_parejas_bloque_uv5101_1
#print axioms teorema_396_maestro

end MILO.Teorema396
