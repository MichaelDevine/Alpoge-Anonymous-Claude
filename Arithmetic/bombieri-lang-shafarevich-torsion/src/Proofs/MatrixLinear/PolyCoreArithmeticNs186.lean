import Proofs.AbelianHeights.CanonicalHeightsGround
set_option autoImplicit false

namespace CanonicalHeights.Poly
open Module Arithmetic2.AbelianHeights

def CoreArithmeticNs186 (T : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}, AbelianHeightsNs2 A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (m : ℕ) (c : AbelianHeightsNs2 A m), T c ((2 * finrank ℚ K) ^ ack 32 A.dim)

def LangSilverman : Prop := CoreArithmeticNs186 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, CoreArithmeticNs18 {P} → Below A (B * c.abelianHeightsDef_12 P)

def IsAbsNeZeroPred34 : Prop := CoreArithmeticNs186 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, CoreArithmeticNs18 {P | c.abelianHeightsDef_12 P ≤ t} → Below A (B * t)

def HeightGap : Prop := CoreArithmeticNs186 fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.abelianHeightsDef_12 P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (WittSubspaceNs42 A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.abelianHeightsDef_12 P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def IsLinIndepNeZeroPred : Prop := CoreArithmeticNs186 fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → WittSubspaceNs42 A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.matrixDef_8 P ∧ (A.dim ≠ 0 → CoreArithmeticNs18 (Set.range P) → Below A ((B * r) ^ r * c.matrixDef_8 P))

end CanonicalHeights.Poly
