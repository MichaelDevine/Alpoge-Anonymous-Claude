module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmod176
import Proofs.ConvexMeasure.ConvexMeasureNs1926ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1926ConvexMeasure14

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs1926

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
namespace ConvexMeasureNs34
def IsZmodLePred2 (A B Y : ConvexMeasureNs34 a) : ℝ :=
  -tensorLiouvilleDef_126 (Y.convex_measure_eq_lem_6218 (1 : ZMod p)) (A.convex_measure_eq_lem_6218 (0 : ZMod p) ⊞₂ B.convex_measure_eq_lem_6218 OnePoint.infty)
variable {X Y Z L A B : ConvexMeasureNs34 a}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem ConvexMeasureNs92.convex_measure_le_lem_910 (h : ConvexMeasureNs92 X Y) : 0 ≤ convex_measure_eq_lem_828 X Y := by
  have := (Y.matrix_linear_eq_lem_6532 zmod_ne_lem_4).convex_measure_iff_lem_230 (X.convex_measure_eq_lem_6218 (1 : ZMod p))
  rw [convex_measure_eq_lem_7516 h zero_ne_one'.symm, convex_measure_eq_lem_7516 h zmod_ne_lem_90.symm] at this
  linarith
theorem Le.convex_measure_le_lem_352 (h : Le X Y) (hX : ConvexMeasureNs92 X Z) (hY : ConvexMeasureNs92 Y Z) : convex_measure_eq_lem_828 X Z ≤ convex_measure_eq_lem_828 Y Z := by
  obtain ⟨W, hW⟩ := h
  have val_fld_454 := hW.convex_measure_eq_lem_5748 hX hY
  rw [hW.convex_measure_eq_lem_828 hX val_fld_454]
  exact le_add_of_nonneg_right val_fld_454.convex_measure_le_lem_910
theorem convex_measure_eq_lem_6432 (A B Y : ConvexMeasureNs34 a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    IsZmodLePred2 A B Y = -tensorLiouvilleDef_126 (Y.convex_measure_eq_lem_6218 u) (A.convex_measure_eq_lem_6218 s ⊞₂ B.convex_measure_eq_lem_6218 t) := by
  obtain ⟨g, hg⟩ := convex_measure_eq_of_zmod_lem_16 (a := a) zmod_ne_lem_4 zero_ne_one' zmod_ne_lem_90 h₁ h₂ h₃
  rw [IsZmodLePred2, ← matrix_linear_eq_lem_2596 (a := a) g, core_arithmetic_eq_lem_24402, (hg A).1, (hg B).2.1, (hg Y).2.2]
theorem convex_measure_eq_lem_2722 (A B Y : ConvexMeasureNs34 a) : IsZmodLePred2 A B Y = IsZmodLePred2 B A Y := by
  rw [convex_measure_eq_lem_6432 B A Y zmod_ne_lem_4.symm zmod_ne_lem_90 zero_ne_one', convex_measure_eq_lem_5090, IsZmodLePred2]
theorem convex_measure_eq_lem_2736 {A' B' C : ConvexMeasureNs34 a} (hA : ConvexMeasureNs1172 A C A') (hB : ConvexMeasureNs1172 B C B') (hAB : ConvexMeasureNs92 A B) (Y) :
    IsZmodLePred2 A' B' Y = IsZmodLePred2 A B Y := by
  rw [IsZmodLePred2, hA.convex_measure_eq_lem_6218, hB.convex_measure_eq_lem_6218, ConvexMeasureNs1122.core_arithmetic_eq_lem_22466 (C.matrix_linear_eq_lem_6532 zmod_ne_lem_4) (convex_measure_eq_lem_4784 hA.1 zmod_ne_lem_4)
    (convex_measure_ne_lem_118 hB.1 zmod_ne_lem_4), IsZmodLePred2]
theorem convex_measure_eq_lem_4010 (s t : ℝ≥0) (A B Y : ConvexMeasureNs34 a) : IsZmodLePred2 (s • A) (s • B) (t • Y) = s * t * IsZmodLePred2 A B Y := by
  rw [IsZmodLePred2, IsZmodLePred2, convex_measure_eq_lem_6080, convex_measure_eq_lem_6080, convex_measure_eq_lem_6080, ← convex_measure_eq_lem_5054, convex_measure_le_lem_1476]
  ring
theorem convex_measure_le_lem_3634 (h : ConvexMeasureNs1172 B Z A) (IsConvexMeasureExistsPred82 : ConvexMeasureNs92 Z Y) : IsZmodLePred2 A B Y = convex_measure_eq_lem_828 Z Y / 2 := by
  rw [IsZmodLePred2, h.symm.convex_measure_eq_lem_6218, ConvexMeasureNs1122.witt_subspace_prop_lem_2 (B.matrix_linear_eq_lem_6532 zmod_ne_lem_4) (convex_measure_eq_lem_4784 h.1.symm zmod_ne_lem_4), convex_measure_eq_lem_500,
    convex_measure_eq_lem_7516 IsConvexMeasureExistsPred82 zero_ne_one']
  ring
theorem convex_measure_le_lem_1682 {A₁ A₂ B₁ B₂} (hA : ConvexMeasureNs1172 A₁ A₂ A) (hB : ConvexMeasureNs1172 B₁ B₂ B) (h₁₁ : ConvexMeasureNs92 A₁ B₁)
    (h₁₂ : ConvexMeasureNs92 A₁ B₂) (h₂₁ : ConvexMeasureNs92 A₂ B₁) (h₂₂ : ConvexMeasureNs92 A₂ B₂) (Y) :
    IsZmodLePred2 A B Y ≤ IsZmodLePred2 A₁ B₁ Y + IsZmodLePred2 A₂ B₂ Y := by
  have ne := zmod_ne_lem_4 (p := p)
  rw [IsZmodLePred2, IsZmodLePred2, IsZmodLePred2, hA.convex_measure_eq_lem_6218, hB.convex_measure_eq_lem_6218, ConvexMeasureNs1122.convex_measure_eq_lem_4540 (A₂.matrix_linear_eq_lem_6532 ne) (B₂.matrix_linear_eq_lem_6532 ne.symm) (convex_measure_eq_lem_4784 hA.1 ne)
    (convex_measure_ne_lem_118 h₂₁.symm ne) (convex_measure_ne_lem_118 h₁₂ ne.symm) (convex_measure_eq_lem_4784 hB.1 ne.symm) (convex_measure_ne_lem_118 h₂₂ ne.symm)]
  linarith [convex_measure_le_lem_3684 (Y.convex_measure_eq_lem_6218 (1 : ZMod p)) (A₁.convex_measure_eq_lem_6218 (0 : ZMod p) ⊞₂ B₁.convex_measure_eq_lem_6218 OnePoint.infty)
    (A₂.convex_measure_eq_lem_6218 (0 : ZMod p) ⊞₂ B₂.convex_measure_eq_lem_6218 OnePoint.infty)]
theorem zmod_le_lem_114 {Y₁ Y₂} (h : ConvexMeasureNs1172 Y₁ Y₂ Y) (A B) : IsZmodLePred2 A B Y ≤ IsZmodLePred2 A B Y₁ + IsZmodLePred2 A B Y₂ := by
  rw [IsZmodLePred2, IsZmodLePred2, IsZmodLePred2, h.convex_measure_eq_lem_6218, convex_measure_eq_lem_500, convex_measure_eq_lem_500 (Y₁.convex_measure_eq_lem_6218 _), convex_measure_eq_lem_500 (Y₂.convex_measure_eq_lem_6218 _)]
  linarith [convex_measure_le_lem_3684 (A.convex_measure_eq_lem_6218 (0 : ZMod p) ⊞₂ B.convex_measure_eq_lem_6218 OnePoint.infty) (Y₁.convex_measure_eq_lem_6218 (1 : ZMod p)) (Y₂.convex_measure_eq_lem_6218 (1 : ZMod p))]
theorem abs_eq_lem_966 (h : ConvexMeasureNs92 X Z) (hN : IsZmodLePred2 Z X X ≤ (convex_measure_eq_lem_828 Z X - convex_measure_eq_lem_828 X X) / 2) : Le X Z := by
  refine ConvexMeasureNs354.le (fun s t u hst artin_galois_eq_lem_9628 => ?_) h.symm
  rcases eq_or_ne t u with rfl | htu
  · rfl
  · exact convex_measure_eq_lem_5314 h.symm hst artin_galois_eq_lem_9628 (convex_measure_eq_lem_6432 Z X X hst artin_galois_eq_lem_9628 htu ▸ hN)
variable [IsAlgClosed K] (hM : M.mass_2 = 1)
include hM
theorem ConvexMeasureNs2172.le {P : ConvexMeasureNs34 a} (h : ConvexMeasureNs2172 X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  refine ⟨abs_eq_lem_966 h.compat (convex_measure_le_of_zmod_lem_102 hM h zmod_ne_lem_4 _), ?_⟩
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [ConvexMeasureNs34.convex_measure_eq_lem_70, mul_inv_cancel₀ hp, ConvexMeasureNs34.convex_measure_eq_lem_98]
  have hc : ConvexMeasureNs92 ((p : ℝ≥0)⁻¹ • P) X := by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using h.compat.symm.smul (p : ℝ≥0)⁻¹ 1
  simpa only [e] using (abs_eq_lem_966 hc (convex_measure_le_of_zmod_lem_170 hM (e.symm ▸ h) hc zmod_ne_lem_4 _)).smul p
end ConvexMeasureNs34

end PlacedTensorLiouville.MatrixLinearNs370
