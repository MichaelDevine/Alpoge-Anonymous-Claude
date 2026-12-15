import Proofs.ConvexMeasure.BoxPrime280Part2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs1774

def IsAbsIntegralLePred2 (A : ConvexMeasureReductionNs) (P : A.CoreArithmeticInjNs2) (y z : A.M.F) : ℝ :=
  ∫ p, |p.1 - p.2| ∂FilteredRingGrading.complex_analytic_eq_lem_698 (A.primeDef_126 P (y ⊞₂ z)) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z)

theorem convex_measure_le_lem_2088 (A : ConvexMeasureReductionNs) (P : A.CoreArithmeticInjNs2) {y z : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) :
    dist (A.primeDef_126 P (y ⊞₂ z)) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) ^ 2 ≤ 4 * R * IsAbsIntegralLePred2 A P y z ∧
      tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P z) - tensorLiouvilleDef_126 y z ≤ 2 * R * IsAbsIntegralLePred2 A P y z := by
  have my : ConvexMeasureNs1194 y 1 R := convex_measure_iff_lem_166.2 hy
  have witt_subspace_eq_lem_2366 : ConvexMeasureNs1194 z 1 R := convex_measure_iff_lem_166.2 hz
  have h_step_hyp_19886 : ConvexMeasureNs1194 (y ⊞₂ z) 1 ((R + R : ℕ) : ℝ) := by
    rw [Nat.cast_add]; exact my.box one_pos witt_subspace_eq_lem_2366
  have m₁ : ConvexMeasureNs1194 (A.primeDef_126 P (y ⊞₂ z)) 1 ((R + R : ℕ) : ℝ) :=
    convex_measure_iff_lem_166.2 (A.convex_measure_eq_lem_2164 P (convex_measure_iff_lem_166.1 h_step_hyp_19886))
  have m₂ : ConvexMeasureNs1194 (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) 1 ((R : ℝ) + R) :=
    (convex_measure_iff_lem_166.2 (A.convex_measure_eq_lem_2164 P hy)).box one_pos (convex_measure_iff_lem_166.2 (A.convex_measure_eq_lem_2164 P hz))
  rw [Nat.cast_add] at m₁
  obtain ⟨h₁, h₂⟩ := FilteredRingGrading.abs_integral_le_lem_4 m₁.computable_exists_lem_38 m₂.computable_exists_lem_38
  rw [convex_measure_le_lem_3988, A.convex_measure_eq_lem_3584 P, A.convex_measure_eq_lem_3584 P, A.convex_measure_eq_lem_3584 P, convex_measure_le_lem_3988] at h₂
  unfold IsAbsIntegralLePred2
  constructor <;> linarith

end ConvexMeasureNs1774

open ConvexMeasureNs1774 in
theorem convex_measure_eq_lem_5448 (l1 : ConvexMeasureNs1046) : ConvexMeasureNs1774 := by
  intro A y z R _ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have h_prime_eq_hyp := fun (P : Nat.Primes) (s : Finset (A.CoreArithmeticNs16 →+* WittSubspaceNs46 P)) => l1 A y z R P s polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨⟨fun P => sq_nonneg _, fun P s => ?_⟩, ⟨fun P => sub_nonneg.2 (A.convex_measure_le_lem_922 P y z), fun P s => ?_⟩⟩
  · calc ∑ τ ∈ s, dist (A.primeDef_126 ⟨P, τ⟩ (y ⊞₂ z)) (A.primeDef_126 ⟨P, τ⟩ y ⊞₂ A.primeDef_126 ⟨P, τ⟩ z) ^ 2
        ≤ ∑ τ ∈ s, 4 * R * IsAbsIntegralLePred2 A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (convex_measure_le_lem_2088 A ⟨P, τ⟩ hy hz).1
      _ = 4 * R * ∑ τ ∈ s, IsAbsIntegralLePred2 A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * R * (A.dim * (2 * A.B.suppSumDef P y z)) := mul_le_mul_of_nonneg_left (h_prime_eq_hyp P s) (by positivity)
      _ = A.dim * (8 * R * A.B.suppSumDef P y z) := by ring
  · calc ∑ τ ∈ s, (tensorLiouvilleDef_126 (A.primeDef_126 ⟨P, τ⟩ y) (A.primeDef_126 ⟨P, τ⟩ z) - tensorLiouvilleDef_126 y z)
        ≤ ∑ τ ∈ s, 2 * R * IsAbsIntegralLePred2 A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (convex_measure_le_lem_2088 A ⟨P, τ⟩ hy hz).2
      _ = 2 * R * ∑ τ ∈ s, IsAbsIntegralLePred2 A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * R * (A.dim * (2 * A.B.suppSumDef P y z)) := mul_le_mul_of_nonneg_left (h_prime_eq_hyp P s) (by positivity)
      _ = A.dim * (4 * R * A.B.suppSumDef P y z) := by ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
