module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart30
import Proofs.ConvexMeasure.ConvexMeasureNs1830TendstoEq560
import Proofs.ConvexMeasure.ConvexMeasureNs1830AbsLe2338

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace Chain2
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]
theorem convex_measure_mem_lem_2 : CoreArithmeticNs176 (Chain2 L) where
  toCompleteSpace := ConvexMeasureNs1830.convex_measure_eq_lem_5746
  prop_fld_756 F G := by
    obtain ⟨M, -, cn⟩ := ConvexMeasureNs1830.convex_measure_le_lem_2422 F G (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
    exact ⟨M, fun H => by linarith [cn H]⟩
instance : CoreArithmeticNs176 (Chain2 L) := convex_measure_mem_lem_2
theorem convex_measure_eq_lem_5340 (F G : Chain2 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => ConvexMeasureNs1242.shift (τ * s) F.pt ⊓ ConvexMeasureNs1242.shift (-(1 - τ) * s) G.pt)
    (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 F G τ).pt := by
  obtain ⟨M, lub, cn⟩ := ConvexMeasureNs1830.convex_measure_le_lem_2422 F G h
  have h₁ := cn F
  have h₂ := cn G
  rw [dist_self] at h₁ h₂
  rw [dist_comm G M, dist_comm G F] at h₂
  rwa [← CoreArithmeticNs176.convex_measure_eq_lem_4812 h (p := M) (le_of_sq_le_sq (by linarith) (mul_nonneg h.1 dist_nonneg))
    (le_of_sq_le_sq (by linarith) (mul_nonneg (sub_nonneg.2 h.2) dist_nonneg))]
theorem convex_measure_eq_lem_3388 (F G : Chain2 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 F G τ).convex_measure_eq_lem_7024 = (1 - τ) * F.convex_measure_eq_lem_7024 + τ * G.convex_measure_eq_lem_7024 := by
  by_contra ne
  set M := CoreArithmeticNs176.polynomial_rings_eq_lem_2166 F G τ
  set e := (1 - τ) * F.convex_measure_eq_lem_7024 + τ * G.convex_measure_eq_lem_7024 - M.convex_measure_eq_lem_7024 with he
  have e₀ : e ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have bound : ∀ s, 2 * (s * e) ≤ τ ^ 2 * dist F G ^ 2 := fun s => by
    have cn := CoreArithmeticNs176.convex_measure_le_lem_3406 F G (F.shift s) h
    rw [convex_measure_eq_lem_2162, convex_measure_eq_lem_2162, convex_measure_eq_lem_2162, dist_self] at cn
    rw [he]
    linarith [sq_nonneg (dist F M)]
  have := bound ((τ ^ 2 * dist F G ^ 2 + 1) / e)
  rw [div_mul_cancel₀ _ e₀] at this
  linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (dist F G))]
theorem abs_eq_zero_lem_220 {c : ℝ} (ne : ∃ F : Chain2 L, F.convex_measure_eq_lem_7024 = c) : CoreArithmeticNs176.ConvexMeasureNs650 {F : Chain2 L | F.convex_measure_eq_lem_7024 = c} where
  closed := isClosed_eq cont_eq_lem_156 continuous_const
  convex F hF G hG τ h := by
    rw [Set.mem_ofPred_eq] at hF hG ⊢
    rw [convex_measure_eq_lem_3388 F G h, hF, hG]; ring
  ne := ne
end Chain2

end PlacedTensorLiouville
