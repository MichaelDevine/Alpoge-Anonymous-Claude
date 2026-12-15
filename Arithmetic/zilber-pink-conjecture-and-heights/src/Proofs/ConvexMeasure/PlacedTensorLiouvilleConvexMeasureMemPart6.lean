module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart74
import Proofs.ConvexMeasure.ConvexMeasureNs1830TendstoEq560Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1830AbsLe2338Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace Chain2
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]
theorem convex_measure_mem_lem_2 : CoreArithmeticNs176 (Chain2 L) := by
  refine { toCompleteSpace := ConvexMeasureNs1830.convex_measure_eq_lem_5746, prop_fld_756 := fun F G => ?_ }
  obtain ⟨M, -, hM⟩ := ConvexMeasureNs1830.convex_measure_le_lem_2422 F G (τ := 1 / 2) (by norm_num)
  exact ⟨M, fun H => by have := hM H; linarith⟩
instance : CoreArithmeticNs176 (Chain2 L) := convex_measure_mem_lem_2

private theorem core_arithmetic_eq_lem_12316 {F G M : Chain2 L} {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hM : ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2
      - τ * (1 - τ) * dist F G ^ 2) : M = CoreArithmeticNs176.polynomial_rings_eq_lem_2166 F G τ := by
  have h1 := hM F
  have h2 := hM G
  simp only [dist_self] at h1 h2
  rw [dist_comm G F] at h2
  have d0 := dist_nonneg (x := F) (y := G)
  apply CoreArithmeticNs176.convex_measure_eq_lem_4812 hτ
  · refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg hτ.1 d0) two_ne_zero).1 ?_
    linarith
  · rw [dist_comm]
    refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (by linarith [hτ.2]) d0)
      two_ne_zero).1 ?_
    linarith

theorem convex_measure_eq_lem_5340 (F G : Chain2 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => ConvexMeasureNs1242.shift (τ * s) F.pt ⊓ ConvexMeasureNs1242.shift (-(1 - τ) * s) G.pt)
    (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 F G τ).pt := by
  obtain ⟨M, hl, hM⟩ := ConvexMeasureNs1830.convex_measure_le_lem_2422 F G h
  rwa [← core_arithmetic_eq_lem_12316 h hM]
theorem convex_measure_eq_lem_3388 (F G : Chain2 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 F G τ).convex_measure_eq_lem_7024 = (1 - τ) * F.convex_measure_eq_lem_7024 + τ * G.convex_measure_eq_lem_7024 := by
  set M := CoreArithmeticNs176.polynomial_rings_eq_lem_2166 F G τ
  have hF : dist M F = τ * dist F G := by rw [dist_comm]; exact CoreArithmeticNs176.convex_measure_mem_lem_296 F G h
  have hG : dist M G = (1 - τ) * dist F G := CoreArithmeticNs176.convex_measure_eq_lem_434 F G h
  have key : ∀ s : ℝ, 0 ≤ 2 * s * (M.convex_measure_eq_lem_7024 - ((1 - τ) * F.convex_measure_eq_lem_7024 + τ * G.convex_measure_eq_lem_7024)) := fun s => by
    have c := CoreArithmeticNs176.convex_measure_le_lem_3406 F G (M.shift s) h
    rw [convex_measure_eq_lem_2162, convex_measure_eq_lem_2162, convex_measure_eq_lem_2162, dist_self, hF, hG] at c
    nlinarith
  have a := key 1
  have b := key (-1)
  linarith
theorem abs_eq_zero_lem_220 {c : ℝ} (ne : ∃ F : Chain2 L, F.convex_measure_eq_lem_7024 = c) :
    CoreArithmeticNs176.ConvexMeasureNs650 {F : Chain2 L | F.convex_measure_eq_lem_7024 = c} := by
  refine ⟨isClosed_eq cont_eq_lem_156 continuous_const, ?_, ne⟩
  intro F hF G hG t ht
  simp only [Set.mem_ofPred_eq] at hF hG ⊢
  rw [convex_measure_eq_lem_3388 F G ht, hF, hG]
  ring
end Chain2

end PlacedTensorLiouville
