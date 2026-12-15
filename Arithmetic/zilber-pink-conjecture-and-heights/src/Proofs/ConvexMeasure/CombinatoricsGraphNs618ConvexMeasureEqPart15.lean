module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure192
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem convex_measure_eq_zero_lem_434 {L : Type} [CoreArithmeticExtendNs4 L] : (0 : FilteredRingGrading L).integrable_integral_eq_of_tendsto_lem = 0 := by
  have h := FilteredRingGrading.convex_measure_eq_lem_1062 (0 : FilteredRingGrading L) 0
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h
  linarith

variable (w : CombinatoricsGraphNs232)

theorem CombinatoricsGraphNs232.convex_measure_eq_zero_of_prime_lem_6 (P : Nat.Primes) : w.A.primeDef_126 P 0 = 0 := by
  have h := MatrixLinearNs110.convex_measure_eq_lem_6320 P (0 : ℝ≥0) (0 : w.A.M.F)
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at h
  exact h

theorem CombinatoricsGraphNs232.convex_measure_prop_lem_1710 {x : w.A.M.F} {R B e : ℝ} (h : w.ConvexMeasureNs14 x R B e) {c : ℝ≥0} (hc : c ≤ 1)
    (hR : 0 ≤ R) : w.ConvexMeasureNs14 (c • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  have hB : 0 ≤ B := (ConvexMeasureNs62.convex_measure_eq_zero_lem_348 w.d hy.fin).trans hy.ht
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, (hy.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 c).mono (mul_le_of_le_one_left hR hc') (mul_le_of_le_one_left hB hc'), ?_⟩
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact (mul_le_of_le_one_left dist_nonneg hc').trans hd

theorem CombinatoricsGraphNs232.convex_measure_prop_of_log_abs_lem {ι : Type} (ω : ConvexMeasureNs10) (z u : ι → w.A.M.F) {N : ℕ} {δ R₁ S B₀ e₀ H K m : ℝ}
    (hδ : 0 < δ) (h_le_hyp_6056 : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = 2000 * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.A.ConvexMeasureReductionNs2 (z i) ∧ ConvexMeasureNs1194 (z i) δ R₁ ∧ w.d.D (z i) ≤ B₀ ∧ |(z i).integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.A.ConvexMeasureReductionNs2 ((l.map z).foldr (· ⊞₂ ·) 0) ∧ ConvexMeasureNs1194 ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.d.D ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.ConvexMeasureNs2124 (l.length * (H / (K * ω.Λ))) fun P =>
        dist (w.A.primeDef_126 P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.A.primeDef_126 P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨MatrixLinearNs110.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, convex_measure_iff_lem_334 hδ, le_of_eq (ConvexMeasureNs62.witt_subspace_eq_lem_1384 w.d), by simp [convex_measure_eq_zero_lem_434],
      (dist_self _).le, ω.matrix_linear_eq_lem_1110 fun P _ => by simp [w.convex_measure_eq_zero_of_prime_lem_6]⟩
  | cons i l ih =>
    have hl' : l.length ≤ N := by simp only [List.length_cons] at hl; omega
    obtain ⟨abelianHeightsDef_16, witt_subspace_eq_lem_2366, CombinatoricsGraphNs140, h_step_hyp_33574, mvpoly_poly_tot_deg_le_lem_236⟩ := hz i List.mem_cons_self
    obtain ⟨artinGaloisDef_670, sumDef_106, PolynomialRingsNs2250, h_step_hyp_40260, detDef_12, h_step_hyp_36314⟩ := ih hl' fun j hj => hz j (List.mem_cons_of_mem _ hj)
    have hk : (l.length : ℝ) + 1 ≤ N := by
      have : l.length + 1 ≤ N := by simpa only [List.length_cons] using hl
      exact_mod_cast this
    have hlen : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have h_le_hyp_12810 : R₁ ≤ S := by nlinarith
    have h_step_hyp_19120 : (l.length : ℝ) * R₁ ≤ S := by nlinarith
    have hS0 : 0 ≤ S := hδ.le.trans h_le_hyp_6056
    have hB₀ : 0 ≤ B₀ := (ConvexMeasureNs62.convex_measure_eq_zero_lem_348 w.d abelianHeightsDef_16).trans CombinatoricsGraphNs140
    have hm0 : 0 ≤ m := by
      rw [hm]
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    obtain ⟨hD, hcol, h_step_hyp_26672⟩ :=
      w.artin_galois_le_of_log_sum_lem_2 hδ h_le_hyp_6056 abelianHeightsDef_16 artinGaloisDef_670 (convex_measure_prop_lem_192 witt_subspace_eq_lem_2366 h_le_hyp_12810) (convex_measure_prop_lem_192 sumDef_106 h_step_hyp_19120)
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
    refine ⟨abelianHeightsDef_16.box artinGaloisDef_670, ?_, ?_, ?_, ?_, ?_⟩
    · have e1 : ((l.length : ℝ) + 1) * R₁ = R₁ + l.length * R₁ := by ring
      rw [e1]
      exact ConvexMeasureNs1194.box hδ witt_subspace_eq_lem_2366 sumDef_106
    · have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
      rw [e1]
      linarith
    · rw [FilteredRingGrading.convex_measure_eq_lem_1062]
      have e1 : ((l.length : ℝ) + 1) * (2 * δ) = 2 * δ + l.length * (2 * δ) := by ring
      rw [e1]
      exact (abs_add_le _ _).trans (add_le_add h_step_hyp_33574 h_step_hyp_40260)
    · have e1 : ((l.length : ℝ) + 1) * (e₀ + 2 * δ) = (e₀ + 2 * δ) + l.length * (e₀ + 2 * δ) := by ring
      rw [e1]
      exact (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add mvpoly_poly_tot_deg_le_lem_236 detDef_12)
    · have hB : ∑ P ∈ ω.S, w.A.suppSumDef P (z i) ((l.map z).foldr (· ⊞₂ ·) 0) * Real.log P ≤ H := by
        refine (hcol ω.S).trans ?_
        have h1 : ((l.length : ℝ) + 1) * (B₀ + m) ≤ N * (B₀ + m) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hB₀ hm0)
        have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
        rw [← hm]
        linarith
      have hM := ω.core_arithmetic_lt_of_log_prime_lem (fun P => w.A.suppSumDef P (z i) ((l.map z).foldr (· ⊞₂ ·) 0))
        (fun P => MatrixLinearNs110.matrix_linear_le_lem_1636 P _ _) hK hB
      refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω h_step_hyp_36314 hM) (le_of_eq (by ring)) fun P _ hP => ?_
      obtain ⟨h1, h2⟩ := hP
      have hsq : dist (w.A.primeDef_126 P (z i ⊞₂ (l.map z).foldr (· ⊞₂ ·) 0))
          (w.A.primeDef_126 P (z i) ⊞₂ w.A.primeDef_126 P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤ √(8 * S * K) := by
        rw [← abs_of_nonneg dist_nonneg]
        refine Real.abs_le_sqrt ((h_step_hyp_26672 P).trans ?_)
        have : 0 ≤ 8 * S := by linarith
        exact mul_le_mul_of_nonneg_left h2.le this
      have h_coeff_eq_hyp_48 : dist (w.A.primeDef_126 P (z i) ⊞₂ w.A.primeDef_126 P ((l.map z).foldr (· ⊞₂ ·) 0))
          (w.A.primeDef_126 P (z i) ⊞₂ (l.map fun j => w.A.primeDef_126 P (z j)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
        refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact h1
      calc _ ≤ _ := dist_triangle _ (w.A.primeDef_126 P (z i) ⊞₂ w.A.primeDef_126 P ((l.map z).foldr (· ⊞₂ ·) 0)) _
        _ ≤ √(8 * S * K) + l.length * √(8 * S * K) := add_le_add hsq h_coeff_eq_hyp_48
        _ = ((l.length : ℝ) + 1) * √(8 * S * K) := by ring

end AnalyticZeroFree
