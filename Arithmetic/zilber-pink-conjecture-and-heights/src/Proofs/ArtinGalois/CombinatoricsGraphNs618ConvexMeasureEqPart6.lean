module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1322
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BasicConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart15

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem convex_measure_eq_zero_of_prime_lem_6 (P : Nat.Primes) : w.zmodZmodDef P 0 = 0 :=
  w.core_arithmetic_eq_zero_lem_196 P

theorem convex_measure_prop_lem_1710 {x : w.W.M.F} {R B e : ℝ} (h : w.ConvexMeasureNs14 x R B e) {c : ℝ≥0} (hc : c ≤ 1)
    (hR : 0 ≤ R) : w.ConvexMeasureNs14 (c • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  have hB : 0 ≤ B := (ConvexMeasureBasicNs2.sum_le_lem_770 _ hy.fin).trans hy.ht
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, ConvexMeasureBasicNs2.mono (ConvexMeasureBasicNs2.smul hy c) (mul_le_of_le_one_left hR hc')
    (mul_le_of_le_one_left hB hc'), ?_⟩
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact (mul_le_of_le_one_left dist_nonneg hc').trans hd

theorem convex_measure_prop_of_log_abs_lem {ι : Type} (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) (z u : ι → w.W.M.F) {N : ℕ}
    {δ R₁ S B₀ e₀ H K m : ℝ} (hδ : 0 < δ) (h_le_hyp_6056 : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.ConvexMeasureReductionNs2 (z i) ∧ ConvexMeasureNs1194 (z i) δ R₁ ∧ w.height_2 (z i) ≤ B₀ ∧ |(z i).integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.ConvexMeasureReductionNs2 ((l.map z).foldr (· ⊞₂ ·) 0) ∧ ConvexMeasureNs1194 ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.height_2 ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.ConvexMeasureNs2124 (l.length * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ))) fun P =>
        dist (w.zmodZmodDef P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.zmodZmodDef P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨ConvexMeasureBasicNs2.polynomial_rings_exists_of_prime_lem_8 _, convex_measure_iff_lem_334 hδ, le_of_eq (ConvexMeasureBasicNs2.log_height_eq_zero_lem_44 _), by simp [convex_measure_eq_zero_lem_434],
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
    have hS0 : 0 < S := hδ.trans_le h_le_hyp_6056
    have hB₀ : 0 ≤ B₀ := (ConvexMeasureBasicNs2.sum_le_lem_770 _ abelianHeightsDef_16).trans CombinatoricsGraphNs140
    have hm0 : 0 ≤ m := by
      rw [hm]
      refine mul_nonneg (mul_nonneg ?_ hS0.le) (Real.log_nonneg ?_)
      · exact (Nat.cast_nonneg _).trans w.finrank_card_le_lem_22
      · rw [le_div_iff₀ hδ]
        linarith
    obtain ⟨hD, hcol, h_step_hyp_26672⟩ :=
      w.artin_galois_le_of_log_sum_lem_2 hδ h_le_hyp_6056 abelianHeightsDef_16 artinGaloisDef_670 (convex_measure_prop_lem_192 witt_subspace_eq_lem_2366 h_le_hyp_12810) (convex_measure_prop_lem_192 sumDef_106 h_step_hyp_19120)
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
    refine ⟨ConvexMeasureBasicNs2.abs_le_lem_2318 _ abelianHeightsDef_16 artinGaloisDef_670, ?_, ?_, ?_, ?_, ?_⟩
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
    · have hB : ∀ T : Finset (CoreArithmeticNs226 L),
          ∑ q ∈ T, w.artinGaloisDef_154 q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S * w.galoisLogCardDef q ≤ H := by
        intro T
        refine (hcol T).trans ?_
        have h1 : ((l.length : ℝ) + 1) * (B₀ + m) ≤ N * (B₀ + m) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hB₀ hm0)
        have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
        rw [← hm]
        linarith
      have hf : ∀ q, 0 ≤ w.artinGaloisDef_154 q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S := fun q =>
        (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 8 * S)).mp ((sq_nonneg _).trans (h_step_hyp_26672 q))
      have hM := w.artin_galois_lt_of_card_sum_lem_2 hω (fun q => w.artinGaloisDef_154 q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S) hf hB hK
      refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω h_step_hyp_36314 hM) (le_of_eq (by ring)) fun P h_step_hyp_36616 hP => ?_
      obtain ⟨h1, h2⟩ := hP
      have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω (Finset.mem_coe.mpr h_step_hyp_36616)
      have h2' := h2 hSp
      have hsq : dist (w.zmodZmodDef P (z i ⊞₂ (l.map z).foldr (· ⊞₂ ·) 0))
          (w.zmodZmodDef P (z i) ⊞₂ w.zmodZmodDef P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤ √(8 * S * K) := by
        simp only [w.artin_galois_eq_of_prime_lem_52 hSp]
        refine (le_abs_self _).trans (Real.abs_le_sqrt ((h_step_hyp_26672 _).trans ?_))
        have : 0 ≤ 8 * S := by linarith
        exact mul_le_mul_of_nonneg_left h2'.le this
      have h_coeff_eq_hyp_48 : dist (w.zmodZmodDef P (z i) ⊞₂ w.zmodZmodDef P ((l.map z).foldr (· ⊞₂ ·) 0))
          (w.zmodZmodDef P (z i) ⊞₂ (l.map fun j => w.zmodZmodDef P (z j)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
        refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact h1
      calc _ ≤ _ := dist_triangle _ (w.zmodZmodDef P (z i) ⊞₂ w.zmodZmodDef P ((l.map z).foldr (· ⊞₂ ·) 0)) _
        _ ≤ √(8 * S * K) + l.length * √(8 * S * K) := add_le_add hsq h_coeff_eq_hyp_48
        _ = ((l.length : ℝ) + 1) * √(8 * S * K) := by ring

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
