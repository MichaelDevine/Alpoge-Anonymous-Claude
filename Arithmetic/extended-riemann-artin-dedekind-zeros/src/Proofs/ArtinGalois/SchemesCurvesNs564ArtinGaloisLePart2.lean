module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : SchemesCurvesNs564 L)

namespace ArtinGaloisNs564

open Classical

theorem artin_galois_le_lem_2392 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) : V.2 < E.CoreArithmeticNs2718 ∧ E.CoreArithmeticNs2718 ≤ V.2 + E.m₁ := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hV
  have hx2 : x.2 < E.CoreArithmeticNs2718 := Finset.mem_range.mp (Finset.mem_product.mp hx).2
  have hm := E.prop_fld_324
  have h1 := Nat.div_add_mod' (E.CoreArithmeticNs2718 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.CoreArithmeticNs2718 - 1 - x.2) (show E.m₁ > 0 by omega)
  simp only [IsLogExpLePred8]
  omega

theorem artin_galois_le_lem_2040 {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.artinGaloisDef_166 V) : k * E.m₁ ≤ V.2 := by
  have h : k ≤ V.2 / E.m₁ := by unfold artinGaloisDef_166 at hk; omega
  exact (Nat.mul_le_mul h le_rfl).trans (Nat.div_mul_le_self _ _)

theorem artin_galois_eq_lem_3800 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) {k : ℕ} (hk : k < E.artinGaloisDef_166 V) :
    (E.CoreArithmeticNs2718 - 1 - (V.2 - k * E.m₁)) / E.m₁ = k := by
  obtain ⟨h1, h2⟩ := artin_galois_le_lem_2392 E hV
  have h3 := artin_galois_le_lem_2040 E hk
  have hm := E.prop_fld_324
  have e : E.CoreArithmeticNs2718 - 1 - (V.2 - k * E.m₁) = (E.CoreArithmeticNs2718 - 1 - V.2) + k * E.m₁ := by omega
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

theorem artin_galois_eq_lem_9044 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) {k : ℕ} (hk : k < E.artinGaloisDef_166 V) :
    E.IsLogExpLePred8 (E.matrixLinearDef_1342 V k) = V := by
  have h3 := artin_galois_le_lem_2040 E hk
  have hq := artin_galois_eq_lem_3800 E hV hk
  show (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - (V.2 - k * E.m₁)) / E.m₁) * (E.MatrixLinearNs718 ^ k * V.1),
      V.2 - k * E.m₁ + (E.CoreArithmeticNs2718 - 1 - (V.2 - k * E.m₁)) / E.m₁ * E.m₁) = V
  rw [hq]
  refine Prod.ext ?_ ?_
  · simp only [inv_pow, inv_mul_cancel_left]
  · exact Nat.sub_add_cancel h3

theorem artin_galois_le_lem_780 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) (f : ArtinGaloisNs950 L) :
    Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) (E.artinGaloisDef_166 V) ≤ E.sumDef_312 f V := by
  have hm := E.prop_fld_324
  have hT := artin_galois_le_lem_2392 E hV
  have e1 : Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) (E.artinGaloisDef_166 V) =
      ∑ k ∈ Finset.range (E.artinGaloisDef_166 V), f (E.matrixLinearDef_1342 V k).1 (E.matrixLinearDef_1342 V k).2 := by
    unfold Local2.CoreArithmeticNs132.sumDef_474
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold IsArtinGaloisLtPred58
    exact if_pos (Finset.mem_range.mp hk)
  have hinj : ∀ a ∈ Finset.range (E.artinGaloisDef_166 V), ∀ b ∈ Finset.range (E.artinGaloisDef_166 V),
      E.matrixLinearDef_1342 V a = E.matrixLinearDef_1342 V b → a = b := by
    intro a ha b hb hab
    have ha' := artin_galois_le_lem_2040 E (Finset.mem_range.mp ha)
    have hb' := artin_galois_le_lem_2040 E (Finset.mem_range.mp hb)
    have h2 : V.2 - a * E.m₁ = V.2 - b * E.m₁ := congrArg Prod.snd hab
    have h4 : a * E.m₁ = b * E.m₁ := by omega
    exact Nat.eq_of_mul_eq_mul_right (show 0 < E.m₁ by omega) h4
  rw [e1]
  calc ∑ k ∈ Finset.range (E.artinGaloisDef_166 V), f (E.matrixLinearDef_1342 V k).1 (E.matrixLinearDef_1342 V k).2
      = ∑ x ∈ (Finset.range (E.artinGaloisDef_166 V)).image (E.matrixLinearDef_1342 V), f x.1 x.2 := (Finset.sum_image (f := fun x => f x.1 x.2) hinj).symm
    _ ≤ E.sumDef_312 f V := by
      unfold sumDef_312
      apply Finset.sum_le_sum_of_subset
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' := Finset.mem_range.mp hk
      have h1 := artin_galois_le_lem_2040 E hk'
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩,
        artin_galois_eq_lem_9044 E hV hk'⟩
      show V.2 - k * E.m₁ < E.CoreArithmeticNs2718
      omega

def IsArtinGaloisLtPred28 : Finset ((L ≃ₐ[ℚ] L) × ℕ × ℕ) :=
  (Finset.univ ×ˢ (Finset.range E.CoreArithmeticNs2718 ×ˢ Finset.Icc 1 E.CoreArithmeticNs2718)).filter (fun x => x.2.1 + x.2.2 * E.m₁ < E.CoreArithmeticNs2718)

def sumDef_494 (f : ArtinGaloisNs950 L) (x : (L ≃ₐ[ℚ] L) × ℕ × ℕ) : ℝ :=
  E.expDef_24 x.2.1 * (f (E.MatrixLinearNs718 ^ x.2.2 * x.1) x.2.1 : ℝ) * f x.1 (x.2.1 + x.2.2 * E.m₁)

theorem sum_lt_lem_126 (f : ArtinGaloisNs950 L) : E.CoreArithmeticNs30 f = E.artinGaloisDef_610 * ∑ x ∈ IsArtinGaloisLtPred28 E, sumDef_494 E f x := by
  unfold CoreArithmeticNs30 IsArtinGaloisLtPred28 sumDef_494
  simp only [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

theorem sum_mem_lem_940 : ∀ x ∈ IsArtinGaloisLtPred28 E, E.IsLogExpLePred8 (x.1, x.2.1 + x.2.2 * E.m₁) ∈ E.IsSumProdNeZeroPred := by
  intro x hx
  simp only [IsArtinGaloisLtPred28, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_Icc, true_and] at hx
  exact Finset.mem_image.mpr ⟨(x.1, x.2.1 + x.2.2 * E.m₁),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hx.2⟩, rfl⟩

theorem sum_mem_lem_1134 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) (f : ArtinGaloisNs950 L) :
    ∑ k ∈ Finset.range (E.artinGaloisDef_166 V),
        (E.IsArtinGaloisLtPred58 f V k : ℝ) * E.IsArtinGaloisEqZeroPred6 f V k * (Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) k : ℝ) =
      ∑ x ∈ (IsArtinGaloisLtPred28 E).filter (fun x => E.IsLogExpLePred8 (x.1, x.2.1 + x.2.2 * E.m₁) = V), sumDef_494 E f x := by
  have hm := E.prop_fld_324
  have hT := artin_galois_le_lem_2392 E hV
  have step : ∀ k ∈ Finset.range (E.artinGaloisDef_166 V),
      (E.IsArtinGaloisLtPred58 f V k : ℝ) * E.IsArtinGaloisEqZeroPred6 f V k * (Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) k : ℝ) =
        ∑ k' ∈ Finset.range k, (E.IsArtinGaloisLtPred58 f V k : ℝ) * E.expDef_24 (V.2 - k * E.m₁) * E.IsArtinGaloisLtPred58 f V k' := by
    intro k _
    simp only [Local2.CoreArithmeticNs132.sumDef_474, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    by_cases hz : E.IsArtinGaloisLtPred58 f V k' = 0
    · simp [hz]
    · have polynomial_rings_eq_lem_5442 : E.IsArtinGaloisEqZeroPred6 f V k = E.expDef_24 (V.2 - k * E.m₁) := by
        unfold IsArtinGaloisEqZeroPred6
        exact if_neg fun h => hz (h k' (Finset.mem_range.mp hk'))
      rw [polynomial_rings_eq_lem_5442]
  rw [Finset.sum_congr rfl step, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p : (_ : ℕ) × ℕ => (E.MatrixLinearNs718 ^ p.2 * V.1, V.2 - p.1 * E.m₁, p.1 - p.2))
    (fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => (⟨(E.CoreArithmeticNs2718 - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁ + x.2.2,
      (E.CoreArithmeticNs2718 - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := artin_galois_le_lem_2040 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have h3 : k * 1 ≤ k * E.m₁ := Nat.mul_le_mul le_rfl hm
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have ht := artin_galois_eq_lem_9044 E hV (show k' < E.artinGaloisDef_166 V by omega)
    unfold matrixLinearDef_1342 at ht
    rw [← hs] at ht
    simp only [IsArtinGaloisLtPred28, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and]
    exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, ht⟩
  · rintro ⟨τ, j, d⟩ hx
    simp only [IsArtinGaloisLtPred28, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩, hc⟩, rfl⟩ := hx
    simp only [Finset.mem_sigma, Finset.mem_range, artinGaloisDef_166, IsLogExpLePred8]
    generalize (E.CoreArithmeticNs2718 - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : j + d * E.m₁ + q * E.m₁ = j + (d + q) * E.m₁ := by ring
    rw [e, Nat.add_mul_div_right _ _ (by omega)]
    generalize j / E.m₁ = r
    omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := artin_galois_le_lem_2040 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hn := artin_galois_eq_lem_3800 E hV (show k' < E.artinGaloisDef_166 V by omega)
    have e : k' + (k - k') = k := by omega
    dsimp only
    rw [hs, hn, e]
  · rintro ⟨τ, j, d⟩ hx
    simp only [IsArtinGaloisLtPred28, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩, hc⟩, rfl⟩ := hx
    simp only [IsLogExpLePred8]
    generalize (E.CoreArithmeticNs2718 - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : (q + d) * E.m₁ = q * E.m₁ + d * E.m₁ := add_mul _ _ _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [inv_pow, mul_inv_cancel_left]
    · dsimp only
      rw [e]
      omega
    · dsimp only
      omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := artin_galois_le_lem_2040 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hF : E.MatrixLinearNs718 ^ (k - k') * (E.MatrixLinearNs718 ^ k' * V.1) = E.MatrixLinearNs718 ^ k * V.1 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk'.le]
    have IsHasSumEqPred : E.IsArtinGaloisLtPred58 f V k = f (E.MatrixLinearNs718 ^ k * V.1) (V.2 - k * E.m₁) := by
      unfold IsArtinGaloisLtPred58
      exact if_pos hk
    have h_step_hyp_19030 : E.IsArtinGaloisLtPred58 f V k' = f (E.MatrixLinearNs718 ^ k' * V.1) (V.2 - k' * E.m₁) := by
      unfold IsArtinGaloisLtPred58
      exact if_pos (by omega)
    simp only [sumDef_494, hs, hF, IsHasSumEqPred, h_step_hyp_19030]
    ring

end ArtinGaloisNs564

open Classical in
theorem sum_mem_lem_422 (f : ArtinGaloisNs950 L) :
    E.artinGaloisDef_610 * ∑ V ∈ E.IsSumProdNeZeroPred, ∑ k ∈ Finset.range (E.artinGaloisDef_166 V),
      (E.IsArtinGaloisLtPred58 f V k : ℝ) * E.IsArtinGaloisEqZeroPred6 f V k * (Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) k : ℝ) = E.CoreArithmeticNs30 f := by
  rw [ArtinGaloisNs564.sum_lt_lem_126 E f, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => E.IsLogExpLePred8 (x.1, x.2.1 + x.2.2 * E.m₁)) (ArtinGaloisNs564.sum_mem_lem_940 E)]
  congr 1
  exact Finset.sum_congr rfl fun V hV => ArtinGaloisNs564.sum_mem_lem_1134 E hV f

theorem sum_le_lem_1568 (f : ArtinGaloisNs950 L) {F : ℕ} (hF : ∀ V, E.sumDef_312 f V ≤ F) :
    E.artinGaloisDef_610 * ∑ V ∈ E.IsSumProdNeZeroPred, ∑ j ∈ Finset.range F, E.artinGaloisDef_1282 f V j + E.CoreArithmeticNs30 f -
        E.artinGaloisDef_610 * (E.g.β / E.sc.T * ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 f V : ℝ)) ≤
      E.artinGaloisDef_610 * ∑ V ∈ E.IsSumProdNeZeroPred, ∑ k ∈ Finset.range (E.artinGaloisDef_166 V), ∑ j ∈ Finset.range (E.IsArtinGaloisLtPred58 f V k),
        E.artinGaloisDef_1208 f V k j := by
  have hβ := E.g.val_fld_5168
  have hP : (0 : ℝ) < (E.P : ℝ) := by
    have h5 : 5 ≤ E.P := E.core_arithmetic_le_lem_6742
    exact_mod_cast (show 0 < E.P by omega)
  have ht : 0 < E.g.β / E.sc.T := div_pos hβ (by linarith [E.sc.artin_galois_le_lem_1846])
  have matrix_eq_zero_lem_168 : 0 ≤ E.artinGaloisDef_610 := by
    unfold artinGaloisDef_610
    have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
    exact mul_nonneg (by linarith) E.g.val_fld_6058.le
  have hμ : ∀ V k, 0 ≤ E.IsArtinGaloisEqZeroPred6 f V k := by
    intro V k
    have hl : 0 < E.expDef_24 (E.matrixLinearDef_1342 V k).2 := mul_pos hβ (Real.exp_pos _)
    unfold IsArtinGaloisEqZeroPred6
    split_ifs
    · exact div_nonneg hl.le hP.le
    · exact hl.le
  have key : ∀ V ∈ E.IsSumProdNeZeroPred,
      ∑ j ∈ Finset.range F, E.artinGaloisDef_1282 f V j +
          ∑ k ∈ Finset.range (E.artinGaloisDef_166 V),
            (E.IsArtinGaloisLtPred58 f V k : ℝ) * E.IsArtinGaloisEqZeroPred6 f V k * (Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) k : ℝ) -
          E.g.β / E.sc.T * (E.sumDef_312 f V : ℝ) ≤
        ∑ k ∈ Finset.range (E.artinGaloisDef_166 V), ∑ j ∈ Finset.range (E.IsArtinGaloisLtPred58 f V k), E.artinGaloisDef_1208 f V k j := by
    intro V hV
    simp only [artinGaloisDef_1282, artinGaloisDef_1208]
    have h_step_hyp_54352 : ∀ i < E.artinGaloisDef_166 V, 0 ≤ E.IsArtinGaloisEqZeroPred6 f V i := fun i _ => hμ V i
    have val_fld_2332 := Local2.CoreArithmeticNs132.sum_mem_lem_1810 (h := E.artinGaloisDef_166 V) (f := E.IsArtinGaloisLtPred58 f V) (μ := E.IsArtinGaloisEqZeroPred6 f V) h_step_hyp_54352
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ k ∈ Finset.range (E.artinGaloisDef_166 V),
        ∑ j ∈ Finset.range (E.IsArtinGaloisLtPred58 f V k),
            Local2.CoreArithmeticNs132.tangent_2 (E.artinGaloisDef_166 V) (E.IsArtinGaloisLtPred58 f V) (E.IsArtinGaloisEqZeroPred6 f V) k j -
          (E.IsArtinGaloisLtPred58 f V k : ℝ) * (E.g.β / E.sc.T) ≤
        ∑ j ∈ Finset.range (E.IsArtinGaloisLtPred58 f V k),
          Local2.CoreArithmeticNs132.IsCombinatoricsGraphLePred6 (E.artinGaloisDef_166 V) (E.IsArtinGaloisLtPred58 f V) (E.IsArtinGaloisEqZeroPred6 f V) (E.g.β / E.sc.T) k j :=
      fun k _ => Local2.CoreArithmeticNs132.sum_le_lem_1224 ht (hμ V k)
    have h_eq_hyp_1262 := Finset.sum_le_sum polynomial_rings_le_of_mvpoly_poly_lem_152
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h_eq_hyp_1262
    have hc : (∑ k ∈ Finset.range (E.artinGaloisDef_166 V), (E.IsArtinGaloisLtPred58 f V k : ℝ)) =
        (Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) (E.artinGaloisDef_166 V) : ℝ) := by
      simp [Local2.CoreArithmeticNs132.sumDef_474]
    rw [hc] at h_eq_hyp_1262
    have hcs : (Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) (E.artinGaloisDef_166 V) : ℝ) ≤ E.sumDef_312 f V := by
      exact_mod_cast ArtinGaloisNs564.artin_galois_le_lem_780 E hV f
    have hct := mul_le_mul_of_nonneg_left hcs ht.le
    have hσ : ∑ j ∈ Finset.range F, Local2.CoreArithmeticNs132.matrixDetDef (E.artinGaloisDef_166 V) (E.IsArtinGaloisLtPred58 f V) (E.IsArtinGaloisEqZeroPred6 f V) j ≤
        ∑ j ∈ Finset.range (Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) (E.artinGaloisDef_166 V)),
          Local2.CoreArithmeticNs132.matrixDetDef (E.artinGaloisDef_166 V) (E.IsArtinGaloisLtPred58 f V) (E.IsArtinGaloisEqZeroPred6 f V) j := by
      rcases le_total F (Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) (E.artinGaloisDef_166 V)) with hle | hle
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          fun j _ _ => Local2.CoreArithmeticNs132.combinatorics_graph_le_lem_702 h_step_hyp_54352 j
      · have e := Finset.sum_range_add_sum_Ico
          (fun j => Local2.CoreArithmeticNs132.matrixDetDef (E.artinGaloisDef_166 V) (E.IsArtinGaloisLtPred58 f V) (E.IsArtinGaloisEqZeroPred6 f V) j) hle
        have hz : ∑ j ∈ Finset.Ico (Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) (E.artinGaloisDef_166 V)) F,
            Local2.CoreArithmeticNs132.matrixDetDef (E.artinGaloisDef_166 V) (E.IsArtinGaloisLtPred58 f V) (E.IsArtinGaloisEqZeroPred6 f V) j = 0 :=
          Finset.sum_eq_zero fun j hj => Local2.CoreArithmeticNs132.combinatorics_graph_eq_zero_lem_254 (Finset.mem_Ico.mp hj).1
        linarith
    linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← sum_mem_lem_422 E f, ← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hsum matrix_eq_zero_lem_168

end ArtinDedekindLSeries.SchemesCurvesNs564

end
