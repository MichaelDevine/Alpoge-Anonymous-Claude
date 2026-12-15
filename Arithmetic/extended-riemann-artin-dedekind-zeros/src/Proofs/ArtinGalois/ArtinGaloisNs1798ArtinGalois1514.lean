module

public import Proofs.ArtinGalois.ArtinGaloisNs2008ClosedAbsExists
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart10
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008.ArtinGaloisNs1798
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_lem_1514 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ (F : E.ArtinGaloisNs662) (j : ℕ),
    E.ArtinGaloisNs1166 F.m' F.r (E.Z ^ k)⁻¹ (F.e j) := by
  intro k
  obtain ⟨c, hc⟩ := SchemesCurvesNs564.artin_galois_le_lem_806 hH k
  refine ⟨c, fun E hE F j => ?_⟩
  let v : SchemesCurvesNs564.ConvexMeasureNs1294 L := fun τ' i' k' =>
    if τ' = F.τ ∧ i' = F.i then (F.α (k' + j) / (E.A : ℝ)).toNNReal else 0
  let f : SchemesCurvesNs564.ArtinGaloisNs950 L := fun τ' i' => if τ' = F.τ ∧ i' = F.i then F.r else 0
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [SchemesCurvesNs564.A]
    exact Real.coe_toNNReal _ (mul_pos hβ (lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82)).le
  have h_ne_zero_hyp_1938 : 0 < (E.A : ℝ) := by rw [hA]; exact mul_pos hβ (lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82)
  have core_arithmetic_eq_lem_15176 : E.convex_measure_ne_zero_lem_166 v = F.e j := by
    funext τ' k' μ
    simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, SchemesCurvesNs564.ArtinGaloisNs662.e, SchemesCurvesNs564.artinGaloisDef_76, v]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl, Finset.sum_eq_single_of_mem F.i (Finset.mem_range.2 F.finrank_lt_of_prime_lem_2)]
      · simp
      · intro b _ hb
        simp [hb]
    · simp [hτ]
  have hm' : 1 ≤ F.m' := le_trans F.prop_fld_1336 F.combinatorics_graph_le_lem_680
  rw [← core_arithmetic_eq_lem_15176]
  refine hc E hE F.m' F.r v f hm' F.prop_fld_1690 F.prop_fld_2122 ?_ ?_ ?_ ?_ ?_
  · have h1 : (F.r : ℝ) ≤ F.m' := by exact_mod_cast F.r_le
    have h2 : E.Z ≤ E.Z ^ 3 := by
      calc E.Z = E.Z ^ 1 := (pow_one _).symm
        _ ≤ E.Z ^ 3 := pow_le_pow_right₀ IsConvexMeasureExistsPred82 (by norm_num)
    linarith [F.prop_fld_1690]
  · intro τ' i'
    simp only [f]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  · rw [core_arithmetic_eq_lem_15176]
    exact ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F j
  · rw [core_arithmetic_eq_lem_15176]
    intro τ' k' μ
    simp only [SchemesCurvesNs564.ArtinGaloisNs662.e, SchemesCurvesNs564.artinGaloisDef_76, SchemesCurvesNs564.IsSubmoduleIffPred]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j' => if k' < f F.τ j' then
        (E.artinGaloisDef_566 j').indicator 1 μ else 0) (fun _ _ => zero_le) (Finset.mem_range.2 F.finrank_lt_of_prime_lem_2))
      simp only [f, and_self, if_true]
      by_cases hk : k' < F.r
      · rw [if_pos hk]
        refine mul_le_of_le_one_left zero_le ?_
        rw [Real.toNNReal_le_one, div_le_one h_ne_zero_hyp_1938, hA]
        exact le_trans (F.witt_subspace_le_lem_304 _) (F.prop_fld_866 _)
      · rw [F.prop_fld_196 (k' + j) (by omega)]
        simp
    · rw [if_neg hτ]
      exact zero_le
  · intro V
    unfold SchemesCurvesNs564.sumDef_312
    have hf : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f x.1 x.2 = if x = (F.τ, F.i) then F.r else 0 := by
      intro x
      simp only [f, Prod.ext_iff]
    simp only [hf]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008.ArtinGaloisNs1798

end
