module
public import Proofs.PolynomialRings.PolynomialRingsNs284CoreArithmeticNs1836
import Proofs.WittSubspace.PolynomialRingsNs1850FinPlaceNe
import Proofs.WittSubspace.GeneratedCotangentIdealNormIdeal

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs284
open NumberField Height Module MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {F : Type} [Field F] [NumberField F]

theorem log_height_le_lem_30 (z : Fin (r + 1) → F) (c : S → F) : logHeight z ≤ logHeight (schemesCurvesDef_318 z c) := by
  have h : z = schemesCurvesDef_318 z c ∘ fun l => abelianHeightsDef_4 S r (l, none) := by
    funext l
    simp [schemesCurvesDef_318, suppCoeffDef]
  calc logHeight z = logHeight (schemesCurvesDef_318 z c ∘ fun l => abelianHeightsDef_4 S r (l, none)) := congrArg _ h
    _ ≤ logHeight (schemesCurvesDef_318 z c) := logHeight_comp_le _ _

private theorem prime_spectrum_log_height_ideal_norm_le_lem (x : F) :
    ∑ᶠ w : FinitePlace F, (if 1 < w x then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hpos := Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.fin_place_supp_eq_lem_2 x
  have hfin : ∑ᶠ w : FinitePlace F,
      (if 1 < w x then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        ∑ᶠ w : FinitePlace F, Real.posLog (w x) := by
    refine finsum_le_finsum (hpos.subset fun w hw => ?_) hpos fun w => ?_
    · have h1 : 1 < w x := by
        by_contra h
        exact hw (if_neg h)
      exact ne_of_gt (lt_of_lt_of_le (Real.log_pos h1) (le_max_right _ _))
    · split_ifs with h
      · exact (Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.ideal_norm_ideal_le_of_fin_place_lem_34 w h).trans (le_max_right _ _)
      · exact Real.posLog_nonneg
  linarith

private theorem witt_subspace_exists_of_mvpoly_poly_lem_2 {k : Type} [Field k] {ι ι'' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι'' → MvPolynomial (Fin (dim S r + 1)) k} (ω : PolynomialRingsNs1216 ρ) (ω' : PolynomialRingsNs1216 ρ') (hΛ : ω'.Λ = mvpolyPolyDef_1274 ω.Λ)
    (z : Fin (r + 1) → F) (c : S → F) (w : FinitePlace F)
    (hY : ∀ o, ω'.Λ o = ∅ → ∃ j, w (schemesCurvesDef_318 z c o) < w (schemesCurvesDef_318 z c j))
    (hz : ¬ ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)) :
    ∃ s, 1 < w (c s) ∨ 1 < w (c s)⁻¹ ∨ 1 < w (1 - c s)⁻¹ := by
  push_neg at hz
  obtain ⟨o, ho, hmax⟩ := hz
  have h_eq_hyp_8132 : ω'.Λ (abelianHeightsDef_4 S r (o, none)) = ∅ := by
    rw [hΛ]
    ext j'
    simp [mvpolyPolyDef_1274, ho]
  obtain ⟨j, hj⟩ := hY _ h_eq_hyp_8132
  have h_eq_hyp_8526 : suppCoeffDef c (none : CoreArithmeticNs1836 S) = 1 := rfl
  simp only [schemesCurvesDef_318, Equiv.symm_apply_apply, h_eq_hyp_8526, mul_one, map_mul] at hj
  have core_arithmetic_eq_lem_15176 : 1 < w (suppCoeffDef c ((abelianHeightsDef_4 S r).symm j).2) := by
    by_contra h
    push_neg at h
    have := mul_le_mul (hmax ((abelianHeightsDef_4 S r).symm j).1) h (by positivity) (by positivity)
    linarith
  generalize ((abelianHeightsDef_4 S r).symm j).2 = κ at core_arithmetic_eq_lem_15176
  rcases κ with _ | ⟨s, t⟩
  · simp [suppCoeffDef] at core_arithmetic_eq_lem_15176
  refine ⟨s, ?_⟩
  fin_cases t
  · simp [suppCoeffDef] at core_arithmetic_eq_lem_15176
    exact Or.inl core_arithmetic_eq_lem_15176
  · simp [suppCoeffDef] at core_arithmetic_eq_lem_15176
    exact Or.inr (Or.inl (by simpa using core_arithmetic_eq_lem_15176))
  · simp [suppCoeffDef] at core_arithmetic_eq_lem_15176
    have hle := FinitePlace.add_le w 1 (-c s)
    rw [← sub_eq_add_neg, map_one, map_neg_eq_map] at hle
    rcases lt_max_iff.1 (lt_of_lt_of_le core_arithmetic_eq_lem_15176 hle) with h | h
    · exact absurd h (lt_irrefl 1)
    · exact Or.inl h
  · simp [suppCoeffDef] at core_arithmetic_eq_lem_15176
    exact Or.inr (Or.inr (by simpa using core_arithmetic_eq_lem_15176))

private theorem ideal_norm_ideal_le_of_fin_place_log_height_lem {ι : Type} [Fintype ι] (CoreArithmeticStruct98 CoreArithmeticNs2170 : FinitePlace F → Prop)
    {detDef_12 : DecidablePred CoreArithmeticStruct98} {mvpoly_poly_tot_deg_le_lem_236 : DecidablePred CoreArithmeticNs2170} (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (h_lt_hyp_340 : ∀ w, CoreArithmeticNs2170 w → CoreArithmeticStruct98 w) (h_step_hyp_30768 : ∀ w, CoreArithmeticStruct98 w → CoreArithmeticNs2170 w ∨ ∃ i, 1 < w (x i)) {B : ℝ}
    (hB : ∑ i, logHeight₁ (x i) ≤ B) :
    ∑ᶠ w, (if CoreArithmeticStruct98 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ∑ᶠ w, (if CoreArithmeticNs2170 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) + B := by
  have hN : ∀ w : FinitePlace F, 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_pos <| by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have matrix_linear_le_lem_796 : ∀ i, {w : FinitePlace F | 1 < w (x i)}.Finite := fun i =>
    (FinitePlace.hasFiniteMulSupport (hx i)).subset fun w hw => ne_of_gt hw
  have hH : 0 ≤ ∑ i, logHeight₁ (x i) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  by_cases hfin : {w | CoreArithmeticNs2170 w}.Finite
  swap
  · have hinf : (Function.support fun w : FinitePlace F =>
        if CoreArithmeticStruct98 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Infinite := fun h =>
      hfin (h.subset fun w hw => by
        simp only [Function.mem_support]
        rw [if_pos (h_lt_hyp_340 w hw)]
        exact (hN w).ne')
    rw [finsum_of_infinite_support hinf]
    exact add_nonneg (finsum_nonneg fun w => ite_nonneg (hN w).le le_rfl) (hH.trans hB)
  have h_supp_finite_hyp_2 : ({w | CoreArithmeticNs2170 w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)}).Finite :=
    hfin.union (Set.finite_iUnion matrix_linear_le_lem_796)
  have hsub : ∀ (Q : FinitePlace F → Prop) [DecidablePred Q],
      (∀ w, Q w → w ∈ {w | CoreArithmeticNs2170 w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)}) →
      (Function.support fun w => if Q w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ⊆
        h_supp_finite_hyp_2.toFinset := by
    intro Q _ hQ w hw
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hw (if_neg fun hq => h (hQ w hq))
  have h_eq_hyp_4784 : ∀ w, CoreArithmeticStruct98 w → w ∈ {w | CoreArithmeticNs2170 w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)} := fun w hw =>
    (h_step_hyp_30768 w hw).elim Or.inl fun ⟨i, hi⟩ => Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
  have hi : ∀ i, ∑ w ∈ h_supp_finite_hyp_2.toFinset,
      (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤ logHeight₁ (x i) := by
    intro i
    rw [← finsum_eq_sum_of_support_subset _ (hsub (fun w => 1 < w (x i)) fun w hw => Or.inr (Set.mem_iUnion.2 ⟨i, hw⟩))]
    exact prime_spectrum_log_height_ideal_norm_le_lem (x i)
  rw [finsum_eq_sum_of_support_subset _ (hsub CoreArithmeticStruct98 h_eq_hyp_4784),
    finsum_eq_sum_of_support_subset _ (hsub CoreArithmeticNs2170 fun w hw => Or.inl hw)]
  calc ∑ w ∈ h_supp_finite_hyp_2.toFinset, (if CoreArithmeticStruct98 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      ≤ ∑ w ∈ h_supp_finite_hyp_2.toFinset, ((if CoreArithmeticNs2170 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          ∑ i, (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hs : 0 ≤ ∑ i, (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) :=
          Finset.sum_nonneg fun i _ => ite_nonneg (hN w).le le_rfl
        have h_step_hyp_21172 : 0 ≤ if CoreArithmeticNs2170 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 :=
          ite_nonneg (hN w).le le_rfl
        by_cases hY : CoreArithmeticStruct98 w
        · rw [if_pos hY]
          rcases h_step_hyp_30768 w hY with hz | ⟨i, hxi⟩
          · rw [if_pos hz]
            linarith
          · have h1 := Finset.single_le_sum
              (f := fun j => if 1 < w (x j) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
              (fun j _ => ite_nonneg (hN w).le le_rfl) (Finset.mem_univ i)
            simp only [if_pos hxi] at h1
            linarith
        · rw [if_neg hY]
          exact add_nonneg h_step_hyp_21172 hs
    _ = ∑ w ∈ h_supp_finite_hyp_2.toFinset, (if CoreArithmeticNs2170 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          ∑ i, ∑ w ∈ h_supp_finite_hyp_2.toFinset,
            (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ _ := add_le_add le_rfl ((Finset.sum_le_sum fun i _ => hi i).trans hB)

theorem log_height_finrank_le_of_mvpoly_poly_lem_24 {k : Type} [Field k] {ι ι'' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι'' → MvPolynomial (Fin (dim S r + 1)) k} (ω : PolynomialRingsNs1216 ρ) (ω' : PolynomialRingsNs1216 ρ') (hΛ : ω'.Λ = mvpolyPolyDef_1274 ω.Λ)
    (z : Fin (r + 1) → F) (c : S → F) (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) :
    ω'.IsPrimeSpectrumIdealNormIdealExistsPred14 (schemesCurvesDef_318 z c) ≤
      ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + ∑ s, (3 * logHeight₁ (c s) + finrank ℚ F * Real.log 2) := by
  have hc' : ∀ s, 1 - c s ≠ 0 := fun s h => hc1 s (sub_eq_zero.1 h).symm
  have h_lt_hyp_340 : ∀ w : FinitePlace F, (∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)) →
      ∀ o, ω'.Λ o = ∅ → ∃ j, w (schemesCurvesDef_318 z c o) < w (schemesCurvesDef_318 z c j) := by
    intro w hw o' ho'
    rw [hΛ] at ho'
    have h2 : ((abelianHeightsDef_4 S r).symm o').2 = none := by
      by_contra h
      have hm : o' ∈ mvpolyPolyDef_1274 ω.Λ o' := by simp [mvpolyPolyDef_1274, h]
      rw [ho'] at hm
      simp at hm
    have h1 : ω.Λ ((abelianHeightsDef_4 S r).symm o').1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hm' : abelianHeightsDef_4 S r (m, none) ∈ mvpolyPolyDef_1274 ω.Λ o' := by simp [mvpolyPolyDef_1274, hm, h2]
      rw [ho'] at hm'
      simp at hm'
    obtain ⟨j, hj⟩ := hw _ h1
    refine ⟨abelianHeightsDef_4 S r (j, none), ?_⟩
    simp only [schemesCurvesDef_318, Equiv.symm_apply_apply, h2]
    simpa [suppCoeffDef] using hj
  rw [PolynomialRingsNs1850.fin_place_ideal_norm_exists_of_sum_lem_2 ω', PolynomialRingsNs1850.fin_place_ideal_norm_exists_of_sum_lem_2 ω]
  refine ideal_norm_ideal_le_of_fin_place_log_height_lem (fun w => ∀ o, ω'.Λ o = ∅ → ∃ j, w (schemesCurvesDef_318 z c o) < w (schemesCurvesDef_318 z c j))
    (fun w => ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j))
    (fun p : S × Fin 3 => ![c p.1, (c p.1)⁻¹, (1 - c p.1)⁻¹] p.2) ?_ h_lt_hyp_340 ?_ ?_
  · rintro ⟨s, i⟩
    fin_cases i <;> simp [hc0 s, hc' s]
  · intro w hw
    by_cases hz : ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)
    · exact Or.inl hz
    · obtain ⟨s, hs⟩ := witt_subspace_exists_of_mvpoly_poly_lem_2 ω ω' hΛ z c w hw hz
      right
      rcases hs with h | h | h
      · exact ⟨(s, 0), by simpa using h⟩
      · exact ⟨(s, 1), by simpa using h⟩
      · exact ⟨(s, 2), by simpa using h⟩
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 := logHeight₁_sub_le (1 : F) (c s)
    rw [logHeight₁_one, NumberField.totalWeight_eq_finrank] at h1
    simp [Fin.sum_univ_three, logHeight₁_inv]
    linarith

end Corollaries.LogCotangent.PolynomialRingsNs284
