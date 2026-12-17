module
public import Proofs.MvPolynomial.MvpolyFinsetCard17
import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero2
import Proofs.NumberField.NumberFieldPlaceIdealLe5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs961
open NumberField Height Module MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_2274 (z : Fin (r + 1) → F) (c : S → F) : logHeight z ≤ logHeight (aux_sym_3969 z c) := by
  have h : z = aux_sym_3969 z c ∘ fun l => aux_decl_164 S r (l, none) := by
    funext l
    simp [aux_sym_3969, aux_sym_317]
  calc logHeight z = logHeight (aux_sym_3969 z c ∘ fun l => aux_decl_164 S r (l, none)) := congrArg _ h
    _ ≤ logHeight (aux_sym_3969 z c) := logHeight_comp_le _ _

private theorem ideal_log_le_lem_5 (x : F) :
    ∑ᶠ w : FinitePlace F, (if 1 < w x then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hpos := AuxNs3019.AuxNs4389.aux_sym_7037.AuxNs379.place_lem_3 x
  have hfin : ∑ᶠ w : FinitePlace F,
      (if 1 < w x then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        ∑ᶠ w : FinitePlace F, Real.posLog (w x) := by
    refine finsum_le_finsum (hpos.subset fun w hw => ?_) hpos fun w => ?_
    · have h1 : 1 < w x := by
        by_contra h
        exact hw (if_neg h)
      exact ne_of_gt (lt_of_lt_of_le (Real.log_pos h1) (le_max_right _ _))
    · split_ifs with h
      · exact (AuxNs3019.AuxNs4389.aux_sym_7037.AuxNs379.ideal_log_le_of_place_lem_7 w h).trans (le_max_right _ _)
      · exact Real.posLog_nonneg
  linarith

private theorem lt_of_place_mvpoly_lem {k : Type} [Field k] {ι ι'' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι'' → MvPolynomial (Fin (dim S r + 1)) k} (ω : AuxNs3590 ρ) (ω' : AuxNs3590 ρ') (hΛ : ω'.Λ = aux_sym_9638 ω.Λ)
    (z : Fin (r + 1) → F) (c : S → F) (w : FinitePlace F)
    (hY : ∀ o, ω'.Λ o = ∅ → ∃ j, w (aux_sym_3969 z c o) < w (aux_sym_3969 z c j))
    (hz : ¬ ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)) :
    ∃ s, 1 < w (c s) ∨ 1 < w (c s)⁻¹ ∨ 1 < w (1 - c s)⁻¹ := by
  push_neg at hz
  obtain ⟨o, ho, hmax⟩ := hz
  have h_step_46660 : ω'.Λ (aux_decl_164 S r (o, none)) = ∅ := by
    rw [hΛ]
    ext j'
    simp [aux_sym_9638, ho]
  obtain ⟨j, hj⟩ := hY _ h_step_46660
  have h_step_48820 : aux_sym_317 c (none : AuxNs3155 S) = 1 := rfl
  simp only [aux_sym_3969, Equiv.symm_apply_apply, h_step_48820, mul_one, map_mul] at hj
  have aux_sym_6589 : 1 < w (aux_sym_317 c ((aux_decl_164 S r).symm j).2) := by
    by_contra h
    push_neg at h
    have := mul_le_mul (hmax ((aux_decl_164 S r).symm j).1) h (by positivity) (by positivity)
    linarith
  generalize ((aux_decl_164 S r).symm j).2 = κ at aux_sym_6589
  rcases κ with _ | ⟨s, t⟩
  · simp [aux_sym_317] at aux_sym_6589
  refine ⟨s, ?_⟩
  fin_cases t
  · simp [aux_sym_317] at aux_sym_6589
    exact Or.inl aux_sym_6589
  · simp [aux_sym_317] at aux_sym_6589
    exact Or.inr (Or.inl (by simpa using aux_sym_6589))
  · simp [aux_sym_317] at aux_sym_6589
    have hle := FinitePlace.add_le w 1 (-c s)
    rw [← sub_eq_add_neg, map_one, map_neg_eq_map] at hle
    rcases lt_max_iff.1 (lt_of_lt_of_le aux_sym_6589 hle) with h | h
    · exact absurd h (lt_irrefl 1)
    · exact Or.inl h
  · simp [aux_sym_317] at aux_sym_6589
    exact Or.inr (Or.inr (by simpa using aux_sym_6589))

private theorem ideal_log_le_of_place_lem_3 {ι : Type} [Fintype ι] (aux_sym_2618 aux_sym_5771 : FinitePlace F → Prop)
    {aux_sym_5730 : DecidablePred aux_sym_2618} {aux_sym_9322 : DecidablePred aux_sym_5771} (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (h_step_8591 : ∀ w, aux_sym_5771 w → aux_sym_2618 w) (h_step_27161 : ∀ w, aux_sym_2618 w → aux_sym_5771 w ∨ ∃ i, 1 < w (x i)) {B : ℝ}
    (hB : ∑ i, logHeight₁ (x i) ≤ B) :
    ∑ᶠ w, (if aux_sym_2618 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ∑ᶠ w, (if aux_sym_5771 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) + B := by
  have hN : ∀ w : FinitePlace F, 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_pos <| by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have aux_sym_3753 : ∀ i, {w : FinitePlace F | 1 < w (x i)}.Finite := fun i =>
    (FinitePlace.hasFiniteMulSupport (hx i)).subset fun w hw => ne_of_gt hw
  have hH : 0 ≤ ∑ i, logHeight₁ (x i) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  by_cases hfin : {w | aux_sym_5771 w}.Finite
  swap
  · have hinf : (Function.support fun w : FinitePlace F =>
        if aux_sym_2618 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Infinite := fun h =>
      hfin (h.subset fun w hw => by
        simp only [Function.mem_support]
        rw [if_pos (h_step_8591 w hw)]
        exact (hN w).ne')
    rw [finsum_of_infinite_support hinf]
    exact add_nonneg (finsum_nonneg fun w => ite_nonneg (hN w).le le_rfl) (hH.trans hB)
  have h_step_16102 : ({w | aux_sym_5771 w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)}).Finite :=
    hfin.union (Set.finite_iUnion aux_sym_3753)
  have hsub : ∀ (Q : FinitePlace F → Prop) [DecidablePred Q],
      (∀ w, Q w → w ∈ {w | aux_sym_5771 w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)}) →
      (Function.support fun w => if Q w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ⊆
        h_step_16102.toFinset := by
    intro Q _ hQ w hw
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hw (if_neg fun hq => h (hQ w hq))
  have h_step_27748 : ∀ w, aux_sym_2618 w → w ∈ {w | aux_sym_5771 w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)} := fun w hw =>
    (h_step_27161 w hw).elim Or.inl fun ⟨i, hi⟩ => Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
  have hi : ∀ i, ∑ w ∈ h_step_16102.toFinset,
      (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤ logHeight₁ (x i) := by
    intro i
    rw [← finsum_eq_sum_of_support_subset _ (hsub (fun w => 1 < w (x i)) fun w hw => Or.inr (Set.mem_iUnion.2 ⟨i, hw⟩))]
    exact ideal_log_le_lem_5 (x i)
  rw [finsum_eq_sum_of_support_subset _ (hsub aux_sym_2618 h_step_27748),
    finsum_eq_sum_of_support_subset _ (hsub aux_sym_5771 fun w hw => Or.inl hw)]
  calc ∑ w ∈ h_step_16102.toFinset, (if aux_sym_2618 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      ≤ ∑ w ∈ h_step_16102.toFinset, ((if aux_sym_5771 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          ∑ i, (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hs : 0 ≤ ∑ i, (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) :=
          Finset.sum_nonneg fun i _ => ite_nonneg (hN w).le le_rfl
        have h_step_18726 : 0 ≤ if aux_sym_5771 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 :=
          ite_nonneg (hN w).le le_rfl
        by_cases hY : aux_sym_2618 w
        · rw [if_pos hY]
          rcases h_step_27161 w hY with hz | ⟨i, hxi⟩
          · rw [if_pos hz]
            linarith
          · have h1 := Finset.single_le_sum
              (f := fun j => if 1 < w (x j) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
              (fun j _ => ite_nonneg (hN w).le le_rfl) (Finset.mem_univ i)
            simp only [if_pos hxi] at h1
            linarith
        · rw [if_neg hY]
          exact add_nonneg h_step_18726 hs
    _ = ∑ w ∈ h_step_16102.toFinset, (if aux_sym_5771 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          ∑ i, ∑ w ∈ h_step_16102.toFinset,
            (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ _ := add_le_add le_rfl ((Finset.sum_le_sum fun i _ => hi i).trans hB)

theorem finrank_log_le_of_mvpoly_lem {k : Type} [Field k] {ι ι'' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι'' → MvPolynomial (Fin (dim S r + 1)) k} (ω : AuxNs3590 ρ) (ω' : AuxNs3590 ρ') (hΛ : ω'.Λ = aux_sym_9638 ω.Λ)
    (z : Fin (r + 1) → F) (c : S → F) (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) :
    ω'.aux_sym_2182 (aux_sym_3969 z c) ≤
      ω.aux_sym_2182 z + ∑ s, (3 * logHeight₁ (c s) + finrank ℚ F * Real.log 2) := by
  have hc' : ∀ s, 1 - c s ≠ 0 := fun s h => hc1 s (sub_eq_zero.1 h).symm
  have h_step_8591 : ∀ w : FinitePlace F, (∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)) →
      ∀ o, ω'.Λ o = ∅ → ∃ j, w (aux_sym_3969 z c o) < w (aux_sym_3969 z c j) := by
    intro w hw o' ho'
    rw [hΛ] at ho'
    have h2 : ((aux_decl_164 S r).symm o').2 = none := by
      by_contra h
      have hm : o' ∈ aux_sym_9638 ω.Λ o' := by simp [aux_sym_9638, h]
      rw [ho'] at hm
      simp at hm
    have h1 : ω.Λ ((aux_decl_164 S r).symm o').1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hm' : aux_decl_164 S r (m, none) ∈ aux_sym_9638 ω.Λ o' := by simp [aux_sym_9638, hm, h2]
      rw [ho'] at hm'
      simp at hm'
    obtain ⟨j, hj⟩ := hw _ h1
    refine ⟨aux_decl_164 S r (j, none), ?_⟩
    simp only [aux_sym_3969, Equiv.symm_apply_apply, h2]
    simpa [aux_sym_317] using hj
  rw [AuxNs5524.place_ideal_lt_of_number_field_lem ω', AuxNs5524.place_ideal_lt_of_number_field_lem ω]
  refine ideal_log_le_of_place_lem_3 (fun w => ∀ o, ω'.Λ o = ∅ → ∃ j, w (aux_sym_3969 z c o) < w (aux_sym_3969 z c j))
    (fun w => ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j))
    (fun p : S × Fin 3 => ![c p.1, (c p.1)⁻¹, (1 - c p.1)⁻¹] p.2) ?_ h_step_8591 ?_ ?_
  · rintro ⟨s, i⟩
    fin_cases i <;> simp [hc0 s, hc' s]
  · intro w hw
    by_cases hz : ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)
    · exact Or.inl hz
    · obtain ⟨s, hs⟩ := lt_of_place_mvpoly_lem ω ω' hΛ z c w hw hz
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

end AuxNs3019.AuxNs3294.AuxNs961
