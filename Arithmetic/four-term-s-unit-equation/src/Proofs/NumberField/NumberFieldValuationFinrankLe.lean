import Proofs.NumberField.NumberFieldPlaceFinrank22

noncomputable section
namespace aux_sym_5167.F
open NumberField Module IsDedekindDomain aux_sym_5167.aux_sym_349

namespace NumberFieldValuationNs8
variable {F : Type} [Field F] [NumberField F]

def wt (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)
theorem aux_le_lem_7761 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ wt v := Real.log_natCast_nonneg _
def aux_sym_9380 (x : F) (v : HeightOneSpectrum (𝓞 F)) : Prop := v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1

theorem aux_lem_351 (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) ≤ 1 := v.valuation_le_one a
theorem aux_lem_219 (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) < 1 ↔ a ∈ v.asIdeal :=
  v.valuation_lt_one_iff_mem a
theorem aux_lem_611 (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) = 1 ↔ a ∉ v.asIdeal := by
  rw [← aux_lem_219, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (aux_lem_351 v a) h⟩

theorem finset_mem_lem_5 {y : 𝓞 F} (hy : y ≠ 0) : ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, y ∈ v.asIdeal → v ∈ T := by
  have h : (Ideal.span {y} : Ideal (𝓞 F)) ≠ 0 := mt Ideal.span_singleton_eq_bot.1 hy
  exact ⟨(Ideal.finite_factors h).toFinset, fun v aux_sym_6589 =>
    (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 aux_sym_6589)⟩

open Classical in
theorem finrank_sum_eq_of_finset_lem_2 (x : F) {T : Finset (HeightOneSpectrum (𝓞 F))} (h : ∀ v, aux_sym_9380 x v → v ∈ T) :
    finrank ℚ F * aux_sym_4157.finrankIdealLogDef_6 x = ∑ v ∈ T, if aux_sym_9380 x v then wt v else 0 := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have e : ∀ v : HeightOneSpectrum (𝓞 F), (∑ᶠ (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) = if aux_sym_9380 x v then wt v else 0 := fun v =>
    finsum_eq_if (p := aux_sym_9380 x v) (x := wt v)
  rw [aux_sym_4157.finrankIdealLogDef_6, mul_div_cancel₀ _ hd, finsum_congr e]
  refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => h v ?_
  by_contra hb
  exact aux_sym_6589 (if_neg hb)

open Classical in
theorem ideal_log_le_of_finset_lem_8 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {P : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ v, P v → I ≤ v.asIdeal) :
    ∑ v ∈ T, (if P v then wt v else 0) ≤ Real.log (Ideal.absNorm I : ℝ) := by
  have h0 : ∀ {J : Ideal (𝓞 F)}, J ≠ ⊥ → Ideal.absNorm J ≠ 0 := fun aux_sym_5952 => mt Ideal.absNorm_eq_zero_iff.1 aux_sym_5952
  have h1 : ∏ v ∈ T.filter P, v.asIdeal ∣ I :=
    Finset.prod_dvd_of_coprime (fun v _ w _ ne => Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => ne (HeightOneSpectrum.ext e)))
      fun v aux_sym_6589 => Ideal.dvd_iff_le.2 (h v (Finset.mem_filter.1 aux_sym_6589).2)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 hI)) (map_dvd Ideal.absNorm h1)
  rw [map_prod] at h2
  have h3 : ∀ v ∈ T.filter P, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v _ =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h0 v.ne_bot))
  have h4 : ∑ v ∈ T.filter P, wt v = Real.log (∏ v ∈ T.filter P, (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [Real.log_prod]
    · rfl
    · exact fun v aux_sym_6589 => (h3 v aux_sym_6589).ne'
  rw [← Finset.sum_filter, h4]
  exact Real.log_le_log (Finset.prod_pos h3) (by exact_mod_cast h2)

open Classical in
theorem ideal_sum_le_of_finset_lem {y : 𝓞 F} {T : Finset (HeightOneSpectrum (𝓞 F))} (h : ∀ v, y ∈ v.asIdeal → v ∈ T) :
    numberFieldIdealLogDef_5 (Ideal.span {y}) ≤ ∑ v ∈ T, if y ∈ v.asIdeal then wt v else 0 := by
  have e : ∑ v ∈ T.filter (fun v => y ∈ v.asIdeal), wt v =
      ∑ P ∈ (T.filter fun v => y ∈ v.asIdeal).image (fun v => v.asIdeal), Real.log (Ideal.absNorm P : ℝ) := by
    rw [Finset.sum_image fun v _ w _ e => HeightOneSpectrum.ext e]
    rfl
  rw [← Finset.sum_filter, e, numberFieldIdealLogDef_5]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ => Real.log_natCast_nonneg _
  rw [Multiset.mem_toFinset] at hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hy : y ∈ P := Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact Finset.mem_image.2 ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩, Finset.mem_filter.2 ⟨h _ hy, hy⟩, rfl⟩

theorem aux_iff_lem_1014 (v : HeightOneSpectrum (𝓞 F)) {a c : 𝓞 F} (hc : c ≠ 0) :
    (v.valuation F ((a : F) / c) = 1 ↔ v.valuation F (a : F) = v.valuation F (c : F)) ∧
    (v.valuation F ((a : F) / c - 1) = 1 ↔ v.valuation F ((c - a : 𝓞 F) : F) = v.valuation F (c : F)) := by
  have hc' : (c : F) ≠ 0 := by exact_mod_cast hc
  have h0 : v.valuation F (c : F) ≠ 0 := (Valuation.ne_zero_iff _).2 hc'
  have e : (a : F) / c - 1 = -(((c - a : 𝓞 F) : F) / c) := by
    push_cast
    field_simp
    ring
  rw [e, Valuation.map_neg, map_div₀, map_div₀, div_eq_one_iff_eq h0, div_eq_one_iff_eq h0]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem aux_mem_lem_2035 {a c : 𝓞 F} (hc : c ≠ 0) {v : HeightOneSpectrum (𝓞 F)} (h : aux_sym_9380 ((a : F) / c) v) :
    a * (c - a) * c ∈ v.asIdeal := by
  by_contra hn
  have h1 := (aux_lem_611 v a).2 fun h => hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have h2 := (aux_lem_611 v (c - a)).2 fun h => hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have h3 := (aux_lem_611 v c).2 fun h => hn (v.asIdeal.mul_mem_left _ h)
  rcases h with h | h
  · exact h ((aux_iff_lem_1014 v hc).1.2 (h1.trans h3.symm))
  · exact h ((aux_iff_lem_1014 v hc).2.2 (h2.trans h3.symm))
end NumberFieldValuationNs8
open NumberFieldValuationNs8

theorem aux_lem_27714 : auxDef_917 := by
  classical
  intro F _ _ a c ha hc hb
  obtain ⟨T, hT⟩ := finset_mem_lem_5 (mul_ne_zero (mul_ne_zero ha hb) hc)
  have aux_sym_5952 : (Ideal.span {a, c} : Ideal (𝓞 F)) ≠ ⊥ := fun h => hc (Ideal.span_eq_bot.1 h c (by simp))
  have h1 := ideal_sum_le_of_finset_lem (y := a) fun v h => hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have h2 := ideal_sum_le_of_finset_lem (y := c - a) fun v h => hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have h3 := ideal_sum_le_of_finset_lem (y := c) fun v h => hT v (v.asIdeal.mul_mem_left _ h)
  have h4 := ideal_log_le_of_finset_lem_8 aux_sym_5952 T (P := fun v => Ideal.span {a, c} ≤ v.asIdeal) fun _ h => h
  rw [finrank_sum_eq_of_finset_lem_2 _ fun v h => hT v (aux_mem_lem_2035 hc h)]
  refine (add_le_add (add_le_add h1 h2) h3).trans
    (le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have w := aux_le_lem_7761 v
  by_cases hj : Ideal.span {a, c} ≤ v.asIdeal
  · rw [if_pos hj]
    split_ifs <;> linarith
  have hac : a ∈ v.asIdeal → c ∈ v.asIdeal → False := fun x y => hj (Ideal.span_le.2 (by
    rintro _ (rfl | rfl)
    exacts [x, y]))
  rw [if_neg hj]
  by_cases pa : a ∈ v.asIdeal
  · have pc : c ∉ v.asIdeal := hac pa
    have pb : c - a ∉ v.asIdeal := fun h => pc (by simpa using v.asIdeal.add_mem h pa)
    have aux_sym_8494 : aux_sym_9380 ((a : F) / c) v := .inl fun h =>
      (aux_lem_611 v a).1 (((aux_iff_lem_1014 v hc).1.1 h).trans ((aux_lem_611 v c).2 pc)) pa
    rw [if_pos pa, if_neg pb, if_neg pc, if_pos aux_sym_8494]
    linarith
  by_cases pc : c ∈ v.asIdeal
  · have pb : c - a ∉ v.asIdeal := fun h => pa (by simpa using v.asIdeal.sub_mem pc h)
    have aux_sym_8494 : aux_sym_9380 ((a : F) / c) v := .inl fun h =>
      (aux_lem_611 v c).1 (((aux_iff_lem_1014 v hc).1.1 h).symm.trans ((aux_lem_611 v a).2 pa)) pc
    rw [if_neg pa, if_neg pb, if_pos pc, if_pos aux_sym_8494]
    linarith
  by_cases pb : c - a ∈ v.asIdeal
  · have aux_sym_8494 : aux_sym_9380 ((a : F) / c) v := .inr fun h =>
      (aux_lem_611 v (c - a)).1 (((aux_iff_lem_1014 v hc).2.1 h).trans ((aux_lem_611 v c).2 pc)) pb
    rw [if_neg pa, if_pos pb, if_neg pc, if_pos aux_sym_8494]
    linarith
  · rw [if_neg pa, if_neg pb, if_neg pc]
    split_ifs <;> linarith

end aux_sym_5167.F
