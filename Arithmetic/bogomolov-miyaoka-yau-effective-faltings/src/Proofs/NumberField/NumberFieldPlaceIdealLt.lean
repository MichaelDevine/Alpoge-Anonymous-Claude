import Proofs.NumberField.NumberFieldPlaceFinrank28

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946
open scoped Classical

namespace AuxNs1652

open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

def ex (P : AuxNs72 F) (l : FinitePlace F) : ℕ :=
  multiplicity l.maximalIdeal.asIdeal (Ideal.span {((P.p l : ℕ) : 𝓞 F)})

lemma ideal_lt_of_place_lem (l : FinitePlace F) : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal

lemma ideal_eq_of_place_lem_5 (P : AuxNs72 F) (l : FinitePlace F) :
    l (P.p l : F) * (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l = 1 := by
  have hx : ((P.p l : ℕ) : 𝓞 F) ≠ 0 := by exact_mod_cast (P.prime l).ne_zero
  have := FinitePlace.apply_mul_absNorm_pow_eq_one l hx
  simpa [ex] using this

lemma aux_lem_17856 (P : AuxNs72 F) (l : FinitePlace F) : 1 ≤ ex P l := by
  by_contra h
  have h0 : ex P l = 0 := by omega
  have := ideal_eq_of_place_lem_5 P l
  rw [h0, pow_zero, mul_one] at this
  have := P.lt l
  linarith

lemma aux_eq_lem_11458 (P : AuxNs72 F) (l : FinitePlace F) :
    P.aux_sym_5212 l = ((ex P l - 1 : ℕ) : ℝ) * aux_sym_225 l := by
  have hN : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := ideal_lt_of_place_lem l
  have aux_sym_6804 : (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by linarith
  have hp := ideal_eq_of_place_lem_5 P l
  have hm := aux_lem_17856 P l
  have h_step_40064 : l (P.p l : F) = ((Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l)⁻¹ :=
    eq_inv_of_mul_eq_one_left hp
  have aux_sym_4200 : Real.exp (-aux_sym_225 l) = (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ)⁻¹ := by
    rw [aux_sym_225, Real.exp_neg, Real.exp_log aux_sym_6804]
  obtain ⟨k, hk⟩ : ∃ k, ex P l = k + 1 := ⟨ex P l - 1, by omega⟩
  unfold AuxNs72.aux_sym_5212
  rw [map_div₀, P.size l, aux_sym_4200, h_step_40064, hk, Nat.add_sub_cancel, aux_sym_225, ← Real.log_pow]
  congr 1
  rw [pow_succ]
  field_simp

lemma of_place_lem_4 (P : AuxNs72 F) (l : FinitePlace F) :
    l.maximalIdeal.asIdeal ^ (ex P l - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  have : Fact (P.p l).Prime := ⟨P.prime l⟩
  refine pow_sub_one_dvd_differentIdeal (A := ℤ) (p := Ideal.span {((P.p l : ℕ) : ℤ)})
    _ _ ?_ ?_
  · simp [(P.prime l).ne_zero]
  · rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact pow_multiplicity_dvd _ _

end AuxNs1652

theorem AuxNs1652 : auxDef_14169 := by
  intro F _ _ P
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hS : (Function.support P.aux_sym_5212).Finite := by
    have hfin := Ideal.finite_factors (R := 𝓞 F) (I := differentIdeal ℤ (𝓞 F)) hD
    refine (hfin.preimage FinitePlace.maximalIdeal_injective.injOn).subset ?_
    intro l hl
    simp only [Function.mem_support, Set.mem_preimage, Set.mem_ofPred_eq] at hl ⊢
    rw [AuxNs1652.aux_eq_lem_11458] at hl
    have h1 : AuxNs1652.ex P l - 1 ≠ 0 := by
      intro h; apply hl; simp [h]
    exact (dvd_pow_self _ h1).trans (AuxNs1652.of_place_lem_4 P l)
  refine ⟨hS, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hS.coe_toFinset.symm.subset]
  set s := hS.toFinset
  have aux_sym_8200 : (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (AuxNs1652.ex P l - 1)) ∣
      differentIdeal ℤ (𝓞 F) := by
    refine Finset.prod_dvd_of_coprime ?_ (fun l _ => AuxNs1652.of_place_lem_4 P l)
    intro a _ b _ hab
    refine IsCoprime.pow ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne a.maximalIdeal.isMaximal b.maximalIdeal.isMaximal
      (fun h => hab (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)))
  have hn : Ideal.absNorm (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (AuxNs1652.ex P l - 1)) ∣
      (discr F).natAbs := by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd aux_sym_8200)
  rw [map_prod] at hn
  simp only [map_pow] at hn
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) hn
  have hpos : ∀ l : FinitePlace F, (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal :=
    fun l => by linarith [AuxNs1652.ideal_lt_of_place_lem l]
  have hsum : ∑ l ∈ s, P.aux_sym_5212 l = Real.log (((∏ l ∈ s,
      Ideal.absNorm l.maximalIdeal.asIdeal ^ (AuxNs1652.ex P l - 1) : ℕ) : ℝ)) := by
    push_cast
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [AuxNs1652.aux_eq_lem_11458, Real.log_pow, aux_sym_225]
    · intro l _
      exact pow_ne_zero _ (hpos l).ne'
  rw [hsum, aux_decl_142]
  have hd : (((discr F).natAbs : ℕ) : ℝ) = |(discr F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hd]
  apply Real.log_le_log
  · push_cast
    exact Finset.prod_pos fun l _ => pow_pos (hpos l) _
  · exact_mod_cast hle

end aux_sym_5167.AuxNs6225.AuxNs9
