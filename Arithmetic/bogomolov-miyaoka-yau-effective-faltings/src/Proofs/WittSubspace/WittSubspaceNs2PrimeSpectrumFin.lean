import Proofs.WittSubspace.WittSubspaceNs2FinPlaceStruct2

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting
open scoped Classical

namespace WittSubspaceNs256

open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

def ex (P : WittSubspaceNs14 F) (l : FinitePlace F) : ℕ :=
  multiplicity l.maximalIdeal.asIdeal (Ideal.span {((P.p l : ℕ) : 𝓞 F)})

lemma prime_spectrum_fin_place_ideal_norm_lt_lem (l : FinitePlace F) : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal

lemma ideal_norm_ideal_eq_of_fin_place_lem_20 (P : WittSubspaceNs14 F) (l : FinitePlace F) :
    l (P.p l : F) * (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l = 1 := by
  have hx : ((P.p l : ℕ) : 𝓞 F) ≠ 0 := by exact_mod_cast (P.prime l).ne_zero
  have := FinitePlace.apply_mul_absNorm_pow_eq_one l hx
  simpa [ex] using this

lemma exp_lt_lem_30 (P : WittSubspaceNs14 F) (l : FinitePlace F) : 1 ≤ ex P l := by
  by_contra h
  have h0 : ex P l = 0 := by omega
  have := ideal_norm_ideal_eq_of_fin_place_lem_20 P l
  rw [h0, pow_zero, mul_one] at this
  have := P.lt l
  linarith

lemma fin_place_log_le_lem_2 (P : WittSubspaceNs14 F) (l : FinitePlace F) :
    P.matrix_linear_ne_zero_lem_412 l = ((ex P l - 1 : ℕ) : ℝ) * val_iff_lem_8 l := by
  have hN : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := prime_spectrum_fin_place_ideal_norm_lt_lem l
  have val_fld_4070 : (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by linarith
  have hp := ideal_norm_ideal_eq_of_fin_place_lem_20 P l
  have hm := exp_lt_lem_30 P l
  have h_step_hyp_45388 : l (P.p l : F) = ((Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l)⁻¹ :=
    eq_inv_of_mul_eq_one_left hp
  have matrix_linear_eq_lem_5150 : Real.exp (-val_iff_lem_8 l) = (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ)⁻¹ := by
    rw [val_iff_lem_8, Real.exp_neg, Real.exp_log val_fld_4070]
  obtain ⟨k, hk⟩ : ∃ k, ex P l = k + 1 := ⟨ex P l - 1, by omega⟩
  unfold WittSubspaceNs14.matrix_linear_ne_zero_lem_412
  rw [map_div₀, P.size l, matrix_linear_eq_lem_5150, h_step_hyp_45388, hk, Nat.add_sub_cancel, val_iff_lem_8, ← Real.log_pow]
  congr 1
  rw [pow_succ]
  field_simp

lemma ideal_dvd_of_fin_place_lem (P : WittSubspaceNs14 F) (l : FinitePlace F) :
    l.maximalIdeal.asIdeal ^ (ex P l - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  have : Fact (P.p l).Prime := ⟨P.prime l⟩
  refine pow_sub_one_dvd_differentIdeal (A := ℤ) (p := Ideal.span {((P.p l : ℕ) : ℤ)})
    _ _ ?_ ?_
  · simp [(P.prime l).ne_zero]
  · rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact pow_multiplicity_dvd _ _

end WittSubspaceNs256

theorem WittSubspaceNs256 : IsWittSubspaceEqPred1588 := by
  intro F _ _ P
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hS : (Function.support P.matrix_linear_ne_zero_lem_412).Finite := by
    have hfin := Ideal.finite_factors (R := 𝓞 F) (I := differentIdeal ℤ (𝓞 F)) hD
    refine (hfin.preimage FinitePlace.maximalIdeal_injective.injOn).subset ?_
    intro l hl
    simp only [Function.mem_support, Set.mem_preimage, Set.mem_ofPred_eq] at hl ⊢
    rw [WittSubspaceNs256.fin_place_log_le_lem_2] at hl
    have h1 : WittSubspaceNs256.ex P l - 1 ≠ 0 := by
      intro h; apply hl; simp [h]
    exact (dvd_pow_self _ h1).trans (WittSubspaceNs256.ideal_dvd_of_fin_place_lem P l)
  refine ⟨hS, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hS.coe_toFinset.symm.subset]
  set s := hS.toFinset
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (WittSubspaceNs256.ex P l - 1)) ∣
      differentIdeal ℤ (𝓞 F) := by
    refine Finset.prod_dvd_of_coprime ?_ (fun l _ => WittSubspaceNs256.ideal_dvd_of_fin_place_lem P l)
    intro a _ b _ hab
    refine IsCoprime.pow ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne a.maximalIdeal.isMaximal b.maximalIdeal.isMaximal
      (fun h => hab (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)))
  have hn : Ideal.absNorm (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (WittSubspaceNs256.ex P l - 1)) ∣
      (discr F).natAbs := by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd mvpoly_poly_tot_deg_le_lem_206)
  rw [map_prod] at hn
  simp only [map_pow] at hn
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) hn
  have hpos : ∀ l : FinitePlace F, (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal :=
    fun l => by linarith [WittSubspaceNs256.prime_spectrum_fin_place_ideal_norm_lt_lem l]
  have hsum : ∑ l ∈ s, P.matrix_linear_ne_zero_lem_412 l = Real.log (((∏ l ∈ s,
      Ideal.absNorm l.maximalIdeal.asIdeal ^ (WittSubspaceNs256.ex P l - 1) : ℕ) : ℝ)) := by
    push_cast
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [WittSubspaceNs256.fin_place_log_le_lem_2, Real.log_pow, val_iff_lem_8]
    · intro l _
      exact pow_ne_zero _ (hpos l).ne'
  rw [hsum, IsSumLtPred]
  have hd : (((discr F).natAbs : ℕ) : ℝ) = |(discr F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hd]
  apply Real.log_le_log
  · push_cast
    exact Finset.prod_pos fun l _ => pow_pos (hpos l) _
  · exact_mod_cast hle

end Arithmetic2.Parshin.WittSubspaceNs2
