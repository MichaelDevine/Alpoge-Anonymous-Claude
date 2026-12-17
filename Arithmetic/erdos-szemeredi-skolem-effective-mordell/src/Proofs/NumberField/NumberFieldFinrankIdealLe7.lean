module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly55

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField IsDedekindDomain Module

variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_3025 {N : ℕ} (hN : 0 < N) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ l ∈ T, (N : 𝓞 F) ∈ l.asIdeal) :
    ∑ l ∈ T, Real.log (Ideal.absNorm l.asIdeal) ≤ finrank ℚ F * Real.log N := by
  have hdvd : (∏ l ∈ T, l.asIdeal) ∣ Ideal.span {(N : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun l _ m _ hlm => ?_) fun l hl => ?_
    · exact Ideal.isCoprime_of_isMaximal fun h => hlm (HeightOneSpectrum.ext h)
    · exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hT l hl))
  have hle : ∏ l ∈ T, Ideal.absNorm l.asIdeal ≤ N ^ finrank ℚ F := by
    rw [← map_prod, ← NumberField.RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Nat.le_of_dvd (by rw [Ideal.absNorm_span_natCast]; positivity) (map_dvd _ hdvd)
  have aux_sym_8036 : ∀ l ∈ T, (Ideal.absNorm l.asIdeal : ℝ) ≠ 0 := fun l _ => by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot)
  rw [← Real.log_prod aux_sym_8036, ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos fun l hl => lt_of_le_of_ne (by positivity) (aux_sym_8036 l hl).symm)
  exact_mod_cast hle

private lemma log_sum_le_lem_5 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 ≤ (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma log_le_lem_509 : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem le_of_finset_lem_147 (S : Finset (HeightOneSpectrum (𝓞 F))) : 1 ≤ conductorSize_2 F S := by
  have := log_sum_le_lem_5 S
  have := log_le_lem_509 (F := F)
  unfold conductorSize_2
  linarith

theorem log_le_of_finset_lem_5 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    1 + Real.log |(discr F : ℝ)| ≤ conductorSize_2 F S := by
  have := log_sum_le_lem_5 S
  unfold conductorSize_2
  linarith

theorem log_finset_le_lem_14 (c : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 F)), S ⊆ S' ∧
      (∀ l ∉ S', ∀ i : ℕ, 0 < i → i ≤ c → (i : 𝓞 F) ∉ l.asIdeal) ∧
      conductorSize_2 F S' ≤ (1 + Real.log c.factorial) * conductorSize_2 F S := by
  classical
  have aux_sym_8036 : Ideal.span {((c.factorial : ℕ) : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast c.factorial_ne_zero
  set T := (Ideal.finite_factors aux_sym_8036).toFinset
  have hT : ∀ l ∈ T, ((c.factorial : ℕ) : 𝓞 F) ∈ l.asIdeal := fun l hl => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem] at hl
    exact hl
  refine ⟨S ∪ T, Finset.subset_union_left, fun l hl i hi hic aux_sym_5033 => hl ?_, ?_⟩
  · refine Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ?_)
    rw [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hi hic
    rw [hk, Nat.cast_mul]
    exact l.asIdeal.mul_mem_right _ aux_sym_5033
  have hsum := aux_sym_3025 (F := F) c.factorial_pos T hT
  have h_step_51652 := Finset.sum_union_inter (s₁ := S) (s₂ := T)
    (f := fun l => Real.log (Ideal.absNorm l.asIdeal))
  have hint : 0 ≤ ∑ l ∈ S ∩ T, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hST : (∑ l ∈ S ∪ T, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F ≤
      (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log c.factorial := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  have h1 := le_of_finset_lem_147 S
  have hc : 0 ≤ Real.log c.factorial := Real.log_natCast_nonneg _
  unfold conductorSize_2 at h1 ⊢
  nlinarith

end aux_sym_5167.aux_sym_3096
