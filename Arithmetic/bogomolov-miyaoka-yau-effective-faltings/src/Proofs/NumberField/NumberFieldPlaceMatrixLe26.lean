import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq28
import Proofs.NumberField.NumberFieldPlaceMatrixLe22
import Proofs.NumberField.NumberFieldPlaceFinrankLe53

noncomputable section

namespace aux_sym_5167.AuxNs436

open aux_sym_4157 NumberField Height Module Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479.aux_sym_340
open Fintype (card)

namespace AuxNs213

theorem aux_sym_8006 {p : ℕ} [Fact p.Prime] {r : ℚ} (h : padicNorm p r ≤ p) :
    padicNorm p r ≤ 1 ∨ padicNorm p r = p := by
  by_cases hr : r = 0
  · left
    simp [hr]
  rw [padicNorm.eq_zpow_of_nonzero hr] at h ⊢
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases le_or_gt (-padicValRat p r) 0 with h0 | h0
  · left
    exact zpow_le_one_of_nonpos₀ hp.le h0
  · right
    have h1 : -padicValRat p r ≤ 1 := by
      by_contra hc
      push_neg at hc
      have := zpow_lt_zpow_right₀ hp hc
      rw [zpow_one] at this
      linarith
    rw [show -padicValRat p r = 1 by omega, zpow_one]

theorem exp_log_le_lem_29 {Λ : ℝ} (hΛ : 0 ≤ Λ) : Real.log (⌈Real.exp Λ⌉₊ : ℝ) ≤ Λ + 1 := by
  have h1 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hc : (⌈Real.exp Λ⌉₊ : ℝ) < Real.exp Λ + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hle : (⌈Real.exp Λ⌉₊ : ℝ) ≤ Real.exp (Λ + 1) := by
    rw [Real.exp_add]
    nlinarith [Real.exp_pos Λ]
  have hpos : (0 : ℝ) < ⌈Real.exp Λ⌉₊ := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  calc Real.log (⌈Real.exp Λ⌉₊ : ℝ) ≤ Real.log (Real.exp (Λ + 1)) := Real.log_le_log hpos hle
    _ = Λ + 1 := Real.log_exp _

end AuxNs213

open AuxNs213 in
theorem AuxNs1459 : auxDef_10995 := by
  intro hP hU G hD g σ ν _ _ _ _ ρ hcard hρ F _ _ aux_sym_8921 x v hT hx
  obtain ⟨s, -, u, hu, h_step_26873, -, h_step_41736⟩ := hD g (σ ⊕ ν) F x hcard aux_sym_8921 hx
  have h_step_12282 : ∀ a, (u a ∘ Sum.inl) ᵥ* Matrix.of v = u a := fun a =>
    matrix_eq_of_mvpoly_aeval_lem hT fun i => hu a (ρ i) (hρ i) (hT.1 i)
  have hσ : card σ ≤ g := le_trans (Nat.le_add_right (card σ) (card ν)) (by rw [← Fintype.card_sum]; exact hcard)
  rcases h_step_26873 (card σ) hσ (Sum.inl ∘ (Fintype.equivFin σ).symm) with hE | hli
  · left
    exact aux_lem_32342 (Fintype.equivFin σ).symm hE
  right
  intro N k Ψ A B hΨ hcap hB hA h_step_32377
  set e : Fin s → σ → F := fun a => u a ∘ Sum.inl with he
  have h_step_26579 : ∀ a, e a ᵥ* Matrix.of v = u a := fun a => h_step_12282 a
  have h_step_21558 : LinearIndependent F fun t : σ => fun a => e a t := by
    have := hli.comp (Fintype.equivFin σ) (Fintype.equivFin σ).injective
    simpa [Function.comp_def, he] using this
  obtain ⟨a, hβ⟩ := ne_zero_of_submodule_lem_5 Ψ hΨ (aux_eq_lem_81 h_step_21558)
  set β := Ψ fun i => e (a i) with h_step_28129
  set Λ : ℝ := (∑ l, ht (x l)) / (g + 1) with hΛ
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_24673 : 0 ≤ Λ := by
    refine div_nonneg (Finset.sum_nonneg fun l _ => ?_) (by positivity)
    unfold ht
    exact div_nonneg (Height.zero_le_logHeight₁ _) hd.le
  obtain ⟨q, n, hw, hsum⟩ := hP F
  set M : ℕ := ⌈Real.exp Λ⌉₊ with hM
  have hM1 : Real.exp Λ ≤ M := Nat.le_ceil _
  have h_step_52482 : (0 : ℝ) < M := lt_of_lt_of_le (Real.exp_pos _) hM1
  have h_step_4910 : ∀ w : InfinitePlace F, A w ≤ N * Real.log M - Real.log (w β) := by
    intro w
    have aux_sym_5417 : ∀ i, AuxNs4408 w.1 x (((M : F)⁻¹ • e (a i)) ᵥ* Matrix.of v) := by
      intro i l
      show w _ ≤ 1
      rw [Matrix.smul_vecMul, h_step_26579, Pi.smul_apply, smul_eq_mul, mul_div_assoc, map_mul, map_inv₀,
        w.map_natCast]
      rw [inv_mul_le_iff₀ h_step_52482, mul_one]
      exact (h_step_41736.1 w (a i) l).trans hM1
    have h := hA w _ aux_sym_5417
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      map_mul, map_pow, map_inv₀, w.map_natCast] at h
    have h_step_49006 : 0 < w β := w.pos_iff.2 hβ
    have h_step_27188 : (0 : ℝ) < ((M : ℝ)⁻¹) ^ N := pow_pos (inv_pos.2 h_step_52482) _
    have hl := (Real.log_le_iff_le_exp (mul_pos h_step_27188 h_step_49006)).2 h
    rw [Real.log_mul h_step_27188.ne' h_step_49006.ne', Real.log_pow, Real.log_inv] at hl
    linarith
  have h_step_25788 : ∀ w : FinitePlace F, B w ≤ -Real.log (w β) + k * (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    intro w
    haveI : Fact (q w : ℕ).Prime := ⟨(q w).2⟩
    obtain ⟨hn, aux_sym_1515, h_step_48168, hunit⟩ := hw w
    have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm (FinitePlace.maximalIdeal w)
      exact_mod_cast this
    have h_step_3798 : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((q w : ℕ) : ℝ) ^ n w := by exact_mod_cast h_step_48168
    have aux_sym_1386 : w (((q w : ℕ)) : F) < 1 := by
      have := aux_sym_1515 ((q w : ℕ) : ℚ)
      rw [Rat.cast_natCast] at this
      rw [this, padicNorm.padicNorm_p_of_prime]
      have hqr : (1 : ℝ) < (q w : ℕ) := by exact_mod_cast (q w).2.one_lt
      refine pow_lt_one₀ (by positivity) ?_ hn.ne'
      push_cast
      exact inv_lt_one_of_one_lt₀ hqr
    obtain ⟨ρ', h_step_10759, h_step_779⟩ := h_step_41736.2 (q w)
    obtain ⟨π, hπ⟩ := hU F w
    have hr : ∀ a', w ((ρ' a' : ℚ) : F) ≤ 1 ∨ w ((ρ' a' : ℚ) : F) = ((q w : ℕ) : ℝ) ^ n w := by
      intro a'
      rw [aux_sym_1515]
      rcases aux_sym_8006 (h_step_10759 a') with h1 | h1
      · left
        exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h1)
      · right
        rw [h1, Rat.cast_natCast]
    have hc : ∀ l, ∃ c : F, w c ≤ 1 ∧ (w (x l) = 1 → w c ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
        ∀ a', w ((e a' ᵥ* Matrix.of v) l / x l - c * ((ρ' a' : ℚ) : F)) ≤ 1 := by
      intro l
      obtain ⟨c, hc1, hcu, hca⟩ := h_step_779 w aux_sym_1386 l
      refine ⟨c, hc1, fun h => hunit c (hcu h), fun a' => ?_⟩
      rw [h_step_26579]
      exact hca a'
    have hloc := aux_le_lem_5090 w x (Matrix.of v) e (fun a' => ((ρ' a' : ℚ) : F)) _ π hN1 h_step_3798 hπ hr hc Ψ hcap
      (B w) (h_step_32377 w) a
    have h_step_49006 : 0 < w β := FinitePlace.pos_iff.2 hβ
    have hQp : (0 : ℝ) < ((q w : ℕ) : ℝ) ^ n w := pow_pos (by exact_mod_cast (q w).2.pos) _
    have hMp : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (by linarith)
    have hl := Real.log_le_log h_step_49006 hloc
    rw [Real.log_mul (pow_pos (mul_pos hQp hMp) _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
      Real.log_mul hQp.ne' hMp.ne', Real.log_inv, Real.log_pow] at hl
    linarith
  have h_step_25190 := aux_lem_504 _ _ hsum hβ k (N * Real.log M) A B hB h_step_4910 h_step_25788
  refine h_step_25190.trans ?_
  have h_step_27884 : (finrank ℚ F : ℝ) * Λ = (∑ l, logHeight₁ (x l)) / (g + 1) := by
    rw [hΛ, mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hd.ne']
  have h_step_14570 := exp_log_le_lem_29 h_step_24673
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have : (finrank ℚ F : ℝ) * (N * Real.log M) ≤ N * ((finrank ℚ F : ℝ) * Λ + finrank ℚ F) := by
    have := mul_le_mul_of_nonneg_left h_step_14570 (mul_nonneg hd.le hN)
    nlinarith
  rw [h_step_27884] at this
  linarith

end aux_sym_5167.AuxNs436
