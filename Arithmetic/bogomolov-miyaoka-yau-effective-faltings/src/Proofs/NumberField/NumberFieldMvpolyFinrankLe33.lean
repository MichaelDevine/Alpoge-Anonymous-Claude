import Proofs.NumberField.NumberFieldMvpolyFinrank77

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module

section AuxNs6858
variable (F : Type) [Field F] [NumberField F]

private lemma aux_le_lem_7352 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma aux_le_lem_9731 : 0 ≤ numberFieldFinrankLogDef_102 F :=
  div_nonneg (Real.log_nonneg (aux_le_lem_7352 F)) (Nat.cast_nonneg _)

private lemma finrank_exp_eq_lem_2 :
    Real.exp (logDef_110 F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * numberFieldFinrankLogDef_102 F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold logDef_110 finrankExpDef
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * numberFieldFinrankLogDef_102 F = numberFieldFinrankLogDef_102 F + numberFieldFinrankLogDef_102 F by ring, Real.exp_add]
  ring

private lemma aux_le_lem_1362 : 1 ≤ logDef_110 F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * numberFieldFinrankLogDef_102 F) :=
    Real.one_le_exp (by linarith [aux_le_lem_9731 F])
  have aux_sym_10106 : (6 : ℝ) ≤ Real.exp (logDef_110 F) := by
    rw [finrank_exp_eq_lem_2]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma aux_le_lem_1784 : 2 ≤ aux_decl_193 F := by
  unfold aux_decl_193; omega

private lemma aux_eq_zero_lem_1736 : house ((0 : 𝓞 F) : F) = 0 := by
  simp [house]

end AuxNs6858

section Bounds

private lemma aux_le_lem_7297 {m n r g : ℕ} (hm : m + 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    30 * (m + 1) ^ 3 * (r + g) ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (m + 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm 3
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have hpos : 1 ≤ 100 * n * g := by nlinarith
  calc 30 * (m + 1) ^ 3 * (r + g) ≤ 30 * n ^ 3 * (10 * g) := by gcongr; omega
    _ = 300 * (n ^ 3 * g) := by ring
    _ ≤ 1000000 * (n ^ 3 * g ^ 3) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h5)
    _ = (100 * n * g) ^ 3 := by ring
    _ ≤ (100 * n * g) ^ (n + 3) := Nat.pow_le_pow_right hpos (by omega)

private lemma aux_le_lem_9625 {m n : ℕ} {g X : ℝ} (hm : m + 1 ≤ n) (hX : 0 ≤ X) :
    200 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * 10 ^ 6 * g ^ 2 * X) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 3).trans
      (pow_le_pow_right₀ hn' (by norm_num))
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hY
  have h3 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

private lemma aux_le_lem_9906 {ℓ r : ℝ} {n : ℕ} {g X : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (h : ℓ * r ≤ 2 * 10 ^ 6 * g ^ 2 * X) :
    ℓ * (r * (4 * n)) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * n)
  have h3 := mul_le_mul_of_nonneg_right h1 hY
  have h4 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

end Bounds

section Lifts
variable {F : Type} [Field F] [NumberField F]

private lemma of_mvpoly_lem_10 {r k k' : ℕ} {ℓ B B' : ℝ} {P : MvPolynomial (Fin r) ℤ} (hk : k ≤ k')
    (hB : B ≤ B') (h : AuxNs3545 ℓ k P B) : AuxNs3545 ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

private lemma of_mvpoly_lem_110 {r m : ℕ} (ℓ : ℝ) (x : 𝓞 F) {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : AuxNs6423 m η (MvPolynomial.C x)) : mvpolyExpCoeffDef_3 ℓ m η (house (x : F)) := by
  intro μ hμ
  rw [h μ hμ, MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0
    simp
  · rw [aux_eq_zero_lem_1736, zero_mul]
    exact house_nonneg _

private lemma mvpoly_aeval_surjective_lem (hN : numberFieldExpAevalDef) {r : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ}
    (hP : aux_decl_163 s ℓ Λ) :
    Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => MvPolynomial.aeval s P) := by
  intro x
  obtain ⟨c, hc, -⟩ := hP.aux_sym_2690.lift x
  obtain ⟨P, -, hPc⟩ := (hN F r 0 0 0 s ℓ (∑ J, |(c J : ℝ)| * Real.exp (ℓ * J.card)) 0
    hP.aux_sym_7599).2.2 c fun J =>
      Finset.single_le_sum (f := fun J => |(c J : ℝ)| * Real.exp (ℓ * J.card))
        (fun J _ => by positivity) (Finset.mem_univ J)
  exact ⟨P, hPc.trans hc⟩

end Lifts

theorem aux_lem_12614 : auxDef_7347 := by
  unfold auxDef_7347 numberFieldDef_203
  intro h_step_49430 h_step_51424 h_step_32369 h_step_53205 F _ _ n K hn
  have h0 : house (((0 : 𝓞 F) : 𝓞 F) : F) ≤ Real.exp (3 * logDef_110 F) := by
    rw [aux_eq_zero_lem_1736]
    exact (Real.exp_pos _).le
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, -, -, hoff, hP⟩ := h_step_49430 F K 0 h0
  have hg := aux_le_lem_1784 F
  have hX : 0 ≤ logDef_110 F + Real.log ((K : ℝ) + 1) := by
    have := aux_le_lem_1362 F
    have : 0 ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    linarith
  have hsurj := mvpoly_aeval_surjective_lem h_step_51424 hP
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.aux_sym_7599 _, ?_,
    fun j u hu => hoff _ u hu, fun m hm => Classical.choice ?_⟩⟩
  · calc r * (4 * n) ≤ 9 * aux_decl_193 F * (4 * n) := Nat.mul_le_mul_right _ hr
      _ ≤ 40 * n * aux_decl_193 F := by nlinarith
  · refine ⟨hP.size.1, ?_⟩
    unfold numberFieldLogDef_23
    push_cast
    exact aux_le_lem_9906 hn hX hP.size.2.1
  · have hm' : m + 1 ≤ n := hm
    refine h_step_53205 F r (m + 1) (4 * n) s ℓ _ _ (Nat.succ_pos m) (by omega) fun x hx => ?_
    obtain ⟨P, hPx⟩ := hx r s hsurj
    have aux_sym_5952 : AuxNs6423 (m + 1) (aux_sym_6628 s P) (MvPolynomial.C x) := hPx
    obtain ⟨P', h_step_54909, h_step_12138⟩ :=
      h_step_32369 F r (m + 1) s ℓ _ (house (x : F)) hP (house_nonneg _) P (of_mvpoly_lem_110 ℓ x aux_sym_5952)
    refine ⟨P', fun μ hμ => (h_step_54909 μ hμ).trans (aux_sym_5952 μ hμ), of_mvpoly_lem_10 (by omega) ?_ h_step_12138⟩
    have hT : 30 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((r : ℝ) + aux_decl_193 F) ≤ numberFieldDef_55 F n := by
      unfold numberFieldDef_55
      exact_mod_cast aux_le_lem_7297 hm' hr hg
    have hH : 200 * ((m + 1 : ℕ) : ℝ) ^ 3 *
        (2 * 10 ^ 6 * (aux_decl_193 F : ℝ) ^ 2 * (logDef_110 F + Real.log ((K : ℝ) + 1))) ≤
          numberFieldLogDef_23 F n K := by
      unfold numberFieldLogDef_23
      exact aux_le_lem_9625 hm' hX
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT) (house_nonneg _))
      (Real.exp_le_exp.mpr hH)

end aux_sym_5167.aux_sym_10058
