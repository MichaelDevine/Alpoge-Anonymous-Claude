import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module

section ConvexMeasureNs2232
variable (F : Type) [Field F] [NumberField F]

private lemma discr_abs_le_lem_36 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma log_le_lem_1510 : 0 ≤ discrFinrankLogDef_4 F :=
  div_nonneg (Real.log_nonneg (discr_abs_le_lem_36 F)) (Nat.cast_nonneg _)

private lemma finrank_exp_eq_lem :
    Real.exp (logDef_62 F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * discrFinrankLogDef_4 F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold logDef_62 finrankExpDef_4
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * discrFinrankLogDef_4 F = discrFinrankLogDef_4 F + discrFinrankLogDef_4 F by ring, Real.exp_add]
  ring

private lemma witt_subspace_le_lem_160 : 1 ≤ logDef_62 F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * discrFinrankLogDef_4 F) :=
    Real.one_le_exp (by linarith [log_le_lem_1510 F])
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ Real.exp (logDef_62 F) := by
    rw [finrank_exp_eq_lem]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma finrank_exp_le_lem : 2 ≤ zmod_eq_of_measurable_lem F := by
  unfold zmod_eq_of_measurable_lem; omega

private lemma polynomial_rings_eq_zero_lem_410 : house ((0 : 𝓞 F) : F) = 0 := by
  simp [house]

end ConvexMeasureNs2232

section Bounds

private lemma polynomial_rings_le_lem_1346 {m n r g : ℕ} (hm : m + 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    30 * (m + 1) ^ 3 * (r + g) ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (m + 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm 3
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have hpos : 1 ≤ 100 * n * g := by nlinarith
  calc 30 * (m + 1) ^ 3 * (r + g) ≤ 30 * n ^ 3 * (10 * g) := by gcongr; omega
    _ = 300 * (n ^ 3 * g) := by ring
    _ ≤ 1000000 * (n ^ 3 * g ^ 3) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h5)
    _ = (100 * n * g) ^ 3 := by ring
    _ ≤ (100 * n * g) ^ (n + 3) := Nat.pow_le_pow_right hpos (by omega)

private lemma polynomial_rings_le_lem_1768 {m n : ℕ} {g X : ℝ} (hm : m + 1 ≤ n) (hX : 0 ≤ X) :
    200 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * 10 ^ 6 * g ^ 2 * X) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 3).trans
      (pow_le_pow_right₀ hn' (by norm_num))
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hY
  have h3 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

private lemma polynomial_rings_le_lem_1814 {ℓ r : ℝ} {n : ℕ} {g X : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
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

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_30 {r k k' : ℕ} {ℓ B B' : ℝ} {P : MvPolynomial (Fin r) ℤ} (hk : k ≤ k')
    (hB : B ≤ B') (h : MatrixLinearTaylorNs2 ℓ k P B) : MatrixLinearTaylorNs2 ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_308 {r m : ℕ} (ℓ : ℝ) (x : 𝓞 F) {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : MatrixLinearTaylorNs6 m η (MvPolynomial.C x)) : IsMvpolyPolyExpLePred6 ℓ m η (house (x : F)) := by
  intro μ hμ
  rw [h μ hμ, MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0
    simp
  · rw [polynomial_rings_eq_zero_lem_410, zero_mul]
    exact house_nonneg _

private lemma mvpoly_poly_surj_prop_lem (hN : ExpStruct24) {r : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ}
    (hP : IsPresentation s ℓ Λ) :
    Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => MvPolynomial.aeval s P) := by
  intro x
  obtain ⟨c, hc, -⟩ := hP.mvpolyPolyDef_368.lift x
  obtain ⟨P, -, hPc⟩ := (hN F r 0 0 0 s ℓ (∑ J, |(c J : ℝ)| * Real.exp (ℓ * J.card)) 0
    hP.inf_place_exp_le_lem_6).2.2 c fun J =>
      Finset.single_le_sum (f := fun J => |(c J : ℝ)| * Real.exp (ℓ * J.card))
        (fun J _ => by positivity) (Finset.mem_univ J)
  exact ⟨P, hPc.trans hc⟩

end Lifts

theorem witt_subspace_eq_lem_1320 : IsWittSubspaceEqPred842 := by
  unfold IsWittSubspaceEqPred842 CoreArithmeticStruct464
  intro h_step_hyp_55808 h_step_hyp_58122 h_step_hyp_36676 h_eq_hyp_9296 F _ _ n K hn
  have h0 : house (((0 : 𝓞 F) : 𝓞 F) : F) ≤ Real.exp (3 * logDef_62 F) := by
    rw [polynomial_rings_eq_zero_lem_410]
    exact (Real.exp_pos _).le
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, -, -, hoff, hP⟩ := h_step_hyp_55808 F K 0 h0
  have hg := finrank_exp_le_lem F
  have hX : 0 ≤ logDef_62 F + Real.log ((K : ℝ) + 1) := by
    have := witt_subspace_le_lem_160 F
    have : 0 ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    linarith
  have hsurj := mvpoly_poly_surj_prop_lem h_step_hyp_58122 hP
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.inf_place_exp_le_lem_6 _, ?_,
    fun j u hu => hoff _ u hu, fun m hm => Classical.choice ?_⟩⟩
  · calc r * (4 * n) ≤ 9 * zmod_eq_of_measurable_lem F * (4 * n) := Nat.mul_le_mul_right _ hr
      _ ≤ 40 * n * zmod_eq_of_measurable_lem F := by nlinarith
  · refine ⟨hP.size.1, ?_⟩
    unfold logDef_54
    push_cast
    exact polynomial_rings_le_lem_1814 hn hX hP.size.2.1
  · have hm' : m + 1 ≤ n := hm
    refine h_eq_hyp_9296 F r (m + 1) (4 * n) s ℓ _ _ (Nat.succ_pos m) (by omega) fun x hx => ?_
    obtain ⟨P, hPx⟩ := hx r s hsurj
    have matrix_eq_zero_lem_168 : MatrixLinearTaylorNs6 (m + 1) (mvpolyPolyMvpolyDef_258 s P) (MvPolynomial.C x) := hPx
    obtain ⟨P', h_step_hyp_62026, h_val_hyp_64⟩ :=
      h_step_hyp_36676 F r (m + 1) s ℓ _ (house (x : F)) hP (house_nonneg _) P (polynomial_rings_prop_of_mvpoly_poly_lem_308 ℓ x matrix_eq_zero_lem_168)
    refine ⟨P', fun μ hμ => (h_step_hyp_62026 μ hμ).trans (matrix_eq_zero_lem_168 μ hμ), polynomial_rings_prop_of_mvpoly_poly_lem_30 (by omega) ?_ h_val_hyp_64⟩
    have hT : 30 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((r : ℝ) + zmod_eq_of_measurable_lem F) ≤ coreArithmeticDef_722 F n := by
      unfold coreArithmeticDef_722
      exact_mod_cast polynomial_rings_le_lem_1346 hm' hr hg
    have hH : 200 * ((m + 1 : ℕ) : ℝ) ^ 3 *
        (2 * 10 ^ 6 * (zmod_eq_of_measurable_lem F : ℝ) ^ 2 * (logDef_62 F + Real.log ((K : ℝ) + 1))) ≤
          logDef_54 F n K := by
      unfold logDef_54
      exact polynomial_rings_le_lem_1768 hm' hX
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT) (house_nonneg _))
      (Real.exp_le_exp.mpr hH)

end Arithmetic2.AllDegreesForm
