import Proofs.MatrixLinear.MatrixLinearTaylorNs8TaylorWittSubspaceIffPart2
import Proofs.MatrixLinear.AllDegreesFormNormLe1156Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial MatrixLinearTaylorNs8

section Field
variable (F : Type) [Field F] [NumberField F]

private theorem discr_abs_le_lem_30 : 0 ≤ discrFinrankLogDef_4 F := by
  unfold discrFinrankLogDef_4
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)

private theorem finrank_le_lem_222 : 2 ≤ finrankExpDef_4 F := by
  unfold finrankExpDef_4
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp (discr_abs_le_lem_30 F)
  have has_deriv_eq_lem_62 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

private theorem witt_subspace_le_lem_160 : 1 ≤ logDef_62 F := by
  unfold logDef_62
  have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * finrankExpDef_4 F) :=
    Real.log_le_log (by norm_num) (by linarith [finrank_le_lem_222 F])
  linarith [discr_abs_le_lem_30 F]

private theorem finrank_le_lem_144 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankLogExpDef F := by
  unfold finrankLogExpDef
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have h_le_hyp_4022 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have h_dvd_hyp_98 : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right h_dvd_hyp_98 (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)

variable {F}

private theorem inf_place_le_lem_20 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem witt_subspace_le_of_inf_place_lem_20 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

variable (F)

private theorem ideal_exp_ne_zero_lem_2 : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (logDef_62 F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have coeff_ne_zero_of_val_lem : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :
          ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (discrFinrankLogDef_4 F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F),
        Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold discrFinrankLogDef_4
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, h_step_hyp_48842⟩ := core_arithmetic_eq_lem_23668 F _ (fun _ => Real.exp (discrFinrankLogDef_4 F)) coeff_ne_zero_of_val_lem
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := finrank_le_lem_222 F
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp (discr_abs_le_lem_30 F)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (h_step_hyp_48842 w).1
    have h2 : 1 ≤ finrankExpDef_4 F * Real.exp (discrFinrankLogDef_4 F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := polynomial_rings_le_of_mvpoly_poly_lem_152 (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine witt_subspace_le_of_inf_place_lem_20 fun w => (h_step_hyp_48842 w).2.trans (le_of_eq ?_)
    unfold logDef_62
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine witt_subspace_le_of_inf_place_lem_20 fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (polynomial_rings_le_of_mvpoly_poly_lem_152 w)

end Field

section CoreArithmeticNs3810

private theorem card_le_lem_110 (r a : ℕ) :
    ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card : ℝ) ≤ ((a : ℝ) + 1) ^ r := by
  classical
  have hle : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, ∀ i, μ i < a + 1 := by
    intro μ hμ i
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := Finset.single_le_sum (f := (μ : Fin r → ℕ)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hμ.1] at h
    omega
  have hcard : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card ≤ (a + 1) ^ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r → Fin (a + 1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun μ i => if h : μ i < a + 1 then (⟨μ i, h⟩ : Fin (a + 1)) else 0)
                (by intro _ _; simp) ?_
          intro μ hμ ν hν hμν
          ext i
          have h := congrFun hμν i
          simpa [hle μ hμ i, hle ν hν i] using h
      _ = (a + 1) ^ r := by simp
  exact_mod_cast hcard

private theorem exp_prop_lem_10 (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B)
    (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) :
    (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) +
      N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
            Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤
    Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have h_le_hyp_4022 : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have h_ne_zero_hyp_1294 : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have h_le_hyp_11482 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) h_le_hyp_11482 _
      _ = Real.exp (((r * a : ℕ) : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * a * Λ) := Real.exp_le_exp.2
          (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hN' : N ≤ Real.exp (a * Λ) := by
    calc N ≤ ((a : ℝ) + 1) ^ r := hN
      _ ≤ Real.exp a ^ r := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (a : ℝ)]) _
      _ = Real.exp (r * a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (a * Λ) := Real.exp_le_exp.2
          (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hr' : Real.exp r ≤ Real.exp Λ := Real.exp_le_exp.2 hr
  have h_dvd_hyp_98 : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have h_eq_hyp_5498 : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have h_exp_hyp_42 : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have h_exp_hyp_54 : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have h_exp_hyp_166 : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤
      B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1294 (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [h_dvd_hyp_98, h_eq_hyp_5498]
  have core_arithmetic_prop_lem_2620 : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha h_le_hyp_4022, mul_nonneg (sq_nonneg (a : ℝ)) h_le_hyp_4022, h_le_hyp_4022])
    have matrix_linear_eq_lem_9940 : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have matrix_linear_eq_lem_8308 := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1294 (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308]
  have val_fld_5822 : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
      (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr'
          (mul_le_mul core_arithmetic_prop_lem_2620 (mul_le_mul_of_nonneg_left h_exp_hyp_42 (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
              Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha h_le_hyp_4022, mul_nonneg (sq_nonneg (a : ℝ)) h_le_hyp_4022, h_le_hyp_4022]
  have h_mem_hyp_680 : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul h_exp_hyp_54
        (mul_le_mul_of_nonneg_left h_exp_hyp_42 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set MatrixLinearNs2122 := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp
          (2 * r * a ^ 2)))) with h_step_hyp_45602
  have h_le_hyp_4362 : 0 ≤ MatrixLinearNs2122 := by positivity
  have h_exp_hyp_36 : D * MatrixLinearNs2122 + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have val_fld_2138 : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) =
        Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha h_le_hyp_4022, mul_nonneg (sq_nonneg (a : ℝ)) h_le_hyp_4022, h_le_hyp_4022])))
    calc D * MatrixLinearNs2122 ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) :=
          mul_le_mul hD h_mem_hyp_680 h_le_hyp_4362 (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← val_fld_2138]; ring
  have val_fld_6406 : N * (Real.exp r * ((D * MatrixLinearNs2122 + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
          B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * MatrixLinearNs2122 + Real.exp (2 * Λ)) *
        (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr'
          (mul_le_mul h_exp_hyp_36 (mul_le_mul_of_nonneg_left h_exp_hyp_166 (Real.exp_pos _).le)
        (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) =
              B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
      have : Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) = Real.exp (a * Λ) * (Real.exp Λ *
          (Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) *
              (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    exact hle.trans heq.le
  have hsum := two _ _ _ val_fld_5822 val_fld_6406
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha h_le_hyp_4022, mul_nonneg (sq_nonneg (a : ℝ)) h_le_hyp_4022, h_le_hyp_4022]

end CoreArithmeticNs3810

theorem witt_subspace_eq_lem_530 : IsWittSubspaceEqPred1416 := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P h_eq_hyp_5496 hle
  classical
  obtain ⟨h_step_hyp_7750, h_step_hyp_19148, hΛ⟩ := hP.size
  have hs := hP.inf_place_exp_le_lem_6
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (finrankLogExpDef F) := by unfold finrankLogExpDef; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_hyp_7794 : logDef_62 F ≤ Λ := by linarith
  have h_le_hyp_7142 : 1 ≤ Λ := (witt_subspace_le_lem_160 F).trans h_le_hyp_7794
  have h_le_hyp_6166 : (r : ℝ) ≤ Λ := by linarith [witt_subspace_le_lem_160 F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (finrank_le_lem_144 F).trans ?_
    calc finrankLogExpDef F = Real.exp (Real.log (finrankLogExpDef F)) :=
          (Real.exp_log (by unfold finrankLogExpDef; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [witt_subspace_le_lem_160 F])
  obtain ⟨δ, h_mem_hyp_1576, h_ne_zero_hyp_358, h_le_hyp_12518, h_step_hyp_21936⟩ := ideal_exp_ne_zero_lem_2 F
  have h_step_hyp_21278 : house (δ : F) ≤ Real.exp Λ := h_le_hyp_12518.trans (Real.exp_le_exp.2 h_le_hyp_7794)
  choose MatrixLinearNs1610 h_step_hyp_39684 h_step_hyp_19874 using hD F r s ℓ Λ δ hP h_mem_hyp_1576 h_step_hyp_21278
  have hsurj : Function.Surjective (value_2 s) := fun x => (hP.mvpolyPolyDef_368.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ h_ne_zero_hyp_358 hsurj (fun i => ⟨MatrixLinearNs1610 i, h_step_hyp_39684 i⟩) P h_eq_hyp_5496
  obtain ⟨κ, h_step_hyp_24018, h_le_hyp_3310⟩ := hK F r s ℓ Λ hP
  have h_le_hyp_5262 : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ primePrimeDef s := h_step_hyp_24018 ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← h_step_hyp_24018] at hmem
  obtain ⟨q, hq⟩ := sum_prod_prop_of_mvpoly_poly_lem s κ h_le_hyp_5262 a P hmem
  have h_ne_zero_hyp_1834 : δ ^ a ≠ 0 := pow_ne_zero _ h_ne_zero_hyp_358
  choose c hc using fun f => witt_subspace_ne_zero_lem_8 F (q f) (δ ^ a) h_ne_zero_hyp_1834
  obtain ⟨matrixLinearDef_1328, hxr⟩ : ∃ matrixLinearDef_1328 : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, matrixLinearDef_1328 f = q f - c f * δ ^ a :=
      ⟨_, fun _ => rfl⟩
  have h_exp_le_hyp_86 : finrankExpDef_4 F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 h_le_hyp_7794)
    unfold logDef_62
    rw [Real.exp_add, Real.exp_log (by linarith [finrank_le_lem_222 F])]
    have := Real.one_le_exp (discr_abs_le_lem_30 F)
    nlinarith [finrank_le_lem_222 F]
  have h_step_hyp_57600 : ∀ f, house ((matrixLinearDef_1328 f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have h_step_hyp_45398 : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) h_step_hyp_21278 a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply witt_subspace_le_of_inf_place_lem_20
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ finrankExpDef_4 F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) :=
          mul_le_mul h_exp_le_hyp_86 ((inf_place_le_lem_20 w _).trans h_step_hyp_45398) (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have h_le_hyp_8556 : ∀ j, MatrixLinearTaylorNs6 1 (mvpolyPolyMvpolyDef_258 s (κ j)) 0 := fun j => by
    simpa [h_le_hyp_5262 j] using matrix_linear_prop_of_mvpoly_poly_lem_22 s (κ j)
  have h_abs_le_hyp_20 : ∀ f : Fin a → Fin (4 ^ r), MatrixLinearTaylorNs6 a (mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))) 0 := fun f => by
    have h := (MatrixLinearTaylorNs6.submodule_card_abs_ne_zero_lem Finset.univ (α := fun k => mvpolyPolyMvpolyDef_258 s (κ (f k)))
      (β := fun k => mvpolyPolyMvpolyDef_258 s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl)
          (fun k _ => h_le_hyp_8556 (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    rwa [prod_mem_of_mvpoly_poly_lem_34]
  obtain ⟨h_eq_hyp_66, val_fld_4128⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f,
      C (c f) * mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have h_lt_hyp_1032 : MatrixLinearTaylorNs6 a h_eq_hyp_66 0 := by
    have h := MatrixLinearTaylorNs6.core_arithmetic_prop_lem_8 Finset.univ (fun f _ => MatrixLinearTaylorNs6.nat_deg_eq_lem (c f) (h_abs_le_hyp_20 f))
    simpa [← val_fld_4128] using h
  have hsplit : (∑ f, C (q f) * mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))) =
      ∑ f, C (matrixLinearDef_1328 f) * mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k)) + C (δ ^ a) * h_eq_hyp_66 := by
    rw [val_fld_4128, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have h_eq_hyp_1326 : MatrixLinearTaylorNs6 (a + 1) (mvpolyPolyMvpolyDef_258 s P)
      (∑ f, C (matrixLinearDef_1328 f) * mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k)) + C (δ ^ a) * h_eq_hyp_66) :=
    hsplit ▸ hq
  have hhom := coeff_sum_mem_of_mvpoly_poly_lem_24 h_lt_hyp_1032
  have h_step_hyp_21226 : ∀ i, MatrixLinearTaylorNs6 1 (mvpolyPolyMvpolyDef_258 s (MatrixLinearNs1610 i)) 0 := fun i => by
    refine MatrixLinearTaylorNs6.trans' (MatrixLinearTaylorNs6.mono (h_step_hyp_39684 i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      MatrixLinearTaylorNs6 (a + 1) (mvpolyPolyMvpolyDef_258 s (∏ i, MatrixLinearNs1610 i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      MatrixLinearTaylorNs6 a (mvpolyPolyMvpolyDef_258 s (∏ i, MatrixLinearNs1610 i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := MatrixLinearTaylorNs6.submodule_card_abs_ne_zero_lem Finset.univ (α := fun i => mvpolyPolyMvpolyDef_258 s (MatrixLinearNs1610 i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => h_step_hyp_39684 i) (fun i _ => h_step_hyp_21226 i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [prod_mem_of_mvpoly_poly_lem_4, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      MatrixLinearTaylorNs2 ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
          aeval s Q = x := by
    intro x
    obtain ⟨artinGaloisDef_132, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 artinGaloisDef_132 hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose MatrixLinearNs618 h_le_hyp_5122 h_step_hyp_31428 using fun f => hlift (matrixLinearDef_1328 f)
  choose Le h_step_hyp_41426 h_step_hyp_44222 using fun μ : Fin r →₀ ℕ => hlift (h_eq_hyp_66.coeff μ)
  have h_step_hyp_60328 : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), MatrixLinearTaylorNs2 ℓ k P B →
      MatrixLinearTaylorNs2 ℓ k' P' B' →
      MatrixLinearTaylorNs2 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) :=
    fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have h_le_hyp_2772 : ∀ f : Fin a → Fin (4 ^ r), MatrixLinearTaylorNs2 ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := MatrixLinearTaylorNs2.submodule_card_abs_ne_zero_lem h_step_hyp_60328 Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => h_le_hyp_3310 (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    convert h using 2
  refine ⟨∑ f, MatrixLinearNs618 f * ∏ k, κ (f k) +
    ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, MatrixLinearNs1610 i ^ μ i, ?_, ?_⟩
  · have h1 : MatrixLinearTaylorNs6 (a + 1) (mvpolyPolyMvpolyDef_258 s (∑ f, MatrixLinearNs618 f * ∏ k, κ (f k)))
        (∑ f, C (matrixLinearDef_1328 f) * mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))) := by
      rw [sum_mem_of_mvpoly_poly_lem_72]
      refine MatrixLinearTaylorNs6.core_arithmetic_prop_lem_8 _ fun f _ => ?_
      rw [matrix_linear_eq_of_mvpoly_poly_lem_278]
      have h := MatrixLinearTaylorNs6.mul (m := 0) (k := a) (α := mvpolyPolyMvpolyDef_258 s (MatrixLinearNs618 f)) (β := C (matrixLinearDef_1328 f))
        (by simpa [h_step_hyp_31428 f] using matrix_linear_prop_of_mvpoly_poly_lem_22 s (MatrixLinearNs618 f))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (h_abs_le_hyp_20 f)
      rwa [zero_add] at h
    have h2 : MatrixLinearTaylorNs6 (a + 1) (mvpolyPolyMvpolyDef_258 s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i,
        MatrixLinearNs1610 i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (h_eq_hyp_66.coeff μ)) := by
      rw [sum_mem_of_mvpoly_poly_lem_72, Finset.mul_sum]
      refine MatrixLinearTaylorNs6.core_arithmetic_prop_lem_8 _ fun μ hμ => ?_
      rw [matrix_linear_eq_of_mvpoly_poly_lem_278]
      have h := MatrixLinearTaylorNs6.mul (m := 0) (k := a) (α := mvpolyPolyMvpolyDef_258 s (Le μ)) (β := C (h_eq_hyp_66.coeff μ))
        (by simpa [h_step_hyp_44222 μ] using matrix_linear_prop_of_mvpoly_poly_lem_22 s (Le μ))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := MatrixLinearTaylorNs6.nat_deg_eq_lem (δ ^ a) (MatrixLinearTaylorNs6.symm' hhom)
    have h4 := MatrixLinearTaylorNs6.add h1 (MatrixLinearTaylorNs6.trans' h2 h3)
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_140] at h4
    exact MatrixLinearTaylorNs6.trans' h4 (MatrixLinearTaylorNs6.symm' h_eq_hyp_1326)
  · have val_fld_5822 : ∀ f : Fin a → Fin (4 ^ r), MatrixLinearTaylorNs2 ℓ (4 * a + 1) (MatrixLinearNs618 f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := h_step_hyp_60328 1 (a * 2) _ _ _ _ (h_le_hyp_5122 f) (h_le_hyp_2772 f)
      refine MatrixLinearTaylorNs2.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact h_step_hyp_57600 f
    have hS1 := MatrixLinearTaylorNs2.core_arithmetic_prop_lem_8 Finset.univ (fun f _ => val_fld_5822 f)
    have h_step_hyp_40776 : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((h_eq_hyp_66.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have IsPolyCoeffNatDegLePred6 : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := h_eq_hyp_1326 μ (by omega)
      have hc' : (mvpolyPolyMvpolyDef_258 s P).coeff μ =
          ∑ f, matrixLinearDef_1328 f * (mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))).coeff μ + δ ^ a * h_eq_hyp_66.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ =
            p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have h_deriv_hyp_24 : (δ : F) ≠ 0 := by exact_mod_cast h_ne_zero_hyp_358
      have he : ((h_eq_hyp_66.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a *
          (((mvpolyPolyMvpolyDef_258 s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((matrixLinearDef_1328 f : 𝓞 F) : F) *
            (((mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ h_deriv_hyp_24, one_pow]
        rw [hc']; push_cast; linear_combination (-((h_eq_hyp_66.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((mvpolyPolyMvpolyDef_258 s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r),
          house ((((mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (h_le_hyp_2772 f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((matrixLinearDef_1328 f : 𝓞 F) : F) *
          (((mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤
          (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (h_step_hyp_57600 f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((mvpolyPolyMvpolyDef_258 s P).coeff μ : F) + (-1 : ℤ) * ∑ f,
            ((matrixLinearDef_1328 f : 𝓞 F) : F) *
            (((mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((mvpolyPolyMvpolyDef_258 s P).coeff μ : 𝓞 F) : F) + house
              (((-1 : ℤ) : F)) *
            house (∑ f, ((matrixLinearDef_1328 f : 𝓞 F) : F) *
                (((mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left
                ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) *
                (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) h_step_hyp_21936 a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have val_fld_6406 : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        MatrixLinearTaylorNs2 ℓ (4 * a + 1) (Le μ * ∏ i, MatrixLinearNs1610 i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 *
            (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have h_eq_hyp_1374 := MatrixLinearTaylorNs2.submodule_card_abs_ne_zero_lem h_step_hyp_60328 Finset.univ MatrixLinearNs1610 (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => h_step_hyp_19874 i)
      simp only [hsum, Nat.cast_ofNat] at h_eq_hyp_1374
      have h := h_step_hyp_60328 1 (a * 4) _ _ _ _ (h_step_hyp_41426 μ) h_eq_hyp_1374
      refine MatrixLinearTaylorNs2.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact h_step_hyp_40776 μ hμ
    have h_le_hyp_7034 := MatrixLinearTaylorNs2.add hS1 (MatrixLinearTaylorNs2.core_arithmetic_prop_lem_8 _ val_fld_6406)
    refine MatrixLinearTaylorNs2.mono h_le_hyp_7034 le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact exp_prop_lem_10 a r Λ B _ _ h_le_hyp_7142 h_le_hyp_6166 hB (by positivity) hbl (card_le_lem_110 r a)

end Arithmetic2.AllDegreesForm
