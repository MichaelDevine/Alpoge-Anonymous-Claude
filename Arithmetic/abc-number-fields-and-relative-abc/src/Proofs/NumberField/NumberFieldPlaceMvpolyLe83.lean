import Proofs.NumberField.NumberFieldMvpolySubmoduleIff2
import Proofs.NumberField.NumberFieldPlaceFinrankLe91

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial AuxNs6559

section Field
variable (F : Type) [Field F] [NumberField F]

private theorem aux_le_lem_6673 : 0 ≤ numberFieldFinrankLogDef_102 F := by
  unfold numberFieldFinrankLogDef_102
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)

private theorem aux_le_lem_6995 : 2 ≤ finrankExpDef F := by
  unfold finrankExpDef
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp (aux_le_lem_6673 F)
  have aux_sym_5488 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

private theorem aux_le_lem_1362 : 1 ≤ logDef_110 F := by
  unfold logDef_110
  have aux_sym_10106 : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * finrankExpDef F) :=
    Real.log_le_log (by norm_num) (by linarith [aux_le_lem_6995 F])
  linarith [aux_le_lem_6673 F]

private theorem finrank_le_lem_42 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExpLogDef F := by
  unfold finrankExpLogDef
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have h_step_14704 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have h_step_21241 : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right h_step_21241 (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)

variable {F}

private theorem le_of_place_lem_96 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem aux_le_lem_3085 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

variable (F)

private theorem exp_ne_zero_lem_4 : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (logDef_110 F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have aux_sym_8036 : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :
          ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (numberFieldFinrankLogDef_102 F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F),
        Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold numberFieldFinrankLogDef_102
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, h_step_43223⟩ := aux_lem_30585 F _ (fun _ => Real.exp (numberFieldFinrankLogDef_102 F)) aux_sym_8036
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := aux_le_lem_6995 F
  have he : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp (aux_le_lem_6673 F)
  have aux_sym_8976 : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (h_step_43223 w).1
    have h2 : 1 ≤ finrankExpDef F * Real.exp (numberFieldFinrankLogDef_102 F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := aux_sym_8976 (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine aux_le_lem_3085 fun w => (h_step_43223 w).2.trans (le_of_eq ?_)
    unfold logDef_110
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine aux_le_lem_3085 fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (aux_sym_8976 w)

end Field

section MatrixPrimeNs

private theorem finset_card_le_lem_12 (r a : ℕ) :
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

private theorem exp_le_lem_151 (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B)
    (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) :
    (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) +
      N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
            Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤
    Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have h_step_14704 : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have h_step_36067 : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have h_step_41235 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) h_step_41235 _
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
  have h_step_21241 : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have h_step_31637 : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have h_step_13448 : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have h_step_16870 : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have h_step_48747 : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤
      B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right h_step_36067 (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [h_step_21241, h_step_31637]
  have aux_sym_7472 : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha h_step_14704, mul_nonneg (sq_nonneg (a : ℝ)) h_step_14704, h_step_14704])
    have aux_sym_7858 : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have aux_sym_755 := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have aux_sym_6595 := mul_le_mul_of_nonneg_right h_step_36067 (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595]
  have aux_sym_9572 : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
      (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr'
          (mul_le_mul aux_sym_7472 (mul_le_mul_of_nonneg_left h_step_13448 (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
              Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha h_step_14704, mul_nonneg (sq_nonneg (a : ℝ)) h_step_14704, h_step_14704]
  have h_step_8288 : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul h_step_16870
        (mul_le_mul_of_nonneg_left h_step_13448 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set aux_sym_8165 := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp
          (2 * r * a ^ 2)))) with h_step_40256
  have h_step_15973 : 0 ≤ aux_sym_8165 := by positivity
  have h_step_11017 : D * aux_sym_8165 + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have aux_sym_3652 : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) =
        Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha h_step_14704, mul_nonneg (sq_nonneg (a : ℝ)) h_step_14704, h_step_14704])))
    calc D * aux_sym_8165 ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) :=
          mul_le_mul hD h_step_8288 h_step_15973 (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← aux_sym_3652]; ring
  have aux_sym_10464 : N * (Real.exp r * ((D * aux_sym_8165 + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
          B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * aux_sym_8165 + Real.exp (2 * Λ)) *
        (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr'
          (mul_le_mul h_step_11017 (mul_le_mul_of_nonneg_left h_step_48747 (Real.exp_pos _).le)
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
  have hsum := two _ _ _ aux_sym_9572 aux_sym_10464
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha h_step_14704, mul_nonneg (sq_nonneg (a : ℝ)) h_step_14704, h_step_14704]

end MatrixPrimeNs

theorem aux_lem_5211 : auxDef_12745 := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P h_step_31635 hle
  classical
  obtain ⟨h_step_6812, h_step_16932, hΛ⟩ := hP.size
  have hs := hP.aux_sym_7599
  have aux_sym_5417 : 0 ≤ Real.log (finrankExpLogDef F) := by unfold finrankExpLogDef; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_27884 : logDef_110 F ≤ Λ := by linarith
  have h_step_25591 : 1 ≤ Λ := (aux_le_lem_1362 F).trans h_step_27884
  have h_step_22153 : (r : ℝ) ≤ Λ := by linarith [aux_le_lem_1362 F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (finrank_le_lem_42 F).trans ?_
    calc finrankExpLogDef F = Real.exp (Real.log (finrankExpLogDef F)) :=
          (Real.exp_log (by unfold finrankExpLogDef; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [aux_le_lem_1362 F])
  obtain ⟨δ, h_step_19618, h_step_10667, h_step_44936, h_step_19398⟩ := exp_ne_zero_lem_4 F
  have h_step_18811 : house (δ : F) ≤ Real.exp Λ := h_step_44936.trans (Real.exp_le_exp.2 h_step_27884)
  choose aux_sym_6279 h_step_35035 h_step_17583 using hD F r s ℓ Λ δ hP h_step_19618 h_step_18811
  have hsurj : Function.Surjective (aux_sym_42 s) := fun x => (hP.aux_sym_2690.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ h_step_10667 hsurj (fun i => ⟨aux_sym_6279 i, h_step_35035 i⟩) P h_step_31635
  obtain ⟨κ, h_step_21285, h_step_12081⟩ := hK F r s ℓ Λ hP
  have h_step_18868 : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ aux_decl_31 s := h_step_21285 ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← h_step_21285] at hmem
  obtain ⟨q, hq⟩ := sum_prod_exists_of_mvpoly_lem s κ h_step_18868 a P hmem
  have h_step_48822 : δ ^ a ≠ 0 := pow_ne_zero _ h_step_10667
  choose c hc using fun f => aux_lem_1296 F (q f) (δ ^ a) h_step_48822
  obtain ⟨aux_sym_9032, hxr⟩ : ∃ aux_sym_9032 : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, aux_sym_9032 f = q f - c f * δ ^ a :=
      ⟨_, fun _ => rfl⟩
  have h_step_35986 : finrankExpDef F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 h_step_27884)
    unfold logDef_110
    rw [Real.exp_add, Real.exp_log (by linarith [aux_le_lem_6995 F])]
    have := Real.one_le_exp (aux_le_lem_6673 F)
    nlinarith [aux_le_lem_6995 F]
  have h_step_50971 : ∀ f, house ((aux_sym_9032 f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have h_step_40071 : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) h_step_18811 a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply aux_le_lem_3085
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ finrankExpDef F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) :=
          mul_le_mul h_step_35986 ((le_of_place_lem_96 w _).trans h_step_40071) (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have h_step_30688 : ∀ j, AuxNs6423 1 (aux_sym_6628 s (κ j)) 0 := fun j => by
    simpa [h_step_18868 j] using aeval_of_mvpoly_lem_3 s (κ j)
  have h_step_2236 : ∀ f : Fin a → Fin (4 ^ r), AuxNs6423 a (aux_sym_6628 s (∏ k, κ (f k))) 0 := fun f => by
    have h := (AuxNs6423.prod_mem_of_finset_lem Finset.univ (α := fun k => aux_sym_6628 s (κ (f k)))
      (β := fun k => aux_sym_6628 s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl)
          (fun k _ => h_step_30688 (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    rwa [prod_eq_of_mvpoly_finset_lem_3]
  obtain ⟨h_step_565, aux_sym_6897⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f,
      C (c f) * aux_sym_6628 s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have h_step_25833 : AuxNs6423 a h_step_565 0 := by
    have h := AuxNs6423.aux_sym_39 Finset.univ (fun f _ => AuxNs6423.aux_lem_207 (c f) (h_step_2236 f))
    simpa [← aux_sym_6897] using h
  have hsplit : (∑ f, C (q f) * aux_sym_6628 s (∏ k, κ (f k))) =
      ∑ f, C (aux_sym_9032 f) * aux_sym_6628 s (∏ k, κ (f k)) + C (δ ^ a) * h_step_565 := by
    rw [aux_sym_6897, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have h_step_7688 : AuxNs6423 (a + 1) (aux_sym_6628 s P)
      (∑ f, C (aux_sym_9032 f) * aux_sym_6628 s (∏ k, κ (f k)) + C (δ ^ a) * h_step_565) :=
    hsplit ▸ hq
  have hhom := finset_coeff_mem_of_mvpoly_lem_2 h_step_25833
  have h_step_18770 : ∀ i, AuxNs6423 1 (aux_sym_6628 s (aux_sym_6279 i)) 0 := fun i => by
    refine AuxNs6423.trans' (AuxNs6423.mono (h_step_35035 i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      AuxNs6423 (a + 1) (aux_sym_6628 s (∏ i, aux_sym_6279 i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      AuxNs6423 a (aux_sym_6628 s (∏ i, aux_sym_6279 i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := AuxNs6423.prod_mem_of_finset_lem Finset.univ (α := fun i => aux_sym_6628 s (aux_sym_6279 i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => h_step_35035 i) (fun i _ => h_step_18770 i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [prod_eq_of_mvpoly_finset_lem, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      AuxNs3545 ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
          aeval s Q = x := by
    intro x
    obtain ⟨aux_sym_822, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 aux_sym_822 hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose aux_sym_2152 h_step_18414 h_step_27718 using fun f => hlift (aux_sym_9032 f)
  choose Le h_step_36575 h_step_39064 using fun μ : Fin r →₀ ℕ => hlift (h_step_565.coeff μ)
  have h_step_53388 : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), AuxNs3545 ℓ k P B →
      AuxNs3545 ℓ k' P' B' →
      AuxNs3545 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) :=
    fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have h_step_10229 : ∀ f : Fin a → Fin (4 ^ r), AuxNs3545 ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := AuxNs3545.prod_mem_of_finset_lem h_step_53388 Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => h_step_12081 (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    convert h using 2
  refine ⟨∑ f, aux_sym_2152 f * ∏ k, κ (f k) +
    ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, aux_sym_6279 i ^ μ i, ?_, ?_⟩
  · have h1 : AuxNs6423 (a + 1) (aux_sym_6628 s (∑ f, aux_sym_2152 f * ∏ k, κ (f k)))
        (∑ f, C (aux_sym_9032 f) * aux_sym_6628 s (∏ k, κ (f k))) := by
      rw [sum_eq_of_mvpoly_finset_lem_8]
      refine AuxNs6423.aux_sym_39 _ fun f _ => ?_
      rw [of_mvpoly_lem_197]
      have h := AuxNs6423.mul (m := 0) (k := a) (α := aux_sym_6628 s (aux_sym_2152 f)) (β := C (aux_sym_9032 f))
        (by simpa [h_step_27718 f] using aeval_of_mvpoly_lem_3 s (aux_sym_2152 f))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (h_step_2236 f)
      rwa [zero_add] at h
    have h2 : AuxNs6423 (a + 1) (aux_sym_6628 s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i,
        aux_sym_6279 i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (h_step_565.coeff μ)) := by
      rw [sum_eq_of_mvpoly_finset_lem_8, Finset.mul_sum]
      refine AuxNs6423.aux_sym_39 _ fun μ hμ => ?_
      rw [of_mvpoly_lem_197]
      have h := AuxNs6423.mul (m := 0) (k := a) (α := aux_sym_6628 s (Le μ)) (β := C (h_step_565.coeff μ))
        (by simpa [h_step_39064 μ] using aeval_of_mvpoly_lem_3 s (Le μ))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := AuxNs6423.aux_lem_207 (δ ^ a) (AuxNs6423.symm' hhom)
    have h4 := AuxNs6423.add h1 (AuxNs6423.trans' h2 h3)
    rw [← eq_of_mvpoly_lem_80] at h4
    exact AuxNs6423.trans' h4 (AuxNs6423.symm' h_step_7688)
  · have aux_sym_9572 : ∀ f : Fin a → Fin (4 ^ r), AuxNs3545 ℓ (4 * a + 1) (aux_sym_2152 f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := h_step_53388 1 (a * 2) _ _ _ _ (h_step_18414 f) (h_step_10229 f)
      refine AuxNs3545.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact h_step_50971 f
    have hS1 := AuxNs3545.aux_sym_39 Finset.univ (fun f _ => aux_sym_9572 f)
    have h_step_36023 : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((h_step_565.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have aux_sym_8921 : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := h_step_7688 μ (by omega)
      have hc' : (aux_sym_6628 s P).coeff μ =
          ∑ f, aux_sym_9032 f * (aux_sym_6628 s (∏ k, κ (f k))).coeff μ + δ ^ a * h_step_565.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ =
            p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have h_step_44505 : (δ : F) ≠ 0 := by exact_mod_cast h_step_10667
      have he : ((h_step_565.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a *
          (((aux_sym_6628 s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((aux_sym_9032 f : 𝓞 F) : F) *
            (((aux_sym_6628 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ h_step_44505, one_pow]
        rw [hc']; push_cast; linear_combination (-((h_step_565.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((aux_sym_6628 s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r),
          house ((((aux_sym_6628 s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (h_step_10229 f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((aux_sym_9032 f : 𝓞 F) : F) *
          (((aux_sym_6628 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤
          (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (h_step_50971 f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((aux_sym_6628 s P).coeff μ : F) + (-1 : ℤ) * ∑ f,
            ((aux_sym_9032 f : 𝓞 F) : F) *
            (((aux_sym_6628 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((aux_sym_6628 s P).coeff μ : 𝓞 F) : F) + house
              (((-1 : ℤ) : F)) *
            house (∑ f, ((aux_sym_9032 f : 𝓞 F) : F) *
                (((aux_sym_6628 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left
                ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) *
                (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) h_step_19398 a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have aux_sym_10464 : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        AuxNs3545 ℓ (4 * a + 1) (Le μ * ∏ i, aux_sym_6279 i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 *
            (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have h_step_7961 := AuxNs3545.prod_mem_of_finset_lem h_step_53388 Finset.univ aux_sym_6279 (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => h_step_17583 i)
      simp only [hsum, Nat.cast_ofNat] at h_step_7961
      have h := h_step_53388 1 (a * 4) _ _ _ _ (h_step_36575 μ) h_step_7961
      refine AuxNs3545.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact h_step_36023 μ hμ
    have h_step_25190 := AuxNs3545.add hS1 (AuxNs3545.aux_sym_39 _ aux_sym_10464)
    refine AuxNs3545.mono h_step_25190 le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact exp_le_lem_151 a r Λ B _ _ h_step_25591 h_step_22153 hB (by positivity) hbl (finset_card_le_lem_12 r a)

end aux_sym_5167.aux_sym_10058
