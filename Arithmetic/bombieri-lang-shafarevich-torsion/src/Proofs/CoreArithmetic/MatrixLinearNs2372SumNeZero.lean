import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff

set_option autoImplicit false
namespace MatrixLinearNs2372

open Complex Metric Finset

private noncomputable def IsSumNeZeroPred24 (L : ℕ) (ω z : ℂ) : ℂ :=
  (L : ℂ)⁻¹ * ∑ j ∈ range L, (z / ω) ^ j

private theorem core_arithmetic_eq_lem_11876 {L : ℕ} {ζ ρ : ℂ} (hζ : IsPrimitiveRoot ζ L) (hρ : ρ ≠ 0)
    {k l : ℕ} (hk : k < L) (hl : l < L) :
    IsSumNeZeroPred24 L (ρ * ζ ^ l) (ρ * ζ ^ k) = if k = l then 1 else 0 := by
  have prop_fld_972 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hq : ρ * ζ ^ k / (ρ * ζ ^ l) = ζ ^ k / ζ ^ l := mul_div_mul_left _ _ hρ
  unfold IsSumNeZeroPred24
  rw [hq]
  split_ifs with artin_galois_exists_lem_838
  · subst artin_galois_exists_lem_838
    rw [div_self (pow_ne_zero _ prop_fld_972)]
    simp [hL]
  · have coeff_ne_zero_of_val_lem : ζ ^ k / ζ ^ l ≠ 1 := fun h =>
      artin_galois_exists_lem_838 (hζ.pow_inj hk hl ((div_eq_one_iff_eq (pow_ne_zero _ prop_fld_972)).1 h))
    have deriv_coeff_nat_deg_le_lem_6 : (ζ ^ k / ζ ^ l) ^ L = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm l, pow_mul, pow_mul, hζ.pow_eq_one]
      simp
    rw [geom_sum_eq coeff_ne_zero_of_val_lem, deriv_coeff_nat_deg_le_lem_6, sub_self, zero_div, mul_zero]

private theorem norm_le_lem_1162 {L : ℕ} (hL : 0 < L) {ω z : ℂ} {B : ℝ}
    (hB : ∀ j < L, ‖z / ω‖ ^ j ≤ B) : ‖IsSumNeZeroPred24 L ω z‖ ≤ B := by
  unfold IsSumNeZeroPred24
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hsum : ‖∑ j ∈ range L, (z / ω) ^ j‖ ≤ L * B :=
    calc ‖∑ j ∈ range L, (z / ω) ^ j‖ ≤ ∑ j ∈ range L, ‖(z / ω) ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range L, B := sum_le_sum fun j hj => by
          rw [norm_pow]; exact hB j (mem_range.1 hj)
      _ = L * B := by simp
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (L : ℝ)⁻¹ * ‖∑ j ∈ range L, (z / ω) ^ j‖ ≤ (L : ℝ)⁻¹ * (L * B) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hL'.le)
    _ = B := by field_simp

private theorem diff_on_diff_prod_mem_lem_8 {U : Set ℂ} (hU : IsOpen U) (w : ℕ → ℂ) (n : ℕ)
    (hw : ∀ j < n, w j ∈ U) (hinj : ∀ i < n, ∀ j < n, w i = w j → i = j) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h U) (h0 : ∀ j < n, h (w j) = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z, h z = (∏ j ∈ range n, (z - w j)) * g z := by
  induction n with
  | zero => exact ⟨h, hh, fun z => by simp⟩
  | succ n ih =>
    obtain ⟨g, hg, h_ne_zero_hyp_186⟩ := ih (fun j hj => hw j (by omega))
      (fun i hi j hj => hinj i (by omega) j (by omega)) (fun j hj => h0 j (by omega))
    have mvpoly_poly_tot_deg_le_lem_206 : (∏ j ∈ range n, (w n - w j)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro j hj
      have hj' := mem_range.1 hj
      exact sub_ne_zero.2 fun e => by have := hinj n (by omega) j (by omega) e; omega
    have hgn : g (w n) = 0 := by
      have := h_ne_zero_hyp_186 (w n)
      rw [h0 n (by omega)] at this
      exact (mul_eq_zero.1 this.symm).resolve_left mvpoly_poly_tot_deg_le_lem_206
    refine ⟨dslope g (w n), (Complex.differentiableOn_dslope (hU.mem_nhds (hw n (by omega)))).2 hg,
      fun z => ?_⟩
    have hd := sub_smul_dslope g (w n) z
    rw [smul_eq_mul, hgn, sub_zero] at hd
    rw [h_ne_zero_hyp_186 z, prod_range_succ, ← hd]
    ring

theorem core_arithmetic_eq_lem_23848 : IsDiffOnDiffNormLePred2 := by
  intro f L ρ s ε hL hρ h_le_hyp_5268 hf hs hε z hz
  set ζ : ℂ := exp (2 * Real.pi * I / L) with h_step_hyp_40152
  have hζ : IsPrimitiveRoot ζ L := Complex.isPrimitiveRoot_exp L (by omega)
  have h_norm_hyp_56 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have h_mem_hyp_3336 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h_norm_hyp_176 : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
  set ω : ℕ → ℂ := fun l => (ρ : ℂ) * ζ ^ l with h_step_hyp_9616
  have h_norm_hyp_156 : ∀ l, ‖ω l‖ = ρ := fun l => by simp only [h_step_hyp_9616, norm_mul, norm_pow, h_norm_hyp_56, h_norm_hyp_176, one_pow, mul_one]
  have h_norm_lt_hyp : ∀ l < L, ‖f (ω l)‖ ≤ ε := by
    intro l hl
    have := hε ⟨l, hl⟩
    have hex : ex (((l : ℕ) : ℂ) / (L : ℂ)) = ζ ^ l := by
      rw [ex, h_step_hyp_40152, ← Complex.exp_nat_mul]
      congr 1
      ring
    simpa [hex, h_step_hyp_9616] using this
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (h_norm_lt_hyp 0 hL)
  set p : ℂ → ℂ := fun z => ∑ l ∈ range L, f (ω l) * IsSumNeZeroPred24 L (ω l) z with h_step_hyp_13888
  have h_lt_hyp_2246 : ∀ k < L, p (ω k) = f (ω k) := by
    intro k hk
    simp only [h_step_hyp_13888, h_step_hyp_9616]
    rw [sum_eq_single k]
    · rw [core_arithmetic_eq_lem_11876 hζ h_mem_hyp_3336 hk hk]; simp
    · intro l hl hlk
      rw [core_arithmetic_eq_lem_11876 hζ h_mem_hyp_3336 hk (mem_range.1 hl)]; simp [Ne.symm hlk]
    · intro hk'
      exact absurd (mem_range.2 hk) hk'
  have hpb : ∀ z B, 0 ≤ B → (∀ l < L, ‖IsSumNeZeroPred24 L (ω l) z‖ ≤ B) → ‖p z‖ ≤ L * ε * B := by
    intro z B hB0 hB
    calc ‖p z‖ ≤ ∑ l ∈ range L, ‖f (ω l) * IsSumNeZeroPred24 L (ω l) z‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ range L, ε * B := sum_le_sum fun l hl => by
          rw [norm_mul]
          exact mul_le_mul (h_norm_lt_hyp l (mem_range.1 hl)) (hB l (mem_range.1 hl)) (norm_nonneg _) hε0
      _ = L * ε * B := by simp; ring
  have hpd : Differentiable ℂ p := by
    simp only [h_step_hyp_13888, IsSumNeZeroPred24]
    fun_prop
  have h_lt_hyp_336 : ∀ i < L, ∀ j < L, ω i = ω j → i = j := fun i hi j hj e =>
    hζ.pow_inj hi hj (mul_left_cancel₀ h_mem_hyp_3336 e)
  obtain ⟨g, hg, h_ne_zero_hyp_186⟩ := diff_on_diff_prod_mem_lem_8 isOpen_ball ω L
    (fun j _ => by rw [mem_ball_zero_iff, h_norm_hyp_156]; linarith) h_lt_hyp_336 (fun z => f z - p z)
    (hf.sub hpd.differentiableOn) (fun j hj => by simp only [h_lt_hyp_2246 j hj, sub_self])
  have hQ : ∀ z, ∏ j ∈ range L, (z - ω j) = z ^ L - (ρ : ℂ) ^ L := by
    intro z
    have e := congrArg (Polynomial.eval z) (X_pow_sub_C_eq_prod hζ hL (rfl : (ρ : ℂ) ^ L = _))
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at e
    rw [e]
    exact prod_congr rfl fun j _ => by rw [h_step_hyp_9616, mul_comm]
  have h_step_hyp_37446 : ρ ^ L ≤ 1 / 2 := (pow_le_of_le_one hρ.le (by linarith) (by omega)).trans h_le_hyp_5268
  have h_lt_hyp_2110 : 0 < ρ ^ L := pow_pos hρ L
  have ha : 0 < ρ ^ (L - 1) := pow_pos hρ _
  have h_step_hyp_2866 : ∀ t ∈ sphere (0 : ℂ) 1, ‖g t‖ ≤ 2 * (s + L * ε / ρ ^ (L - 1)) := by
    intro t ht
    rw [mem_sphere_zero_iff_norm] at ht
    have hft : ‖f t‖ ≤ s := hs t (by rw [mem_ball_zero_iff, ht]; norm_num)
    have matrix_linear_exists_lem_288 : ‖p t‖ ≤ L * ε * (1 / ρ) ^ (L - 1) := by
      refine hpb t _ (by positivity) fun l _ => norm_le_lem_1162 hL fun j hj => ?_
      rw [norm_div, ht, h_norm_hyp_156]
      exact pow_le_pow_right₀ (by rw [le_div_iff₀ hρ]; linarith) (by omega)
    have h_step_hyp_45786 : 1 / 2 ≤ ‖t ^ L - (ρ : ℂ) ^ L‖ := by
      have := norm_sub_norm_le (t ^ L) ((ρ : ℂ) ^ L)
      rw [norm_pow, norm_pow, ht, h_norm_hyp_176, one_pow] at this
      linarith
    have hfp : ‖f t - p t‖ ≤ s + L * ε / ρ ^ (L - 1) := by
      have := norm_sub_le (f t) (p t)
      rw [one_div, inv_pow, ← div_eq_mul_inv] at matrix_linear_exists_lem_288
      linarith
    rw [h_ne_zero_hyp_186 t, hQ t, norm_mul] at hfp
    have := mul_le_mul_of_nonneg_right h_step_hyp_45786 (norm_nonneg (g t))
    linarith
  have deriv_card_coeff_prop_lem : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; linarith
  have h_ne_zero_hyp_464 : ‖g z‖ ≤ 2 * (s + L * ε / ρ ^ (L - 1)) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((hg.mono ((closure_ball _ one_ne_zero).trans_subset
        (closedBall_subset_ball (by norm_num)))).diffContOnCl)
      (fun t ht => h_step_hyp_2866 t (by rwa [frontier_ball _ one_ne_zero] at ht)) deriv_card_coeff_prop_lem
  have hpz : ‖p z‖ ≤ L * ε * 1 :=
    hpb z 1 zero_le_one fun l _ => norm_le_lem_1162 hL fun j _ =>
      pow_le_one₀ (norm_nonneg _) (by rw [norm_div, h_norm_hyp_156, div_le_one hρ]; exact hz)
  have hQz : ‖z ^ L - (ρ : ℂ) ^ L‖ ≤ 2 * ρ ^ L := by
    have := norm_sub_le (z ^ L) ((ρ : ℂ) ^ L)
    rw [norm_pow, norm_pow, h_norm_hyp_176] at this
    have := pow_le_pow_left₀ (norm_nonneg z) hz L
    linarith
  have hfz : ‖f z‖ ≤ ‖p z‖ + ‖z ^ L - (ρ : ℂ) ^ L‖ * ‖g z‖ := by
    have e : f z = p z + (z ^ L - (ρ : ℂ) ^ L) * g z := by rw [← hQ z, ← h_ne_zero_hyp_186 z]; ring
    rw [e]
    exact (norm_add_le _ _).trans (by rw [norm_mul])
  have mvpoly_poly_tot_deg_le_lem_206 : ‖z ^ L - (ρ : ℂ) ^ L‖ * ‖g z‖ ≤ 2 * ρ ^ L * (2 * (s + L * ε / ρ ^ (L - 1))) :=
    mul_le_mul hQz h_ne_zero_hyp_464 (norm_nonneg _) (by positivity)
  have hsplit : ρ ^ L = ρ ^ (L - 1) * ρ := by rw [← pow_succ]; congr 1; omega
  have matrix_linear_eq_lem_5150 : 2 * ρ ^ L * (2 * (s + L * ε / ρ ^ (L - 1))) = 4 * ρ ^ L * s + 4 * ρ * (L * ε) := by
    rw [hsplit]; field_simp; ring
  have h_le_hyp_2984 : 0 ≤ (L : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε0
  nlinarith

end MatrixLinearNs2372
