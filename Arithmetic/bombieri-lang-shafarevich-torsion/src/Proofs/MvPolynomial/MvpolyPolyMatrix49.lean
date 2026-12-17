module
public import Proofs.Measure.MeasureIntegrableIntegral29

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology

namespace AuxNs1265

variable {g : ℕ}

def matrixComplexSumDef_9 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) : ℝ :=
  ∑ j, ∑ k, u j * (τ j k).im * u k

theorem complex_eq_of_matrix_lem_49 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) :
    matrixComplexSumDef_9 τ u = star u ⬝ᵥ ((τ.map Complex.im) *ᵥ u) := by
  simp only [matrixComplexSumDef_9, dotProduct, mulVec, Matrix.map_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem eq_of_matrix_complex_lem_55 (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) (u : Fin g → ℝ) :
    matrixComplexSumDef_9 τ (r • u) = r ^ 2 * matrixComplexSumDef_9 τ u := by
  simp only [matrixComplexSumDef_9, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem norm_sum_le_lem_2 (u : Fin g → ℝ) : ∑ j, u j ^ 2 ≤ g * ‖u‖ ^ 2 := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin g)), u j ^ 2 ≤ ‖u‖ ^ 2 := by
    intro j _
    have h1 : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
    rw [Real.norm_eq_abs] at h1
    rw [← sq_abs (u j)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∑ j, u j ^ 2 ≤ ∑ _j : Fin g, ‖u‖ ^ 2 := Finset.sum_le_sum h
    _ = g * ‖u‖ ^ 2 := by simp

theorem sum_le_of_matrix_complex_lem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    ∃ l : ℝ, 0 < l ∧ ∀ u : Fin g → ℝ,
      l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    exact ⟨1, one_pos, fun u => by simp⟩
  have hpos : ∀ u : Fin g → ℝ, u ≠ 0 → 0 < matrixComplexSumDef_9 τ u := by
    intro u hu
    rw [complex_eq_of_matrix_lem_49]
    exact hτ.2.dotProduct_mulVec_pos hu
  have hcont : Continuous (matrixComplexSumDef_9 τ) := by
    unfold matrixComplexSumDef_9
    fun_prop
  have aux_sym_8036 : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    simp [pi_norm_const]
  obtain ⟨u₀, h_step_22970, aux_sym_2099⟩ :=
    (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn aux_sym_8036 hcont.continuousOn
  have h_step_7506 : u₀ ≠ 0 := by
    rintro rfl
    simp at h_step_22970
  set m := matrixComplexSumDef_9 τ u₀ with hm
  have h_step_8699 : 0 < m := hpos u₀ h_step_7506
  have h_step_25605 : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨m / g, div_pos h_step_8699 h_step_25605, fun u => ?_⟩
  change m / g * ∑ j, u j ^ 2 ≤ matrixComplexSumDef_9 τ u
  by_cases hu : u = 0
  · subst hu
    simp [matrixComplexSumDef_9]
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have aux_sym_6589 : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have h1 : m ≤ matrixComplexSumDef_9 τ (‖u‖⁻¹ • u) := aux_sym_2099 aux_sym_6589
  have h2 : matrixComplexSumDef_9 τ u = ‖u‖ ^ 2 * matrixComplexSumDef_9 τ (‖u‖⁻¹ • u) := by
    rw [eq_of_matrix_complex_lem_55, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  have h3 := norm_sum_le_lem_2 u
  rw [h2]
  calc m / g * ∑ j, u j ^ 2 ≤ m / g * (g * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (div_pos h_step_8699 h_step_25605).le
    _ = ‖u‖ ^ 2 * m := by field_simp
    _ ≤ ‖u‖ ^ 2 * matrixComplexSumDef_9 τ (‖u‖⁻¹ • u) := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem prod_lem_51 {g : ℕ} (h : Fin g → ℤ → ℝ) (h0 : ∀ j n, 0 ≤ h j n)
    (hs : ∀ j, Summable (h j)) : Summable (fun n : Fin g → ℤ => ∏ j, h j (n j)) := by
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ g ih =>
    have h_step_12352 := ih (fun j => h j.succ) (fun j n => h0 _ n) (fun j => hs _)
    have aux_sym_8200 := Summable.mul_of_nonneg (hs 0) h_step_12352 (fun n => h0 0 n)
      (fun n => Finset.prod_nonneg fun j _ => h0 _ _)
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine aux_sym_8200.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem exp_lem_10 {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(c * ((n : ℝ) + a) ^ 2))) := by
  have hT : 0 < c / Real.pi := div_pos hc Real.pi_pos
  refine (summable_pow_mul_jacobiTheta₂_term_bound (|a| * c / Real.pi) hT 0).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  simp only [pow_zero, one_mul]
  rw [Real.exp_le_exp, Int.cast_abs]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have key : -Real.pi * (c / Real.pi * (n : ℝ) ^ 2 - 2 * (|a| * c / Real.pi) * |(n : ℝ)|) =
      -(c * ((n : ℝ) ^ 2 - 2 * |a| * |(n : ℝ)|)) := by
    field_simp
  rw [key, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by
    rw [← abs_mul]
    exact neg_abs_le _
  nlinarith [sq_nonneg a]

theorem exp_sum_lem_6 {l : ℝ} (hl : 0 < l) (α : Fin g → ℝ) :
    Summable (fun n : Fin g → ℤ => (1 + ∑ j, ((n j : ℝ) + α j) ^ 2) *
      Real.exp (-(l * ∑ j, ((n j : ℝ) + α j) ^ 2))) := by
  have hbase : Summable (fun n : Fin g → ℤ => ∏ j, Real.exp (-(l / 2 * ((n j : ℝ) + α j) ^ 2))) :=
    prod_lem_51 (fun j n => Real.exp (-(l / 2 * ((n : ℝ) + α j) ^ 2)))
      (fun _ _ => (Real.exp_pos _).le) fun j => exp_lem_10 (half_pos hl) (α j)
  refine (hbase.mul_left (1 + 2 / l)).of_nonneg_of_le (fun n => ?_) fun n => ?_
  · have : 0 ≤ ∑ j, ((n j : ℝ) + α j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  · rw [← Real.exp_sum]
    set s := ∑ j, ((n j : ℝ) + α j) ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum : ∑ j, -(l / 2 * ((n j : ℝ) + α j) ^ 2) = -(l / 2 * s) := by
      rw [hs, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [hsum]
    have e1 : Real.exp (-(l * s)) = Real.exp (-(l / 2 * s)) * Real.exp (-(l / 2 * s)) := by
      rw [← Real.exp_add]
      ring_nf
    have e2 : l / 2 * s ≤ Real.exp (l / 2 * s) := by
      have := Real.add_one_le_exp (l / 2 * s)
      linarith
    have aux_sym_7858 : s * Real.exp (-(l / 2 * s)) ≤ 2 / l := by
      have hx : Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) = 1 := by
        rw [← Real.exp_add]; simp
      have : l / 2 * s * Real.exp (-(l / 2 * s)) ≤ 1 := by
        calc l / 2 * s * Real.exp (-(l / 2 * s))
            ≤ Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) :=
              mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
          _ = 1 := hx
      rw [le_div_iff₀ hl]
      nlinarith
    have aux_sym_755 : Real.exp (-(l / 2 * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ l / 2 * s := by positivity
      linarith
    rw [e1]
    have hE := Real.exp_pos (-(l / 2 * s))
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_7858 hE.le, mul_le_mul_of_nonneg_right aux_sym_755 hE.le]

def auxDef_5488 (p : auxDef_8359 g) : ℤ := if p.1.1 = p.1.2 then 1 else 2

theorem sum_eq_lem_325 {R : Type*} [CommRing R] (f : Fin g → Fin g → R)
    (hf : ∀ j k, f j k = f k j) :
    ∑ p : auxDef_8359 g, (auxDef_5488 p : R) * f p.1.1 p.1.2 = ∑ j, ∑ k, f j k := by
  rw [← Fintype.sum_prod_type']
  have h1 : ∑ p : auxDef_8359 g, (auxDef_5488 p : R) * f p.1.1 p.1.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        ((if q.1 = q.2 then 1 else 2 : ℤ) : R) * f q.1 q.2 := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2))
      (p := fun q => q.1 ≤ q.2) (by simp)]
    rfl
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin g × Fin g => q.1 ≤ q.2)]
  have h2 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => ¬ q.1 ≤ q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp [hf]
  have h3 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        (if q.1 = q.2 then 0 else f q.1 q.2) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : q.1 = q.2
    · simp [h]
    · simp [h, lt_iff_le_and_ne]
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> push_cast <;> ring

def auxDef_13327 {M : ℕ} (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

def auxDef_10693 {M : ℕ} (c : aux_sym_10374 g M) (n : Fin g → ℤ) : auxDef_8359 g → ℤ :=
  fun p => auxDef_5488 p * auxDef_13327 c n p.1.1 * auxDef_13327 c n p.1.2

theorem aux_lem_23480 {M : ℕ} (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    AuxNs2031 (auxDef_10693 c n) := by
  intro x
  have h := sum_eq_lem_325 (R := ℝ)
    (fun j k => (auxDef_13327 c n j : ℝ) * x j * ((auxDef_13327 c n k : ℝ) * x k))
    (fun j k => by ring)
  have h2 : ∑ p : auxDef_8359 g, (auxDef_10693 c n p : ℝ) * x p.1.1 * x p.1.2 =
      (∑ j, (auxDef_13327 c n j : ℝ) * x j) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [auxDef_10693]
    push_cast
    ring
  rw [h2]
  positivity

def auxDef_5455 {M : ℕ} (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) : ℝ :=
  n j + ((c.1 j : ℕ) : ℝ) / M

theorem complex_eq_lem_752 {M : ℕ} (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    aux_sym_7467 c n = fun j => ((auxDef_5455 c n j : ℝ) : ℂ) := by
  funext j
  simp [aux_sym_7467, auxDef_5455]

theorem complex_eq_lem_389 {M : ℕ} (hM : 0 < M) (c : aux_sym_10374 g M) (n : Fin g → ℤ)
    (j : Fin g) : ((auxDef_13327 c n j : ℤ) : ℂ) = M * aux_sym_7467 c n j := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [auxDef_13327, aux_sym_7467]
  push_cast
  field_simp

theorem exp_of_matrix_complex_lem_18 {M : ℕ} (hM : 0 < M) (c : aux_sym_10374 g M)
    (n : Fin g → ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    matrixComplexExpDef_2 (2 * M ^ 2) (auxDef_10693 c n) τ =
      exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := sum_eq_lem_325 (R := ℂ)
    (fun j k => (auxDef_13327 c n j : ℂ) * τ j k * auxDef_13327 c n k)
    (fun j k => by rw [hτ.apply j k]; ring)
  have hsum : ∑ p : auxDef_8359 g, (auxDef_10693 c n p : ℂ) * τ p.1.1 p.1.2 =
      (M : ℂ) ^ 2 * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n) := by
    calc ∑ p : auxDef_8359 g, (auxDef_10693 c n p : ℂ) * τ p.1.1 p.1.2
        = ∑ p : auxDef_8359 g, (auxDef_5488 p : ℂ) * ((auxDef_13327 c n p.1.1 : ℂ) *
            τ p.1.1 p.1.2 * auxDef_13327 c n p.1.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [auxDef_10693]
          push_cast
          ring
      _ = ∑ j, ∑ k, (auxDef_13327 c n j : ℂ) * τ j k * auxDef_13327 c n k := h
      _ = (M : ℂ) ^ 2 * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n) := by
          simp only [complex_eq_lem_389 hM, dotProduct, mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          ring
  unfold matrixComplexExpDef_2
  rw [hsum]
  congr 1
  push_cast
  field_simp

def complexExpDef_5 {M : ℕ} (c : aux_sym_10374 g M) (n : Fin g → ℤ) : ℂ :=
  exp (2 * Real.pi * I * (aux_sym_7467 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

theorem aux_lem_30824 {M : ℕ} (hM : 0 < M) (c : aux_sym_10374 g M)
    (n : Fin g → ℤ) : IsAlgebraic ℚ (complexExpDef_5 c n) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ((M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I *
      (aux_sym_7467 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)) =
      ((∑ j, auxDef_13327 c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [dotProduct, auxDef_13327, aux_sym_7467, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have aux_sym_5406 : complexExpDef_5 c n ^ (M ^ 2) = 1 := by
    rw [complexExpDef_5, ← Complex.exp_nat_mul, key, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨Polynomial.X ^ (M ^ 2) - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by positivity) 1, ?_⟩
  simp [aux_sym_5406]

theorem norm_eq_lem_49 {M : ℕ} (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    ‖complexExpDef_5 c n‖ = 1 := by
  have h : (aux_sym_7467 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M) =
      ((∑ j, auxDef_5455 c n j * (((c.2 j : ℕ) : ℝ) / M) : ℝ) : ℂ) := by
    rw [complex_eq_lem_752]
    simp [dotProduct]
  rw [complexExpDef_5, h, Complex.norm_exp]
  simp

theorem complex_lem_367 (τ : Matrix (Fin g) (Fin g) ℂ) (r : Fin g → ℝ) :
    ((fun j => (r j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (r j : ℂ)).im =
      ∑ j, ∑ k, r j * (τ j k).im * r k := by
  simp only [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.mul_im]
  ring

theorem sum_eq_of_matrix_complex_lem {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M) :
    matrixComplexDef_138 M τ c = ∑' n : Fin g → ℤ,
      exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n)) * complexExpDef_5 c n := by
  simp only [matrixComplexDef_138, aux_sym_3667, complexExpDef_5, Pi.zero_apply, zero_add,
    ← Complex.exp_add]
  rfl

theorem sum_of_complex_lem_4 {N : Type*} (hN : Finite N) (d : N → ℂ)
    (hd : ∀ n, IsAlgebraic ℚ (d n)) : IsAlgebraic ℚ (∑' n, d n) := by
  have := Fintype.ofFinite N
  rw [tsum_fintype, complex_iff_lem_90]
  exact Subalgebra.sum_mem _ fun n _ => complex_iff_lem_90.mp (hd n)

theorem aux_eq_lem_10437 {M : ℕ} (hM : 0 < M) (c : aux_sym_10374 g M)
    (T : auxDef_8359 g → ℤ) : Set.Finite {n : Fin g → ℤ | auxDef_10693 c n = T} := by
  let B : Fin g → ℤ := fun j => T ⟨(j, j), le_rfl⟩
  refine (Fintype.piFinset fun j => Finset.Icc (-B j) (B j)).finite_toSet.subset ?_
  intro n hn
  change auxDef_10693 c n = T at hn
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_coe]
  intro j
  have hdiag : auxDef_13327 c n j * auxDef_13327 c n j = B j := by
    simp [B, ← hn, auxDef_10693, auxDef_5488]
  have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := by positivity
  have haM : ((c.1 j : ℕ) : ℤ) < M := by exact_mod_cast (c.1 j).isLt
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hsq : n j * n j ≤ B j := by
    rw [← hdiag]
    simp only [auxDef_13327]
    rcases le_or_gt 0 (n j) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) h]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (show (0 : ℤ) ≤ -n j - 1 by omega)]
  have h1 := Int.le_self_sq (n j)
  have h2 := Int.le_self_sq (-n j)
  constructor <;> nlinarith

theorem norm_exp_le_of_matrix_lem_7 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {l : ℝ}
    (hl : ∀ u : Fin g → ℝ, l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k)
    (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    ‖exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n))‖ ≤
      Real.exp (-(Real.pi * l * ∑ j, auxDef_5455 c n j ^ 2)) := by
  rw [Complex.norm_exp, complex_eq_lem_752]
  refine Real.exp_le_exp.mpr ?_
  have h := hl (auxDef_5455 c n)
  have aux_sym_8919 : (Real.pi * I * ((fun j => (auxDef_5455 c n j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (auxDef_5455 c n j : ℂ))).re =
      -(Real.pi * ∑ j, ∑ k, auxDef_5455 c n j * (τ j k).im * auxDef_5455 c n k) := by
    rw [← complex_lem_367]
    simp [Complex.mul_re]
  rw [aux_sym_8919]
  nlinarith [Real.pi_pos]

theorem exp_sum_lem_3 {M : ℕ} {l : ℝ} (hl : 0 < l) (c : aux_sym_10374 g M) :
    Summable fun n : Fin g → ℤ => (1 + ∑ j, auxDef_5455 c n j ^ 2) *
      Real.exp (-(Real.pi * l * ∑ j, auxDef_5455 c n j ^ 2)) :=
  exp_sum_lem_6 (mul_pos Real.pi_pos hl) (fun j => ((c.1 j : ℕ) : ℝ) / M)

theorem aux_exists_lem_221 {M : ℕ} (hM : 0 < M) (c : aux_sym_10374 g M) :
    ∃ e, AuxNs6518 (2 * M ^ 2) e (fun τ => matrixComplexDef_138 M τ c) := by
  refine ⟨fun T => ∑' n : {n // auxDef_10693 c n = T}, complexExpDef_5 c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // auxDef_10693 c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact aux_lem_23480 c n
  · intro T
    exact sum_of_complex_lem_4 (aux_eq_lem_10437 hM c T).to_subtype _
      fun n => aux_lem_30824 hM c n
  · intro τ hτ
    obtain ⟨l, h_step_17229, hl⟩ := sum_le_of_matrix_complex_lem hτ
    have h_step_12338 : ∀ n, complexExpDef_5 c n * matrixComplexExpDef_2 (2 * M ^ 2) (auxDef_10693 c n) τ =
        exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n)) * complexExpDef_5 c n := by
      intro n
      rw [exp_of_matrix_complex_lem_18 hM c n hτ.1, mul_comm]
    have hs : Summable fun n => ‖complexExpDef_5 c n * matrixComplexExpDef_2 (2 * M ^ 2)
        (auxDef_10693 c n) τ‖ := by
      refine (exp_sum_lem_3 h_step_17229 c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      rw [h_step_12338, norm_mul, norm_eq_lem_49, mul_one]
      refine (norm_exp_le_of_matrix_lem_7 hl c n).trans ?_
      have h0 : 0 ≤ ∑ j, auxDef_5455 c n j ^ 2 := by positivity
      nlinarith [Real.exp_pos (-(Real.pi * l * ∑ j, auxDef_5455 c n j ^ 2))]
    refine norm_sum_eq_of_matrix_lem_2 _ _ τ hs ?_
    show HasSum _ (matrixComplexDef_138 M τ c)
    rw [sum_eq_of_matrix_complex_lem]
    simp only [h_step_12338] at hs ⊢
    exact hs.of_norm.hasSum

theorem eq_of_complex_lem_122 (p : auxDef_8359 g) (u : Fin g → ℂ) :
    u ⬝ᵥ matrixComplexDef_129 p *ᵥ u = 2 * u p.1.1 * u p.1.2 := by
  simp only [matrixComplexDef_129, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq]
  ring

theorem eq_of_matrix_complex_lem_212 (τ D : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (u : Fin g → ℂ) :
    u ⬝ᵥ (τ + t • D) *ᵥ u = u ⬝ᵥ τ *ᵥ u + t * (u ⬝ᵥ D *ᵥ u) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem sum_le_lem_366 (r : Fin g → ℝ) (j k : Fin g) : |r j * r k| ≤ ∑ i, r i ^ 2 := by
  have hj : r j ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ j)
  have hk : r k ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ k)
  rw [abs_mul]
  nlinarith [sq_nonneg (|r j| - |r k|), sq_abs (r j), sq_abs (r k)]

theorem aux_lem_13302 {M : ℕ} (hM : 0 < M) (c : aux_sym_10374 g M)
    (n : Fin g → ℤ) (j k : Fin g) : IsAlgebraic ℚ (aux_sym_7467 c n j * aux_sym_7467 c n k) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ = ((M : ℂ) ^ 2)⁻¹ := by simp
  have h : aux_sym_7467 c n j * aux_sym_7467 c n k = ((auxDef_13327 c n j * auxDef_13327 c n k : ℤ) :
      ℂ) * algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ := by
    rw [hq]
    push_cast
    rw [complex_eq_lem_389 hM, complex_eq_lem_389 hM]
    field_simp
  rw [h, complex_iff_lem_90]
  exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.algebraMap_mem _ _)

theorem exp_of_matrix_complex_lem_4 {M : ℕ} (c : aux_sym_10374 g M) (p : auxDef_8359 g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    HasSum (fun n : Fin g → ℤ => aux_sym_7467 c n p.1.1 * aux_sym_7467 c n p.1.2 *
      (exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n)) * complexExpDef_5 c n))
      (matrixComplexDerivDef_16 M τ c p) := by
  obtain ⟨l, h_step_17229, hl⟩ := sum_le_of_matrix_complex_lem hτ
  set D := matrixComplexDef_129 p
  let F : (Fin g → ℤ) → ℂ → ℂ := fun n t =>
    exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ (τ + t • D) *ᵥ aux_sym_7467 c n)) * complexExpDef_5 c n
  have hF : ∀ n, F n = fun t => exp (Real.pi * I * ((aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n) +
      t * (2 * aux_sym_7467 c n p.1.1 * aux_sym_7467 c n p.1.2))) * complexExpDef_5 c n := by
    intro n
    funext t
    simp only [F, eq_of_matrix_complex_lem_212, D, eq_of_complex_lem_122]
  have hderiv : ∀ n, HasDerivAt (F n) (exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ
      aux_sym_7467 c n)) * (Real.pi * I * (2 * aux_sym_7467 c n p.1.1 * aux_sym_7467 c n p.1.2)) *
      complexExpDef_5 c n) 0 := by
    intro n
    rw [hF n]
    have hG := (((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * aux_sym_7467 c n p.1.1 * aux_sym_7467 c n p.1.2)).const_add
      (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n)).const_mul ((Real.pi : ℂ) * I)
    have := (hG.cexp).mul_const (complexExpDef_5 c n)
    simpa using this
  have hbound : ∀ n, ∀ t ∈ Metric.ball (0 : ℂ) (l / 4), ‖F n t‖ ≤
      (1 + ∑ j, auxDef_5455 c n j ^ 2) *
        Real.exp (-(Real.pi * (l / 2) * ∑ j, auxDef_5455 c n j ^ 2)) := by
    intro n t ht
    rw [mem_ball_zero_iff] at ht
    have hS : 0 ≤ ∑ j, auxDef_5455 c n j ^ 2 := by positivity
    have hB := sum_le_lem_366 (auxDef_5455 c n) p.1.1 p.1.2
    have hq := hl (auxDef_5455 c n)
    have hti : |t.im| ≤ ‖t‖ := Complex.abs_im_le_norm t
    have aux_sym_8919 : (Real.pi * I * ((aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n) +
        t * (2 * aux_sym_7467 c n p.1.1 * aux_sym_7467 c n p.1.2))).re =
        -(Real.pi * ((∑ j, ∑ k, auxDef_5455 c n j * (τ j k).im * auxDef_5455 c n k) +
          t.im * (2 * (auxDef_5455 c n p.1.1 * auxDef_5455 c n p.1.2)))) := by
      rw [complex_eq_lem_752, ← complex_lem_367]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    rw [hF n, norm_mul, norm_eq_lem_49, mul_one, Complex.norm_exp, aux_sym_8919]
    have aux_sym_8200 : -(‖t‖ * (2 * |auxDef_5455 c n p.1.1 * auxDef_5455 c n p.1.2|)) ≤
        t.im * (2 * (auxDef_5455 c n p.1.1 * auxDef_5455 c n p.1.2)) := by
      have := abs_mul t.im (2 * (auxDef_5455 c n p.1.1 * auxDef_5455 c n p.1.2))
      have h2 := neg_abs_le (t.im * (2 * (auxDef_5455 c n p.1.1 * auxDef_5455 c n p.1.2)))
      rw [this, abs_mul, abs_two] at h2
      nlinarith [abs_nonneg (auxDef_5455 c n p.1.1 * auxDef_5455 c n p.1.2)]
    have aux_sym_4200 : Real.exp (-(Real.pi * ((∑ j, ∑ k, auxDef_5455 c n j * (τ j k).im *
        auxDef_5455 c n k) + t.im * (2 * (auxDef_5455 c n p.1.1 * auxDef_5455 c n p.1.2))))) ≤
        Real.exp (-(Real.pi * (l / 2) * ∑ j, auxDef_5455 c n j ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hnorm : ‖t‖ * (2 * |auxDef_5455 c n p.1.1 * auxDef_5455 c n p.1.2|) ≤
          l / 2 * ∑ j, auxDef_5455 c n j ^ 2 := by
        have := norm_nonneg t
        nlinarith [abs_nonneg (auxDef_5455 c n p.1.1 * auxDef_5455 c n p.1.2)]
      nlinarith [Real.pi_pos]
    refine aux_sym_4200.trans ?_
    nlinarith [Real.exp_pos (-(Real.pi * (l / 2) * ∑ j, auxDef_5455 c n j ^ 2))]
  have hdiff : ∀ n, Differentiable ℂ (F n) := by
    intro n
    rw [hF n]
    fun_prop
  have hsum := hasSum_deriv_of_summable_norm (exp_sum_lem_3 (half_pos h_step_17229) c)
    (fun n => (hdiff n).differentiableOn) Metric.isOpen_ball hbound
    (Metric.mem_ball_self (by positivity : (0 : ℝ) < l / 4))
  have h_step_54147 : (fun w => ∑' n, F n w) = fun t => matrixComplexDef_138 M (τ + t • D) c := by
    funext t
    rw [sum_eq_of_matrix_complex_lem]
  rw [h_step_54147] at hsum
  have h2 := hsum.div_const (2 * Real.pi * I)
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  convert h2 using 1
  all_goals first
    | rfl
    | (funext n
       rw [(hderiv n).deriv]
       field_simp)

theorem aux_exists_lem_104 {M : ℕ} (hM : 0 < M) (c : aux_sym_10374 g M)
    (p : auxDef_8359 g) :
    ∃ e, AuxNs6518 (2 * M ^ 2) e (fun τ => matrixComplexDerivDef_16 M τ c p) := by
  refine ⟨fun T => ∑' n : {n // auxDef_10693 c n = T},
    aux_sym_7467 c n p.1.1 * aux_sym_7467 c n p.1.2 * complexExpDef_5 c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // auxDef_10693 c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact aux_lem_23480 c n
  · intro T
    refine sum_of_complex_lem_4 (aux_eq_lem_10437 hM c T).to_subtype _
      fun n => ?_
    rw [complex_iff_lem_90]
    exact Subalgebra.mul_mem _
      (complex_iff_lem_90.mp (aux_lem_13302 hM c n _ _))
      (complex_iff_lem_90.mp (aux_lem_30824 hM c n))
  · intro τ hτ
    obtain ⟨l, h_step_17229, hl⟩ := sum_le_of_matrix_complex_lem hτ
    have h_step_12338 : ∀ n, aux_sym_7467 c n p.1.1 * aux_sym_7467 c n p.1.2 * complexExpDef_5 c n *
        matrixComplexExpDef_2 (2 * M ^ 2) (auxDef_10693 c n) τ =
        aux_sym_7467 c n p.1.1 * aux_sym_7467 c n p.1.2 *
          (exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n)) * complexExpDef_5 c n) := by
      intro n
      rw [exp_of_matrix_complex_lem_18 hM c n hτ.1]
      ring
    have hs : Summable fun n => ‖aux_sym_7467 c n p.1.1 * aux_sym_7467 c n p.1.2 * complexExpDef_5 c n *
        matrixComplexExpDef_2 (2 * M ^ 2) (auxDef_10693 c n) τ‖ := by
      refine (exp_sum_lem_3 h_step_17229 c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      have hw : ‖aux_sym_7467 c n p.1.1 * aux_sym_7467 c n p.1.2‖ =
          |auxDef_5455 c n p.1.1 * auxDef_5455 c n p.1.2| := by
        rw [complex_eq_lem_752]
        simp [abs_mul]
      rw [h_step_12338, norm_mul _ (exp _ * complexExpDef_5 c n), hw, norm_mul, norm_eq_lem_49, mul_one]
      have hB := sum_le_lem_366 (auxDef_5455 c n) p.1.1 p.1.2
      have hE := norm_exp_le_of_matrix_lem_7 hl c n
      have hS : 0 ≤ ∑ j, auxDef_5455 c n j ^ 2 := by positivity
      have hN := norm_nonneg (exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n)))
      calc |auxDef_5455 c n p.1.1 * auxDef_5455 c n p.1.2| *
            ‖exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n))‖
          ≤ (1 + ∑ j, auxDef_5455 c n j ^ 2) *
            ‖exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n))‖ := by
            exact mul_le_mul_of_nonneg_right (by linarith) hN
        _ ≤ _ := mul_le_mul_of_nonneg_left hE (by linarith)
    refine norm_sum_eq_of_matrix_lem_2 (L := 2 * M ^ 2)
      (fun n => aux_sym_7467 c n p.1.1 * aux_sym_7467 c n p.1.2 * complexExpDef_5 c n)
      (auxDef_10693 c) τ hs ?_
    show HasSum _ (matrixComplexDerivDef_16 M τ c p)
    simp only [h_step_12338]
    exact exp_of_matrix_complex_lem_4 c p hτ

end AuxNs1265

end aux_sym_5167.aux_sym_6953
