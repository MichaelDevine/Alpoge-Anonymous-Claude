import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open Filter Topology

namespace Arithmetic2.MilnorWood.Core.PolynomialRingsNs534.PolynomialRingsNs1092

open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

omit [TopologicalSpace X] in
private lemma log_le_lem_1576 (x : X) : 0 ≤ U.α x := by
  unfold MatrixLinearNs626.α
  apply Real.log_nonneg
  have : 0 ≤ matrixNormSumDef (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem polynomial_rings_mem_lem_480 (φ : X → ℝ) : (fun _ => (0 : ℂ)) ∈ U.core_arithmetic_eq_lem_244 φ :=
  ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun x _ => by simp⟩

theorem polynomial_rings_mem_lem_136 {φ : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.core_arithmetic_eq_lem_244 φ) (hg : g ∈ U.core_arithmetic_eq_lem_244 φ) :
    (fun z => f z + g z) ∈ U.core_arithmetic_eq_lem_244 φ := by
  obtain ⟨hfh, core_arithmetic_eq_zero_lem_46, C₁, hC₁⟩ := hf
  obtain ⟨hgh, hg0, C₂, hC₂⟩ := hg
  refine ⟨fun O σ h => (hfh O σ h).add (hgh O σ h), fun x hx => by simp [core_arithmetic_eq_zero_lem_46 x hx, hg0 x hx],
    2 * C₁ + 2 * C₂, fun x hx => ?_⟩
  have h1 := hC₁ x hx
  have h2 := hC₂ x hx
  have h3 : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

theorem polynomial_rings_mem_lem_194 {φ : X → ℝ} (a : ℂ) {f : X → ℂ} (hf : f ∈ U.core_arithmetic_eq_lem_244 φ) : (fun z => a * f z) ∈ U.core_arithmetic_eq_lem_244 φ := by
  obtain ⟨hfh, core_arithmetic_eq_zero_lem_46, C, hC⟩ := hf
  refine ⟨fun O σ h => (hfh O σ h).const_mul a, fun x hx => by simp [core_arithmetic_eq_zero_lem_46 x hx], ‖a‖ ^ 2 * C, fun x hx => ?_⟩
  rw [norm_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

private lemma exp_norm_le_lem_84 {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.core_arithmetic_eq_lem_244 φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := by
  obtain ⟨-, -, C, hC⟩ := hf
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

theorem core_arithmetic_mem_lem_256 {a b : ℕ} (hab : a ≤ b) : U.core_arithmetic_eq_lem_244 ((a : ℝ) • U.α) ⊆ U.core_arithmetic_eq_lem_244 ((b : ℝ) • U.α) := by
  intro f hf
  obtain ⟨C, val_fld_5594, hC⟩ := exp_norm_le_lem_84 hf
  refine ⟨hf.1, hf.2.1, C, fun x hx => (hC x hx).trans (mul_le_mul_of_nonneg_left ?_ val_fld_5594)⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (log_le_lem_1576 x))

theorem matrix_linear_mem_of_exp_norm_lem {a b : ℕ} {f g : X → ℂ} (hf : f ∈ U.core_arithmetic_eq_lem_244 ((a : ℝ) • U.α)) (hg : g ∈ U.core_arithmetic_eq_lem_244 ((b : ℝ) • U.α)) :
    (fun z => f z * g z) ∈ U.core_arithmetic_eq_lem_244 (((a + b : ℕ) : ℝ) • U.α) := by
  obtain ⟨C₁, h_le_hyp_3296, hC₁⟩ := exp_norm_le_lem_84 hf
  obtain ⟨C₂, h_le_hyp_9922, hC₂⟩ := exp_norm_le_lem_84 hg
  refine ⟨fun O σ h => (hf.1 O σ h).mul (hg.1 O σ h), fun x hx => by simp [hf.2.1 x hx], C₁ * C₂,
    fun x hx => ?_⟩
  rw [norm_mul, mul_pow]
  have := mul_le_mul (hC₁ x hx) (hC₂ x hx) (sq_nonneg _) (mul_nonneg h_le_hyp_3296 (Real.exp_pos _).le)
  refine this.trans (le_of_eq ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_add, add_mul, Real.exp_add]
  ring

private lemma mvpoly_poly_eq_lem_2066 {n : ℕ} (h_poly_hyp_58 : Space2 n) (s : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : Space2 n => MvPolynomial.eval (ξ - h_poly_hyp_58) s := by
  induction s using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.sub_apply]
    exact hp.mul ((differentiable_apply i).sub_const _)

private lemma mvpoly_poly_norm_le_lem_8 {n T : ℕ} (h_poly_hyp_58 : Space2 n) (s : MvPolynomial (Fin n) ℂ) (hs : s.totalDegree ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : Space2 n, ‖MvPolynomial.eval (ξ - h_poly_hyp_58) s‖ ≤ M * (1 + matrixNormSumDef ξ) ^ T := by
  set K : ℝ := 1 + ∑ i, ‖h_poly_hyp_58 i‖
  have hK : 1 ≤ K := by
    have : 0 ≤ ∑ i, ‖h_poly_hyp_58 i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  refine ⟨(∑ d ∈ s.support, ‖s.coeff d‖) * K ^ T,
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (by linarith) _), fun ξ => ?_⟩
  set ρ : ℝ := 1 + matrixNormSumDef ξ
  have h_step_hyp_41780 : 0 ≤ matrixNormSumDef ξ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hρ : 1 ≤ ρ := by linarith
  have h_step_hyp_46074 : ∀ i, ‖(ξ - h_poly_hyp_58) i‖ ≤ K * ρ := by
    intro i
    have h1 : ‖ξ i‖ ^ 2 ≤ matrixNormSumDef ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ‖ξ i‖ ≤ ρ := by nlinarith [sq_nonneg (‖ξ i‖ - 1)]
    have h3 : ‖h_poly_hyp_58 i‖ ≤ K - 1 := by
      have := Finset.single_le_sum (f := fun j => ‖h_poly_hyp_58 j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      simp only [K]; linarith
    calc ‖(ξ - h_poly_hyp_58) i‖ ≤ ‖ξ i‖ + ‖h_poly_hyp_58 i‖ := by rw [Pi.sub_apply]; exact norm_sub_le _ _
      _ ≤ ρ + (K - 1) * ρ := by nlinarith
      _ = K * ρ := by ring
  have h_le_hyp_1650 : 1 ≤ K * ρ := one_le_mul_of_one_le_of_one_le hK hρ
  rw [MvPolynomial.eval_eq', mul_assoc, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖(ξ - h_poly_hyp_58) i ^ d i‖ ≤ ∏ i, (K * ρ) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h_step_hyp_46074 i) _
    _ = (K * ρ) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (K * ρ) ^ T := by
        refine pow_le_pow_right₀ h_le_hyp_1650 ((le_of_eq ?_).trans ((MvPolynomial.le_totalDegree hd).trans hs))
        rw [Finsupp.sum_fintype]
        intro; rfl
    _ = K ^ T * ρ ^ T := mul_pow _ _ _

private lemma mvpoly_poly_mem_lem_264 {T : ℕ} (s : MvPolynomial (Fin n) ℂ) (h_poly_hyp_58 : Space2 n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - h_poly_hyp_58) s) z) ∈ U.core_arithmetic_eq_lem_244 (((2 * T : ℕ) : ℝ) • U.α) := by
  obtain ⟨M, prop_fld_1538, hM⟩ := mvpoly_poly_norm_le_lem_8 h_poly_hyp_58 s hs
  refine ⟨fun O σ h => ?_, fun x hx => Set.indicator_of_notMem hx _, M ^ 2, fun x hx => ?_⟩
  · refine ((mvpoly_poly_eq_lem_2066 h_poly_hyp_58 s).differentiableOn).congr fun ξ hξ => ?_
    obtain ⟨h_mem_hyp_1556, h_le_hyp_3124⟩ := h.2.2 ξ hξ
    simp [Set.indicator_of_mem h_mem_hyp_1556, h_le_hyp_3124]
  · dsimp only
    rw [Set.indicator_of_mem hx]
    have hρ : 0 < 1 + matrixNormSumDef (U.p x) := by
      have : 0 ≤ matrixNormSumDef (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have matrix_linear_eq_lem_5150 : Real.exp ((((2 * T : ℕ) : ℝ) • U.α) x) = ((1 + matrixNormSumDef (U.p x)) ^ T) ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, MatrixLinearNs626.α]
      rw [Real.exp_nat_mul, Real.exp_log hρ, ← pow_mul, mul_comm T 2]
    rw [matrix_linear_eq_lem_5150, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2

private lemma polynomial_rings_mem_lem_596 {c k : ℕ} {g h : X → ℂ} (hg : g ∈ U.core_arithmetic_eq_lem_244 ((c : ℝ) • U.α))
    (hh : h ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • U.α)) (m : ℕ) : (fun z => h z * g z ^ m) ∈ U.core_arithmetic_eq_lem_244 (((k + m * c : ℕ) : ℝ) • U.α) := by
  induction m with
  | zero => simpa using hh
  | succ m ih =>
    have := matrix_linear_mem_of_exp_norm_lem ih hg
    rw [show k + m * c + c = k + (m + 1) * c by ring] at this
    convert this using 2 with z
    ring

theorem mvpoly_poly_sum_mem_lem_2 {c r T : ℕ} {g : Fin r → X → ℂ} (hg : ∀ i, g i ∈ U.core_arithmetic_eq_lem_244 ((c : ℝ) • U.α))
    (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ) (h_poly_hyp_58 : Space2 n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - h_poly_hyp_58) s) z * ∏ i, g i z ^ β i) ∈
      U.core_arithmetic_eq_lem_244 ((((∑ i, β i) * c + 2 * T : ℕ) : ℝ) • U.α) := by
  have key : ∀ t : Finset (Fin r),
      (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - h_poly_hyp_58) s) z * ∏ i ∈ t, g i z ^ β i) ∈
        U.core_arithmetic_eq_lem_244 (((2 * T + (∑ i ∈ t, β i) * c : ℕ) : ℝ) • U.α) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using mvpoly_poly_mem_lem_264 s h_poly_hyp_58 hs
    | insert j t hj ih =>
      have := polynomial_rings_mem_lem_596 (hg j) ih (β j)
      rw [show 2 * T + (∑ i ∈ t, β i) * c + β j * c = 2 * T + (∑ i ∈ insert j t, β i) * c by
        rw [Finset.sum_insert hj]; ring] at this
      convert this using 2 with z
      rw [Finset.prod_insert hj]
      ring
  have := key Finset.univ
  rwa [add_comm] at this

end Arithmetic2.MilnorWood.Core.PolynomialRingsNs534.PolynomialRingsNs1092
