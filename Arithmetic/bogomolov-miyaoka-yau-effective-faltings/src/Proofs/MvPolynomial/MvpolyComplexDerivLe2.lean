import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open Filter Topology

namespace aux_sym_5167.aux_sym_7962.Core.AuxNs1688.MvpolyComplexNs10

open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

omit [TopologicalSpace X] in
private lemma aux_le_lem_10145 (x : X) : 0 ≤ U.α x := by
  unfold aux_sym_2191.α
  apply Real.log_nonneg
  have : 0 ≤ aux_sym_1914 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem complex_mem_lem_65 (φ : X → ℝ) : (fun _ => (0 : ℂ)) ∈ U.aux_decl_379 φ :=
  ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun x _ => by simp⟩

theorem mem_of_complex_lem_42 {φ : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.aux_decl_379 φ) (hg : g ∈ U.aux_decl_379 φ) :
    (fun z => f z + g z) ∈ U.aux_decl_379 φ := by
  obtain ⟨hfh, aux_sym_706, C₁, hC₁⟩ := hf
  obtain ⟨hgh, hg0, C₂, hC₂⟩ := hg
  refine ⟨fun O σ h => (hfh O σ h).add (hgh O σ h), fun x hx => by simp [aux_sym_706 x hx, hg0 x hx],
    2 * C₁ + 2 * C₂, fun x hx => ?_⟩
  have h1 := hC₁ x hx
  have h2 := hC₂ x hx
  have h3 : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

theorem mem_of_complex_lem_58 {φ : X → ℝ} (a : ℂ) {f : X → ℂ} (hf : f ∈ U.aux_decl_379 φ) : (fun z => a * f z) ∈ U.aux_decl_379 φ := by
  obtain ⟨hfh, aux_sym_706, C, hC⟩ := hf
  refine ⟨fun O σ h => (hfh O σ h).const_mul a, fun x hx => by simp [aux_sym_706 x hx], ‖a‖ ^ 2 * C, fun x hx => ?_⟩
  rw [norm_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

private lemma norm_exp_le_of_complex_lem_38 {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.aux_decl_379 φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := by
  obtain ⟨-, -, C, hC⟩ := hf
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

theorem aux_lem_5801 {a b : ℕ} (hab : a ≤ b) : U.aux_decl_379 ((a : ℝ) • U.α) ⊆ U.aux_decl_379 ((b : ℝ) • U.α) := by
  intro f hf
  obtain ⟨C, aux_sym_9176, hC⟩ := norm_exp_le_of_complex_lem_38 hf
  refine ⟨hf.1, hf.2.1, C, fun x hx => (hC x hx).trans (mul_le_mul_of_nonneg_left ?_ aux_sym_9176)⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (aux_le_lem_10145 x))

theorem mem_of_complex_lem_100 {a b : ℕ} {f g : X → ℂ} (hf : f ∈ U.aux_decl_379 ((a : ℝ) • U.α)) (hg : g ∈ U.aux_decl_379 ((b : ℝ) • U.α)) :
    (fun z => f z * g z) ∈ U.aux_decl_379 (((a + b : ℕ) : ℝ) • U.α) := by
  obtain ⟨C₁, h_step_12040, hC₁⟩ := norm_exp_le_of_complex_lem_38 hf
  obtain ⟨C₂, h_step_35402, hC₂⟩ := norm_exp_le_of_complex_lem_38 hg
  refine ⟨fun O σ h => (hf.1 O σ h).mul (hg.1 O σ h), fun x hx => by simp [hf.2.1 x hx], C₁ * C₂,
    fun x hx => ?_⟩
  rw [norm_mul, mul_pow]
  have := mul_le_mul (hC₁ x hx) (hC₂ x hx) (sq_nonneg _) (mul_nonneg h_step_12040 (Real.exp_pos _).le)
  refine this.trans (le_of_eq ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_add, add_mul, Real.exp_add]
  ring

private lemma mvpoly_complex_lem_28 {n : ℕ} (h_step_30717 : AuxStruct22 n) (s : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : AuxStruct22 n => MvPolynomial.eval (ξ - h_step_30717) s := by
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

private lemma mvpoly_norm_le_of_complex_lem_4 {n T : ℕ} (h_step_30717 : AuxStruct22 n) (s : MvPolynomial (Fin n) ℂ) (hs : s.totalDegree ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : AuxStruct22 n, ‖MvPolynomial.eval (ξ - h_step_30717) s‖ ≤ M * (1 + aux_sym_1914 ξ) ^ T := by
  set K : ℝ := 1 + ∑ i, ‖h_step_30717 i‖
  have hK : 1 ≤ K := by
    have : 0 ≤ ∑ i, ‖h_step_30717 i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  refine ⟨(∑ d ∈ s.support, ‖s.coeff d‖) * K ^ T,
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (by linarith) _), fun ξ => ?_⟩
  set ρ : ℝ := 1 + aux_sym_1914 ξ
  have h_step_36865 : 0 ≤ aux_sym_1914 ξ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hρ : 1 ≤ ρ := by linarith
  have h_step_40667 : ∀ i, ‖(ξ - h_step_30717) i‖ ≤ K * ρ := by
    intro i
    have h1 : ‖ξ i‖ ^ 2 ≤ aux_sym_1914 ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ‖ξ i‖ ≤ ρ := by nlinarith [sq_nonneg (‖ξ i‖ - 1)]
    have h3 : ‖h_step_30717 i‖ ≤ K - 1 := by
      have := Finset.single_le_sum (f := fun j => ‖h_step_30717 j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      simp only [K]; linarith
    calc ‖(ξ - h_step_30717) i‖ ≤ ‖ξ i‖ + ‖h_step_30717 i‖ := by rw [Pi.sub_apply]; exact norm_sub_le _ _
      _ ≤ ρ + (K - 1) * ρ := by nlinarith
      _ = K * ρ := by ring
  have h_step_6205 : 1 ≤ K * ρ := one_le_mul_of_one_le_of_one_le hK hρ
  rw [MvPolynomial.eval_eq', mul_assoc, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖(ξ - h_step_30717) i ^ d i‖ ≤ ∏ i, (K * ρ) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h_step_40667 i) _
    _ = (K * ρ) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (K * ρ) ^ T := by
        refine pow_le_pow_right₀ h_step_6205 ((le_of_eq ?_).trans ((MvPolynomial.le_totalDegree hd).trans hs))
        rw [Finsupp.sum_fintype]
        intro; rfl
    _ = K ^ T * ρ ^ T := mul_pow _ _ _

private lemma mvpoly_eval_mem_of_complex_lem_4 {T : ℕ} (s : MvPolynomial (Fin n) ℂ) (h_step_30717 : AuxStruct22 n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - h_step_30717) s) z) ∈ U.aux_decl_379 (((2 * T : ℕ) : ℝ) • U.α) := by
  obtain ⟨M, aux_sym_7333, hM⟩ := mvpoly_norm_le_of_complex_lem_4 h_step_30717 s hs
  refine ⟨fun O σ h => ?_, fun x hx => Set.indicator_of_notMem hx _, M ^ 2, fun x hx => ?_⟩
  · refine ((mvpoly_complex_lem_28 h_step_30717 s).differentiableOn).congr fun ξ hξ => ?_
    obtain ⟨h_step_19365, h_step_11501⟩ := h.2.2 ξ hξ
    simp [Set.indicator_of_mem h_step_19365, h_step_11501]
  · dsimp only
    rw [Set.indicator_of_mem hx]
    have hρ : 0 < 1 + aux_sym_1914 (U.p x) := by
      have : 0 ≤ aux_sym_1914 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have aux_sym_4200 : Real.exp ((((2 * T : ℕ) : ℝ) • U.α) x) = ((1 + aux_sym_1914 (U.p x)) ^ T) ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, aux_sym_2191.α]
      rw [Real.exp_nat_mul, Real.exp_log hρ, ← pow_mul, mul_comm T 2]
    rw [aux_sym_4200, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2

private lemma mem_of_complex_lem_188 {c k : ℕ} {g h : X → ℂ} (hg : g ∈ U.aux_decl_379 ((c : ℝ) • U.α))
    (hh : h ∈ U.aux_decl_379 ((k : ℝ) • U.α)) (m : ℕ) : (fun z => h z * g z ^ m) ∈ U.aux_decl_379 (((k + m * c : ℕ) : ℝ) • U.α) := by
  induction m with
  | zero => simpa using hh
  | succ m ih =>
    have := mem_of_complex_lem_100 ih hg
    rw [show k + m * c + c = k + (m + 1) * c by ring] at this
    convert this using 2 with z
    ring

theorem mvpoly_eval_mem_of_complex_lem_2 {c r T : ℕ} {g : Fin r → X → ℂ} (hg : ∀ i, g i ∈ U.aux_decl_379 ((c : ℝ) • U.α))
    (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ) (h_step_30717 : AuxStruct22 n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - h_step_30717) s) z * ∏ i, g i z ^ β i) ∈
      U.aux_decl_379 ((((∑ i, β i) * c + 2 * T : ℕ) : ℝ) • U.α) := by
  have key : ∀ t : Finset (Fin r),
      (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - h_step_30717) s) z * ∏ i ∈ t, g i z ^ β i) ∈
        U.aux_decl_379 (((2 * T + (∑ i ∈ t, β i) * c : ℕ) : ℝ) • U.α) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using mvpoly_eval_mem_of_complex_lem_4 s h_step_30717 hs
    | insert j t hj ih =>
      have := mem_of_complex_lem_188 (hg j) ih (β j)
      rw [show 2 * T + (∑ i ∈ t, β i) * c + β j * c = 2 * T + (∑ i ∈ insert j t, β i) * c by
        rw [Finset.sum_insert hj]; ring] at this
      convert this using 2 with z
      rw [Finset.prod_insert hj]
      ring
  have := key Finset.univ
  rwa [add_comm] at this

end aux_sym_5167.aux_sym_7962.Core.AuxNs1688.MvpolyComplexNs10
