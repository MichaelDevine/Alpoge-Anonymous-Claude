import Proofs.CoreArithmetic.PolynomialRingsNs966ContExistsPred2

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma matrix_linear_eq_lem_8074 (U : MatrixLinearNs626 X n) : U.AbelianHeightsNs8 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma core_arithmetic_eq_of_cont_lem_8 {d : ℕ} {y : X → Space2 d} (hy : Continuous y) : IsContInjExistsPred y (id : X → X) := by
  refine ⟨⟨Space2 d, id, 1, one_pos, fun ξ _ => ?_, fun ξ _ => by simp⟩, y, hy, fun _ => rfl,
    fun a b h => (Prod.ext_iff.1 h).1⟩
  have : Subsingleton (id ⁻¹' {ξ} : Set (Space2 d)) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ ξ, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨ξ, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma cont_eq_lem_60 (U : MatrixLinearNs626 X n) (hp : ContinuousOn U.p U.Ω) : ContinuousOn U.α U.Ω := by
  have hn : ContinuousOn (fun x => matrixNormSumDef (U.p x)) U.Ω :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hp).norm.pow 2
  refine (continuousOn_const.add hn).log fun x _ => ?_
  have : 0 ≤ matrixNormSumDef (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  simp only [Pi.add_apply]
  linarith

private lemma cont_prop_lem_36 {ι : Type} [Fintype ι] {s : ι → X → ℂ} {A : Set X}
    (hs : ∀ i, ContinuousOn (s i) A) : ContinuousOn (cont_measurable_norm_eq_lem s) A :=
  continuousOn_finsetSum _ fun i _ => (hs i).norm.pow 2

private lemma core_arithmetic_le_lem_4646 {d : ℕ} (v : Space2 (d + 2)) (core_arithmetic_eq_lem_15176 : v 1 = 1) : 1 ≤ matrixNormSumDef v := by
  have h := Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ (1 : Fin (d + 2)))
  show 1 ≤ ∑ i, ‖v i‖ ^ 2
  simpa [core_arithmetic_eq_lem_15176] using h

private lemma core_arithmetic_mem_lem_256 (U : MatrixLinearNs626 X n) {φ φ' : X → ℝ} (hφ : ∀ x ∈ U.Ω, φ x ≤ φ' x) {f : X → ℂ}
    (hf : f ∈ U.core_arithmetic_eq_lem_244 φ) : f ∈ U.core_arithmetic_eq_lem_244 φ' := by
  obtain ⟨artin_galois_prop_lem_1672, zero, C, hC⟩ := hf
  refine ⟨artin_galois_prop_lem_1672, zero, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ max C 0 * Real.exp (φ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (φ' x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hφ x hx)) (le_max_right _ _)

private lemma matrix_linear_mem_of_exp_norm_lem (U : MatrixLinearNs626 X n) {φ φ' : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.core_arithmetic_eq_lem_244 φ) (hg : g ∈ U.core_arithmetic_eq_lem_244 φ') :
    f * g ∈ U.core_arithmetic_eq_lem_244 (φ + φ') := by
  obtain ⟨artin_galois_prop_lem_1672, zero, C, hC⟩ := hf
  obtain ⟨matrix_linear_eq_lem_6002, zero', C', hC'⟩ := hg
  refine ⟨fun O σ hσ => (artin_galois_prop_lem_1672 O σ hσ).mul (matrix_linear_eq_lem_6002 O σ hσ), fun x hx => by simp [zero x hx], C * C', fun x hx => ?_⟩
  have h₁ := hC x hx
  have h₂ := hC' x hx
  calc ‖(f * g) x‖ ^ 2 = ‖f x‖ ^ 2 * ‖g x‖ ^ 2 := by simp [mul_pow]
    _ ≤ (C * Real.exp (φ x)) * (C' * Real.exp (φ' x)) :=
      mul_le_mul h₁ h₂ (by positivity) ((sq_nonneg _).trans h₁)
    _ = C * C' * Real.exp ((φ + φ') x) := by simp only [Pi.add_apply, Real.exp_add]; ring

private lemma matrix_linear_mem_lem_1418 (U : MatrixLinearNs626 X n) {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.core_arithmetic_eq_lem_244 φ) :
    ∀ m : ℕ, 0 < m → f ^ m ∈ U.core_arithmetic_eq_lem_244 ((m : ℝ) • φ) := by
  intro m hm
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simpa using hf
    · rw [pow_succ]
      refine core_arithmetic_mem_lem_256 U (fun x _ => le_of_eq ?_) (matrix_linear_mem_of_exp_norm_lem U (ih hm') hf)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring

theorem core_arithmetic_eq_lem_24258 : IsCoreArithmeticEqPred436 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 adjoint n d e X _ U y κ b hU hy hb hκ hpos hψ j
  have deriv_sum_eq_of_analytic_lem := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU.1
  have h_ne_zero_hyp_1598 : ∀ x, 0 ≤ IsSuppAbsLePred y x := fun x => Real.log_nonneg (core_arithmetic_le_lem_4646 (y x) ((hy.2.1 x).2.2))
  have h_step_hyp_23174 : Continuous (IsSuppAbsLePred y) := by
    have : Continuous fun x => matrixNormSumDef (y x) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2
    exact this.log fun x => (zero_lt_one.trans_le (core_arithmetic_le_lem_4646 (y x) ((hy.2.1 x).2.2))).ne'
  have h_step_hyp_52656 : ContinuousOn κ U.Ω := by
    obtain ⟨c, r, W, hW, hWx⟩ := hκ.free
    have hsq : ContinuousOn (cont_measurable_norm_eq_lem W) U.Ω := cont_prop_lem_36 fun i => deriv_sum_eq_of_analytic_lem.2.2.2.2.2.1 _ (hW i).1
    have h' : ContinuousOn (fun x => Real.log (cont_measurable_norm_eq_lem W x) - (c : ℝ) * U.α x) U.Ω :=
      (hsq.log fun x hx => (hWx x hx).1.ne').sub (continuousOn_const.mul (cont_eq_lem_60 U deriv_sum_eq_of_analytic_lem.1))
    refine h'.congr fun x hx => ?_
    have := (hWx x hx).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  set M : ℕ := j + n + 2 with hM
  set q : ℕ := M * (e + 1) with hq
  have h_mem_hyp_2086 : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, hh₁, h_eq_hyp_6080⟩ := hpos (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, hh₂, h_eq_hyp_9002⟩ := hψ
  set Λ : X → ℝ := (M : ℝ) • (κ - IsSuppAbsLePred y) + IsSuppAbsLePred y with hΛ
  have h_cont_hyp_170 : ContinuousOn Λ U.Ω :=
    (continuousOn_const.smul (h_step_hyp_52656.sub h_step_hyp_23174.continuousOn)).add h_step_hyp_23174.continuousOn
  have support : ∀ h : X → ℂ, (∀ x ∉ U.Ω, h x = 0) → h ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 := by
    intro h hz coeff_ne_zero_of_val_lem
    obtain ⟨x, hx⟩ := Function.ne_iff.1 coeff_ne_zero_of_val_lem
    exact ⟨x, by_contra fun h_mem_hyp_2324 => hx (hz x h_mem_hyp_2324), hx⟩
  obtain ⟨x₂, hx₂, h_ne_hyp_64⟩ := support h₂ hh₂.2.1 h_eq_hyp_9002
  have dense := (deriv_sum_eq_of_analytic_lem.2.2.2.2.2.2.1 hU.2.isPreconnected h₁ hh₁.1 (support h₁ hh₁.2.1 h_eq_hyp_6080)).1 hx₂
  have sum_ne_zero_of_abs_lem : ∀ᶠ x in 𝓝[U.Ω] x₂, h₂ x ≠ 0 :=
    (deriv_sum_eq_of_analytic_lem.2.2.2.2.2.1 h₂ hh₂.1 x₂ hx₂).eventually_ne h_ne_hyp_64
  have : (𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂).NeBot := mem_closure_iff_nhdsWithin_neBot.1 dense
  have ev : ∀ᶠ x in 𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂, h₂ x ≠ 0 ∧ x ∈ {x ∈ U.Ω | h₁ x ≠ 0} :=
    (sum_ne_zero_of_abs_lem.filter_mono (nhdsWithin_mono _ fun x (hx : x ∈ {x ∈ U.Ω | h₁ x ≠ 0}) => hx.1)).and self_mem_nhdsWithin
  obtain ⟨x₀, h_step_hyp_61574, h_mem_hyp_560, h_step_hyp_13700⟩ := ev.exists
  have h_step_hyp_58364 : U.EffectiveForm Λ := by
    refine ⟨q * k₁ * k₂, by positivity, h₁ ^ (M * q * k₂) * h₂ ^ (M * k₁), ?_, ?_⟩
    · refine core_arithmetic_mem_lem_256 U (fun x hx => ?_) (matrix_linear_mem_of_exp_norm_lem U (matrix_linear_mem_lem_1418 U hh₁ _ (by positivity))
        (matrix_linear_mem_lem_1418 U hh₂ _ (by positivity)))
      simp only [hΛ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hP := h_ne_zero_hyp_1598 x
      have h_step_hyp_62604 : (q : ℝ) * (1 / q) = 1 := by field_simp
      have h_dvd_hyp_212 : (q : ℝ) = M * (e + 1) := by simp [hq]
      push_cast
      have key : ((q : ℝ) * k₁ * k₂) * (M * (κ x - IsSuppAbsLePred y x) + IsSuppAbsLePred y x) -
          ((M : ℝ) * q * k₂ * (k₁ * (κ x - IsSuppAbsLePred y x + 1 / q * U.α x)) + (M : ℝ) * k₁ * (k₂ * (e * IsSuppAbsLePred y x - U.α x))) =
          (k₁ : ℝ) * k₂ * M * IsSuppAbsLePred y x := by
        have : (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x := by
          rw [show (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x * (q * (1 / q)) by ring, h_step_hyp_62604,
            mul_one]
        linear_combination (-1 : ℝ) * this + (k₁ : ℝ) * k₂ * IsSuppAbsLePred y x * h_dvd_hyp_212
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k₁ : (0:ℝ) ≤ k₁) (Nat.cast_nonneg k₂)) (Nat.cast_nonneg M)) hP]
    · intro h0
      have := congrFun h0 x₀
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this
      exact mul_ne_zero (pow_ne_zero _ h_step_hyp_13700) (pow_ne_zero _ h_step_hyp_61574) this
  obtain ⟨g, hg, hg0⟩ := adjoint n d X U y b Λ hU hy hb h_cont_hyp_170 h_step_hyp_58364
  have supp_coeff_le_of_mvpoly_poly_lem_80 : U.matrix_linear_eventually_lem_2 (U.polynomial_rings_mem_lem_2 y κ (0, -(j : ℤ), (M : ℤ))) ⊆ U.core_arithmetic_eq_lem_244 (κ + U.polynomial_rings_mem_lem_2 y κ (0, -(j : ℤ), (M : ℤ))) :=
    hκ.bounded (0, -(j : ℤ), (M : ℤ)) X id 1 (matrix_linear_eq_lem_8074 U) (core_arithmetic_eq_of_cont_lem_8 hy.1)
  have e₁ : Λ + (n + 1 : ℝ) • IsSuppAbsLePred y = U.polynomial_rings_mem_lem_2 y κ (0, -(j : ℤ), (M : ℤ)) := by
    funext x
    simp only [hΛ, hM, MatrixLinearNs626.polynomial_rings_mem_lem_2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have e₂ : κ + U.polynomial_rings_mem_lem_2 y κ (0, -(j : ℤ), (M : ℤ)) = (j + n + 3 : ℝ) • κ - (j : ℝ) • IsSuppAbsLePred y := by
    funext x
    simp only [hM, MatrixLinearNs626.polynomial_rings_mem_lem_2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [e₁] at hg
  exact ⟨g, e₂ ▸ supp_coeff_le_of_mvpoly_poly_lem_80 hg, hg0⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs966
