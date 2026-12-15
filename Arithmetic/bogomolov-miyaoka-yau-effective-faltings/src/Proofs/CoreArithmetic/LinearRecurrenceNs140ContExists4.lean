import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

open Set

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140

variable {B : Type} [TopologicalSpace B] (A : TowerConstants B)

private theorem cont_exists_lem_4 : IsCoveringMap A.π :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr A.principal.covering

private theorem cont_eq_lem_208 {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {f : Y → B} (hf : Continuous f) (y₀ : Y) (z₀ : A.Z)
    (h : A.π z₀ = f y₀) : ∃ F : Y → A.Z, Continuous F ∧ (∀ y, A.π (F y) = f y) ∧ F y₀ = z₀ := by
  obtain ⟨F, ⟨h0, hF⟩, -⟩ :=
    (cont_exists_lem_4 A).existsUnique_continuousMap_lifts ⟨f, hf⟩ y₀ z₀ h
  exact ⟨F, F.continuous, fun y => congrFun hF y, h0⟩

private theorem core_arithmetic_eq_of_cont_lem_26 {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    {F₁ F₂ : Y → A.Z} (h₁ : Continuous F₁) (h₂ : Continuous F₂) (h : ∀ y, A.π (F₁ y) = A.π (F₂ y))
    (y₀ : Y) (h₀ : F₁ y₀ = F₂ y₀) : F₁ = F₂ :=
  (cont_exists_lem_4 A).eq_of_comp_eq h₁ h₂ (funext h) y₀ h₀

private theorem core_arithmetic_prop_of_cont_lem_4 (g : A.G) {x : ℝ → B} (hx : Continuous x) {γ : ℝ → A.Z}
    (hγ : ContinuousOn γ (Icc 0 (2 * Real.pi))) (hπ : ∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = x θ)
    (hg : γ (2 * Real.pi) = g • γ 0) : IsContExistsPred A x g := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  have h2 : 2 * Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  obtain ⟨F, hF, h_step_hyp_36578, hF0⟩ := cont_eq_lem_208 A hx 0 (γ 0) (hπ 0 h0)
  have heq : EqOn F γ (Icc 0 (2 * Real.pi)) :=
    (cont_exists_lem_4 A).eqOn_of_comp_eqOn isPreconnected_Icc hF.continuousOn hγ
      (fun θ hθ => by simp only [Function.comp_apply, h_step_hyp_36578, hπ θ hθ]) h0 hF0
  exact ⟨F, hF, h_step_hyp_36578, by rw [heq h2, hg, hF0]⟩

private theorem core_arithmetic_eq_lem_2086 (g : A.G) {x : ℝ → B} (hper : Function.Periodic x (2 * Real.pi))
    (hl : IsContExistsPred A x g) (ω : ℝ) (n : ℕ) : IsContExistsPred A (fun θ => x (ω + n * θ)) (g ^ n) := by
  obtain ⟨γ, hγ, hπ, hg⟩ := hl
  have hshift : (fun θ => γ (θ + 2 * Real.pi)) = fun θ => g • γ θ := by
    refine core_arithmetic_eq_of_cont_lem_26 A (hγ.comp (continuous_id.add continuous_const)) ((A.principal.cont g).comp hγ)
      (fun θ => ?_) 0 (by simpa using hg)
    simp only [A.principal.inv, hπ, hper θ]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (m : ℕ) (θ : ℝ), γ (θ + m * (2 * Real.pi)) = g ^ m • γ θ := by
    intro m
    induction m with
    | zero => intro θ; simp
    | succ m ih =>
      intro θ
      have := congrFun hshift (θ + m * (2 * Real.pi))
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, this, ih, pow_succ', mul_smul]
  refine ⟨fun θ => γ (ω + n * θ), hγ.comp (continuous_const.add (continuous_const.mul continuous_id)),
    fun θ => hπ _, ?_⟩
  simp only [mul_zero, add_zero]
  rw [← deriv_coeff_nat_deg_le_lem_6 n ω]

private theorem core_arithmetic_eq_of_cont_lem_20 (g : A.G) {x : ℝ × ℝ → B} (hx : Continuous x)
    (h_mem_hyp_1056 : ∀ t, x (2 * Real.pi, t) = x (0, t)) (hl : IsContExistsPred A (fun θ => x (θ, 0)) g) :
    IsContExistsPred A (fun θ => x (θ, 1)) g := by
  obtain ⟨γ, hγ, hπ, hg⟩ := hl
  obtain ⟨F, hF, h_step_hyp_36578, hF0⟩ := cont_eq_lem_208 A hx (0, 0) (γ 0) (hπ 0)
  have h_eq_hyp_8032 : (fun θ => F (θ, 0)) = γ :=
    core_arithmetic_eq_of_cont_lem_26 A (hF.comp (Continuous.prodMk_left 0)) hγ (fun θ => by rw [h_step_hyp_36578, hπ]) 0 hF0
  have h_step_hyp_57970 : (fun t => F (2 * Real.pi, t)) = fun t => g • F (0, t) := by
    refine core_arithmetic_eq_of_cont_lem_26 A (hF.comp (Continuous.prodMk_right _))
      ((A.principal.cont g).comp (hF.comp (Continuous.prodMk_right _))) (fun t => ?_) 0 ?_
    · simp only [A.principal.inv, h_step_hyp_36578, h_mem_hyp_1056]
    · rw [congrFun h_eq_hyp_8032 (2 * Real.pi), hg, hF0]
  exact ⟨fun θ => F (θ, 1), hF.comp (Continuous.prodMk_left 1), fun θ => h_step_hyp_36578 _,
    congrFun h_step_hyp_57970 1⟩

theorem core_arithmetic_eq_lem_21710 : ContStruct6 := by
  intro B _ A g
  refine ⟨fun x hx => ⟨fun γ hγ hπ hg => core_arithmetic_prop_of_cont_lem_4 A g hx hγ hπ hg,
    fun hper hl ω n => core_arithmetic_eq_lem_2086 A g hper hl ω n⟩,
    fun x hx h_mem_hyp_1056 hl => core_arithmetic_eq_of_cont_lem_20 A g hx h_mem_hyp_1056 hl⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
