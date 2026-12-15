import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearIff
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372AlgebraMatrixLinearEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix

private lemma diff_prod_mem_lem_4 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (x : E) (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma diff_det_eq_of_matrix_lem_8 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) :
    DifferentiableAt ℂ (fun w => (F w).det) x := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (differentiableAt_const _).mul
    (diff_prod_mem_lem_4 _ (fun i w => F w (σ i) i) x fun i _ => hF _ _)

private lemma diff_eq_of_matrix_lem_18 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine diff_det_eq_of_matrix_lem_8 (fun w => (F w).updateRow j (Pi.single i 1)) x fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hF a b

private lemma diff_eq_of_matrix_lem_12 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (diff_det_eq_of_matrix_lem_6 : (F x).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((diff_det_eq_of_matrix_lem_8 F x hF).inv diff_det_eq_of_matrix_lem_6).mul (diff_eq_of_matrix_lem_18 F x hF i j)

theorem matrix_linear_eq_lem_1338 : MatrixLinearNs2338 := by
  intro g 𝔩 τ₀ hN
  have h₀ : τ₀ ∈ absDef_314 g := hN.1
  obtain ⟨matrix_linear_eq_lem_10524, h_step_hyp_2388, h_step_hyp_28598, hconv, ⟨O, hO, hdisc⟩, h_card_exists_hyp, -⟩ := matrix_linear_eq_lem_1422 g τ₀ h₀
  obtain ⟨-, -, -, h7⟩ := core_arithmetic_eq_lem_2146 g τ₀ h₀
  obtain ⟨polynomial_rings_eq_lem_5442, -, hrank, -⟩ := h7 𝔩 hN
  let b : Module.Basis (Fin (finrankDef_12 𝔩 τ₀)) ℂ (slice 𝔩 τ₀) := Module.finBasisOfFinrankEq ℂ _ hrank
  let E : (Fin (finrankDef_12 𝔩 τ₀) → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let E' : (Fin (finrankDef_12 𝔩 τ₀) → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ E)
  have h_exp_le_hyp_114 : ∀ w, E' w = E w := fun w => rfl
  have h_mem_hyp_2436 : ∀ w, E w ∈ slice 𝔩 τ₀ := fun w => (b.equivFun.symm w).2
  have h_inj_hyp_298 : Function.Injective E := Subtype.val_injective.comp b.equivFun.symm.injective
  have h_cont_hyp_264 : Continuous E := E'.continuous
  have h_step_hyp_59562 : ∀ w, (E w).IsSymm := fun w => ((polynomial_rings_eq_lem_5442 _).1 (h_mem_hyp_2436 w)).1
  have h_tot_deg_le_hyp_34 : ∀ w (i j : Fin g), DifferentiableAt ℂ (fun w => E w i j) w := fun w i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 E'.differentiableAt i) j
  have hD : E ⁻¹' matrix_linear_eq_lem_10600 τ₀ = E ⁻¹' O := by
    ext w
    simp [hdisc, h_step_hyp_59562 w]
  have h_step_hyp_48892 : IsOpen (E ⁻¹' matrix_linear_eq_lem_10600 τ₀) := hD ▸ h_cont_hyp_264.isOpen_preimage _ hO
  have hD0 : (0 : Fin (finrankDef_12 𝔩 τ₀) → ℂ) ∈ E ⁻¹' matrix_linear_eq_lem_10600 τ₀ := by
    show E 0 ∈ matrix_linear_eq_lem_10600 τ₀
    rw [map_zero, ← h_step_hyp_28598]
    exact (matrix_linear_eq_lem_10524 τ₀ h₀).1
  have hdiff : ∀ w ∈ E ⁻¹' matrix_linear_eq_lem_10600 τ₀,
      DifferentiableAt ℂ (fun w (i j : Fin g) => matrixLinearDef_1386 τ₀ (E w) i j) w := by
    intro w hw
    rw [differentiableAt_pi]
    intro i
    rw [differentiableAt_pi]
    intro j
    simp only [matrixLinearDef_1386, Matrix.add_apply]
    exact (differentiableAt_const _).add (diff_eq_of_matrix_lem_12
      (fun w => (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + E w) w (fun a c => (differentiableAt_const _).add (h_tot_deg_le_hyp_34 w a c))
      (h_step_hyp_2388 (E w) hw).2.2 i j)
  have h_det_ne_zero_hyp_64 : (τ₀ - IsPolynomialRingsExistsPred102 τ₀).det ≠ 0 := by
    intro h
    have := (h_step_hyp_2388 (E 0) hD0).2.2
    rw [map_zero, add_zero, Matrix.det_nonsing_inv, h, Ring.inverse_zero] at this
    exact this rfl
  refine ⟨E ⁻¹' matrix_linear_eq_lem_10600 τ₀, fun w => matrixLinearDef_1386 τ₀ (E w),
    ⟨h_step_hyp_48892, hconv.linear_preimage (E.restrictScalars ℝ), hD0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show matrixLinearDef_1386 τ₀ (E 0) = τ₀
    rw [map_zero, ← h_step_hyp_28598]
    exact (matrix_linear_eq_lem_10524 τ₀ h₀).2
  · exact fun w hw => (hdiff w hw).differentiableWithinAt
  · ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hu := h_step_hyp_2388 (E w) hw
      exact (matrix_linear_mem_lem_936 g 𝔩 τ₀ hN _ hu.1).2 (by rw [hu.2.1]; exact h_mem_hyp_2436 w)
    · intro hτ
      have h_mem_hyp_4058 : τ ∈ absDef_314 g := hτ.1
      have h_eq_hyp_4664 := (matrix_linear_mem_lem_936 g 𝔩 τ₀ hN τ h_mem_hyp_4058).1 hτ
      have hE : E (b.equivFun ⟨co τ₀ τ, h_eq_hyp_4664⟩) = co τ₀ τ := by simp [E]
      refine ⟨b.equivFun ⟨co τ₀ τ, h_eq_hyp_4664⟩, ?_, ?_⟩
      · show E _ ∈ matrix_linear_eq_lem_10600 τ₀
        rw [hE]
        exact (matrix_linear_eq_lem_10524 τ h_mem_hyp_4058).1
      · show matrixLinearDef_1386 τ₀ (E _) = τ
        rw [hE]
        exact (matrix_linear_eq_lem_10524 τ h_mem_hyp_4058).2
  · obtain ⟨F, hF⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h_inj_hyp_298)
    refine ⟨fun τ => F (co τ₀ τ), (LinearMap.continuous_of_finiteDimensional F).comp_continuousOn h_card_exists_hyp,
      fun w hw => ?_⟩
    show F (co τ₀ (matrixLinearDef_1386 τ₀ (E w))) = w
    rw [(h_step_hyp_2388 (E w) hw).2.1]
    exact LinearMap.congr_fun hF w
  · let ψ : (Fin g → Fin g → ℂ) → (Fin g → Fin g → ℂ) := fun X i j =>
      ((Matrix.of X - IsPolynomialRingsExistsPred102 τ₀)⁻¹ - (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹) i j
    have h_step_hyp_7622 : (fun (i j : Fin g) => matrixLinearDef_1386 τ₀ (E 0) i j) = τ₀ := by
      rw [map_zero, ← h_step_hyp_28598, (matrix_linear_eq_lem_10524 τ₀ h₀).2]
    have h_diff_on_diff_hyp_28 : DifferentiableAt ℂ ψ (fun (i j : Fin g) => matrixLinearDef_1386 τ₀ (E 0) i j) := by
      rw [differentiableAt_pi]
      intro i
      rw [differentiableAt_pi]
      intro j
      simp only [ψ, Matrix.sub_apply]
      refine DifferentiableAt.sub ?_ (differentiableAt_const _)
      refine diff_eq_of_matrix_lem_12 (fun X => Matrix.of X - IsPolynomialRingsExistsPred102 τ₀) _ (fun a c => ?_) ?_ i j
      · simp only [Matrix.sub_apply, Matrix.of_apply]
        exact DifferentiableAt.sub (by fun_prop) (differentiableAt_const _)
      · rw [h_step_hyp_7622]
        exact h_det_ne_zero_hyp_64
    have hcomp : ψ ∘ (fun w (i j : Fin g) => matrixLinearDef_1386 τ₀ (E w) i j) =ᶠ[nhds 0] E' := by
      filter_upwards [h_step_hyp_48892.mem_nhds hD0] with w hw
      show (co τ₀ (matrixLinearDef_1386 τ₀ (E w)) : Fin g → Fin g → ℂ) = E w
      rw [(h_step_hyp_2388 (E w) hw).2.1]
    have key : (fderiv ℂ ψ (fun (i j : Fin g) => matrixLinearDef_1386 τ₀ (E 0) i j)).comp
        (fderiv ℂ (fun w (i j : Fin g) => matrixLinearDef_1386 τ₀ (E w) i j) 0) = E' := by
      rw [← fderiv_comp 0 h_diff_on_diff_hyp_28 (hdiff 0 hD0), hcomp.fderiv_eq, E'.fderiv]
    intro v v' h
    have := congrArg (fderiv ℂ ψ (fun (i j : Fin g) => matrixLinearDef_1386 τ₀ (E 0) i j)) h
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, key] at this
    exact h_inj_hyp_298 this

end MatrixLinearNs2372
