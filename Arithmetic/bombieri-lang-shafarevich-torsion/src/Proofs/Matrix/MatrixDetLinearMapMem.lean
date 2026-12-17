import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix3
import Proofs.Convex.ConvexMatrixDetIff
import Proofs.General.AuxLemmas228
import Proofs.Polynomial.PolyMatrixDetEq9
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix

private lemma complex_deriv_mem_of_norm_lem {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (x : E) (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma det_complex_of_matrix_lem_11 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) :
    DifferentiableAt ℂ (fun w => (F w).det) x := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (differentiableAt_const _).mul
    (complex_deriv_mem_of_norm_lem _ (fun i w => F w (σ i) i) x fun i _ => hF _ _)

private lemma matrix_complex_of_norm_lem_2 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine det_complex_of_matrix_lem_11 (fun w => (F w).updateRow j (Pi.single i 1)) x fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hF a b

private lemma complex_deriv_of_matrix_lem_13 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (aux_sym_6395 : (F x).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((det_complex_of_matrix_lem_11 F x hF).inv aux_sym_6395).mul (matrix_complex_of_norm_lem_2 F x hF i j)

theorem aux_lem_3222 : aux_sym_8971 := by
  intro g 𝔩 τ₀ hN
  have h₀ : τ₀ ∈ aux_sym_5808 g := hN.1
  obtain ⟨aux_sym_8282, h_step_2046, h_step_25274, hconv, ⟨O, hO, hdisc⟩, h_step_45800, -⟩ := aux_lem_3374 g τ₀ h₀
  obtain ⟨-, -, -, h7⟩ := aux_lem_2932 g τ₀ h₀
  obtain ⟨aux_sym_8119, -, hrank, -⟩ := h7 𝔩 hN
  let b : Module.Basis (Fin (aux_sym_5355 𝔩 τ₀)) ℂ (slice 𝔩 τ₀) := Module.finBasisOfFinrankEq ℂ _ hrank
  let E : (Fin (aux_sym_5355 𝔩 τ₀) → ℂ) →ₗ[ℂ] aux_sym_3628 g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let E' : (Fin (aux_sym_5355 𝔩 τ₀) → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ E)
  have h_step_42058 : ∀ w, E' w = E w := fun w => rfl
  have h_step_31513 : ∀ w, E w ∈ slice 𝔩 τ₀ := fun w => (b.equivFun.symm w).2
  have h_step_47908 : Function.Injective E := Subtype.val_injective.comp b.equivFun.symm.injective
  have h_step_54014 : Continuous E := E'.continuous
  have h_step_52713 : ∀ w, (E w).IsSymm := fun w => ((aux_sym_8119 _).1 (h_step_31513 w)).1
  have h_step_24047 : ∀ w (i j : Fin g), DifferentiableAt ℂ (fun w => E w i j) w := fun w i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 E'.differentiableAt i) j
  have hD : E ⁻¹' aux_sym_8326 τ₀ = E ⁻¹' O := by
    ext w
    simp [hdisc, h_step_52713 w]
  have h_step_43265 : IsOpen (E ⁻¹' aux_sym_8326 τ₀) := hD ▸ h_step_54014.isOpen_preimage _ hO
  have hD0 : (0 : Fin (aux_sym_5355 𝔩 τ₀) → ℂ) ∈ E ⁻¹' aux_sym_8326 τ₀ := by
    show E 0 ∈ aux_sym_8326 τ₀
    rw [map_zero, ← h_step_25274]
    exact (aux_sym_8282 τ₀ h₀).1
  have hdiff : ∀ w ∈ E ⁻¹' aux_sym_8326 τ₀,
      DifferentiableAt ℂ (fun w (i j : Fin g) => auxDef_12087 τ₀ (E w) i j) w := by
    intro w hw
    rw [differentiableAt_pi]
    intro i
    rw [differentiableAt_pi]
    intro j
    simp only [auxDef_12087, Matrix.add_apply]
    exact (differentiableAt_const _).add (complex_deriv_of_matrix_lem_13
      (fun w => (τ₀ - aux_sym_2528 τ₀)⁻¹ + E w) w (fun a c => (differentiableAt_const _).add (h_step_24047 w a c))
      (h_step_2046 (E w) hw).2.2 i j)
  have h_step_53626 : (τ₀ - aux_sym_2528 τ₀).det ≠ 0 := by
    intro h
    have := (h_step_2046 (E 0) hD0).2.2
    rw [map_zero, add_zero, Matrix.det_nonsing_inv, h, Ring.inverse_zero] at this
    exact this rfl
  refine ⟨E ⁻¹' aux_sym_8326 τ₀, fun w => auxDef_12087 τ₀ (E w),
    ⟨h_step_43265, hconv.linear_preimage (E.restrictScalars ℝ), hD0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show auxDef_12087 τ₀ (E 0) = τ₀
    rw [map_zero, ← h_step_25274]
    exact (aux_sym_8282 τ₀ h₀).2
  · exact fun w hw => (hdiff w hw).differentiableWithinAt
  · ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hu := h_step_2046 (E w) hw
      exact (aux_lem_11274 g 𝔩 τ₀ hN _ hu.1).2 (by rw [hu.2.1]; exact h_step_31513 w)
    · intro hτ
      have h_step_52148 : τ ∈ aux_sym_5808 g := hτ.1
      have h_step_26995 := (aux_lem_11274 g 𝔩 τ₀ hN τ h_step_52148).1 hτ
      have hE : E (b.equivFun ⟨co τ₀ τ, h_step_26995⟩) = co τ₀ τ := by simp [E]
      refine ⟨b.equivFun ⟨co τ₀ τ, h_step_26995⟩, ?_, ?_⟩
      · show E _ ∈ aux_sym_8326 τ₀
        rw [hE]
        exact (aux_sym_8282 τ h_step_52148).1
      · show auxDef_12087 τ₀ (E _) = τ
        rw [hE]
        exact (aux_sym_8282 τ h_step_52148).2
  · obtain ⟨F, hF⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h_step_47908)
    refine ⟨fun τ => F (co τ₀ τ), (LinearMap.continuous_of_finiteDimensional F).comp_continuousOn h_step_45800,
      fun w hw => ?_⟩
    show F (co τ₀ (auxDef_12087 τ₀ (E w))) = w
    rw [(h_step_2046 (E w) hw).2.1]
    exact LinearMap.congr_fun hF w
  · let ψ : (Fin g → Fin g → ℂ) → (Fin g → Fin g → ℂ) := fun X i j =>
      ((Matrix.of X - aux_sym_2528 τ₀)⁻¹ - (τ₀ - aux_sym_2528 τ₀)⁻¹) i j
    have h_step_6692 : (fun (i j : Fin g) => auxDef_12087 τ₀ (E 0) i j) = τ₀ := by
      rw [map_zero, ← h_step_25274, (aux_sym_8282 τ₀ h₀).2]
    have h_step_32322 : DifferentiableAt ℂ ψ (fun (i j : Fin g) => auxDef_12087 τ₀ (E 0) i j) := by
      rw [differentiableAt_pi]
      intro i
      rw [differentiableAt_pi]
      intro j
      simp only [ψ, Matrix.sub_apply]
      refine DifferentiableAt.sub ?_ (differentiableAt_const _)
      refine complex_deriv_of_matrix_lem_13 (fun X => Matrix.of X - aux_sym_2528 τ₀) _ (fun a c => ?_) ?_ i j
      · simp only [Matrix.sub_apply, Matrix.of_apply]
        exact DifferentiableAt.sub (by fun_prop) (differentiableAt_const _)
      · rw [h_step_6692]
        exact h_step_53626
    have hcomp : ψ ∘ (fun w (i j : Fin g) => auxDef_12087 τ₀ (E w) i j) =ᶠ[nhds 0] E' := by
      filter_upwards [h_step_43265.mem_nhds hD0] with w hw
      show (co τ₀ (auxDef_12087 τ₀ (E w)) : Fin g → Fin g → ℂ) = E w
      rw [(h_step_2046 (E w) hw).2.1]
    have key : (fderiv ℂ ψ (fun (i j : Fin g) => auxDef_12087 τ₀ (E 0) i j)).comp
        (fderiv ℂ (fun w (i j : Fin g) => auxDef_12087 τ₀ (E w) i j) 0) = E' := by
      rw [← fderiv_comp 0 h_step_32322 (hdiff 0 hD0), hcomp.fderiv_eq, E'.fderiv]
    intro v v' h
    have := congrArg (fderiv ℂ ψ (fun (i j : Fin g) => auxDef_12087 τ₀ (E 0) i j)) h
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, key] at this
    exact h_step_47908 this

end aux_sym_9078
