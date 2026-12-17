module
public import Proofs.Measure.MeasurableMeasureIntegral17

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private theorem eval_iff_of_mvpoly_lem_6 {g : ℕ} {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (aux_sym_10374 g M) L) :
    P ∈ mvpolyMatrixIdealDef_10 L i τ M ↔ ∀ z, eval₂ i (fun c => aux_sym_3667 M τ z c) P = 0 := by
  unfold mvpolyMatrixIdealDef_10
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => aux_sym_3667 M τ z c) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := by
    ext a; rfl
  rw [hc] at h
  simp only [coe_eval₂Hom, Pi.zero_apply]
  exact iff_of_eq (congrArg (fun x => x = 0) h)

private theorem aeval_eval_of_mvpoly_lem_11 {g M : ℕ} (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (P : MvPolynomial (aux_sym_10374 g M) ℂ)
    (v : aux_sym_10374 g M → ℂ) :
    eval v (aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval (fun c' => (ε (σ.symm c'))⁻¹ * v (σ.symm c')) P := by
  rw [aeval_def, algebraMap_eq]
  show eval v (eval₂ C _ P) = _
  rw [show eval v (eval₂ C (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval₂ ((eval v).comp C) ((eval v) ∘ fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P from
    MvPolynomial.eval₂_comp_left _ _ _ _]
  have hc : (eval v).comp C = RingHom.id ℂ := by ext a; simp
  rw [hc]
  congr 1
  funext c'
  simp

theorem aux_lem_19369 : mvpolyMatrixRingHomDef_20 := by
  intro g M L _ i s φ τ τ' σ ε hε h_step_5317 h_step_45035 hiff hclosed F _ _ ρ hcone p hp aux_sym_5181
  set p' : aux_sym_10374 g M → ℂ := fun c' => p (σ.symm c') / ε (σ.symm c') with h_step_34005
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    funext c
    have := congrFun h0 (σ c)
    simp only [h_step_34005, Equiv.symm_apply_apply, Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hε c)
  have h_step_22458 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext h_step_5317
  have h_step_3455 : ∀ P ∈ mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ' M, eval p' P = 0 := by
    intro P hP
    rw [eval_iff_of_mvpoly_lem_6] at hP
    set P₁ := aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P with hP₁
    have h_step_15833 : ∀ z, eval (matrixComplexDef_204 M τ' σ ε z) P₁ = 0 := by
      intro z
      rw [hP₁, aeval_eval_of_mvpoly_lem_11]
      have aux_sym_6589 : (fun c' => (ε (σ.symm c'))⁻¹ * matrixComplexDef_204 M τ' σ ε z (σ.symm c')) =
          fun c' => aux_sym_3667 M τ' z c' := by
        funext c'
        simp only [matrixComplexDef_204, Equiv.apply_symm_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (hε _), one_mul]
      rw [aux_sym_6589]
      exact hP z
    have h_step_4670 : eval p P₁ = eval p' P := by
      rw [hP₁, aeval_eval_of_mvpoly_lem_11]
      have aux_sym_6589 : (fun c' => (ε (σ.symm c'))⁻¹ * p (σ.symm c')) = p' := by
        funext c'
        simp only [h_step_34005, div_eq_mul_inv, mul_comm]
      rw [aux_sym_6589]
    set P₂ := P₁.map (φ.symm : ℂ →+* ℂ) with hP₂
    have h_step_30185 : P₂.map (φ : ℂ →+* ℂ) = P₁ := by
      rw [hP₂, MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
        ext x; simp
      rw [this, map_id]
    have h_step_4061 : P₂ ∈ mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M := by
      rw [eval_iff_of_mvpoly_lem_6]
      have := (hiff P₂).mpr (by rw [h_step_30185]; exact h_step_15833)
      intro z
      exact this z
    rw [← h_step_45035] at h_step_4061
    have h_step_11762 : P₁ ∈ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (mvpolyMatrixIdealDef_10 L i τ M)) := by
      rw [← h_step_30185]
      exact Ideal.mem_map_of_mem _ h_step_4061
    have hle : Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (mvpolyMatrixIdealDef_10 L i τ M)) ≤
          RingHom.ker (eval p) := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro Q hQ
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [MvPolynomial.map_map, h_step_22458, eval_map]
      exact aux_sym_5181 Q (hcone ▸ hQ)
    have := hle h_step_11762
    rw [RingHom.mem_ker, h_step_4670] at this
    exact this
  obtain ⟨z, κ, hκ, hz⟩ := hclosed p' hp' h_step_3455
  refine ⟨z, κ, hκ, ?_⟩
  funext c
  have h := hz (σ c)
  simp only [h_step_34005, Equiv.symm_apply_apply] at h
  rw [div_eq_iff (hε c)] at h
  simp only [Pi.smul_apply, smul_eq_mul, matrixComplexDef_204]
  rw [h]
  ring

end aux_sym_5167.aux_sym_6953
