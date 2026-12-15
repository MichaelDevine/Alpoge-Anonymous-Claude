module
public import Proofs.ConvexMeasure.AbelianHeightsMatrix904

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private theorem schemes_curves_iff_of_mvpoly_poly_lem_10 {g : ℕ} {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    P ∈ mvpolyPolyIdealDef_176 L i τ M ↔ ∀ z, eval₂ i (fun c => matrixDef_362 M τ z c) P = 0 := by
  unfold mvpolyPolyIdealDef_176
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => matrixDef_362 M τ z c) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := by
    ext a; rfl
  rw [hc] at h
  simp only [coe_eval₂Hom, Pi.zero_apply]
  exact iff_of_eq (congrArg (fun x => x = 0) h)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_786 {g M : ℕ} (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ)
    (v : CoreArithmeticNs3768 g M → ℂ) :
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

theorem polynomial_rings_eq_lem_4280 : IsMvpolyPolyMatrixIffPred10 := by
  intro g M L _ i s φ τ τ' σ ε hε h_eq_hyp_890 h_step_hyp_50860 hiff hclosed F _ _ ρ hcone p hp det_exists_lem_30
  set p' : CoreArithmeticNs3768 g M → ℂ := fun c' => p (σ.symm c') / ε (σ.symm c') with h_step_hyp_38516
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    funext c
    have := congrFun h0 (σ c)
    simp only [h_step_hyp_38516, Equiv.symm_apply_apply, Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hε c)
  have h_surj_hyp_32 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext h_eq_hyp_890
  have h_step_hyp_3924 : ∀ P ∈ mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ' M, eval p' P = 0 := by
    intro P hP
    rw [schemes_curves_iff_of_mvpoly_poly_lem_10] at hP
    set P₁ := aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P with hP₁
    have h_step_hyp_17924 : ∀ z, eval (matrixDef_904 M τ' σ ε z) P₁ = 0 := by
      intro z
      rw [hP₁, polynomial_rings_eq_of_mvpoly_poly_lem_786]
      have core_arithmetic_eq_lem_15176 : (fun c' => (ε (σ.symm c'))⁻¹ * matrixDef_904 M τ' σ ε z (σ.symm c')) =
          fun c' => matrixDef_362 M τ' z c' := by
        funext c'
        simp only [matrixDef_904, Equiv.apply_symm_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (hε _), one_mul]
      rw [core_arithmetic_eq_lem_15176]
      exact hP z
    have h_step_hyp_5314 : eval p P₁ = eval p' P := by
      rw [hP₁, polynomial_rings_eq_of_mvpoly_poly_lem_786]
      have core_arithmetic_eq_lem_15176 : (fun c' => (ε (σ.symm c'))⁻¹ * p (σ.symm c')) = p' := by
        funext c'
        simp only [h_step_hyp_38516, div_eq_mul_inv, mul_comm]
      rw [core_arithmetic_eq_lem_15176]
    set P₂ := P₁.map (φ.symm : ℂ →+* ℂ) with hP₂
    have h_step_hyp_34238 : P₂.map (φ : ℂ →+* ℂ) = P₁ := by
      rw [hP₂, MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
        ext x; simp
      rw [this, map_id]
    have h_mem_hyp_354 : P₂ ∈ mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M := by
      rw [schemes_curves_iff_of_mvpoly_poly_lem_10]
      have := (hiff P₂).mpr (by rw [h_step_hyp_34238]; exact h_step_hyp_17924)
      intro z
      exact this z
    rw [← h_step_hyp_50860] at h_mem_hyp_354
    have h_ideal_mem_hyp_18 : P₁ ∈ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (mvpolyPolyIdealDef_176 L i τ M)) := by
      rw [← h_step_hyp_34238]
      exact Ideal.mem_map_of_mem _ h_mem_hyp_354
    have hle : Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (mvpolyPolyIdealDef_176 L i τ M)) ≤
          RingHom.ker (eval p) := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro Q hQ
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [MvPolynomial.map_map, h_surj_hyp_32, eval_map]
      exact det_exists_lem_30 Q (hcone ▸ hQ)
    have := hle h_ideal_mem_hyp_18
    rw [RingHom.mem_ker, h_step_hyp_5314] at this
    exact this
  obtain ⟨z, κ, hκ, hz⟩ := hclosed p' hp' h_step_hyp_3924
  refine ⟨z, κ, hκ, ?_⟩
  funext c
  have h := hz (σ c)
  simp only [h_step_hyp_38516, Equiv.symm_apply_apply] at h
  rw [div_eq_iff (hε c)] at h
  simp only [Pi.smul_apply, smul_eq_mul, matrixDef_904]
  rw [h]
  ring

end Arithmetic2.AbelianHeights
