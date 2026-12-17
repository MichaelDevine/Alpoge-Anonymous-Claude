import Mathlib
import Proofs.Matrix.MatrixDetLinIndep4
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex

variable {g : ℕ}

private lemma aux_lt_lem_624 {ι : Type} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : ι → ℤ, ∀ i, y i = (z i : ℚ) / N := by
  have hp : 0 < ∏ j, (y j).den := Finset.prod_pos fun j _ => (y j).den_pos
  refine ⟨∏ j, (y j).den, hp, fun i => (y i).num * ((∏ j, (y j).den) / (y i).den : ℕ), fun i => ?_⟩
  obtain ⟨k, hk⟩ : (y i).den ∣ ∏ j, (y j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [hk] at hp ⊢
  have aux_sym_6142 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hp)
  beta_reduce
  rw [Nat.mul_div_cancel_left k (y i).den_pos]
  push_cast
  rw [mul_div_mul_right _ _ aux_sym_6142, Rat.num_div_den]

private lemma complex_ne_zero_lem_50 (aux_sym_7594 : ringHomComplexDef_24) (aux_sym_5755 : matrixComplexAnalyticDef_3) (γ : aux_sym_5458 g) (hγ : AuxNs1940 4 γ.1 1) (τ : aux_sym_3628 g)
    (hτ : τ ∈ aux_sym_5808 g) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : aux_sym_8611 g → ℚ,
      auxDef_12410 τ (fun i => (y i : ℂ)) = κ * auxDef_12410 (aux_sym_47 γ.1 τ) (aux_sym_2041 ℂ γ *ᵥ fun i => (y i : ℂ)) := by
  obtain ⟨κ, hκ, aux_sym_1515⟩ := ((aux_sym_7594 g).2 γ τ hτ (Or.inl hγ)).val
  refine ⟨κ, hκ, fun y => ?_⟩
  obtain ⟨N, hN, z, hz⟩ := aux_lt_lem_624 y
  have h := aux_sym_1515 N (2 * N ^ 2) (by positivity) dvd_rfl z
  rw [RingEquiv.refl_apply, (aux_sym_5755 g).1, (aux_sym_5755 g).1] at h
  convert h using 3
  · simp [hz]
  · funext i
    simp [hz, aux_sym_2041, mulVec, dotProduct, Finset.sum_div, mul_div_assoc, add_div]

private lemma complex_analytic_lem_89 (aux_sym_5755 : matrixComplexAnalyticDef_3) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) (y : aux_sym_8611 g → ℂ) :
    AnalyticAt ℂ (auxDef_12410 (sym v)) y :=
  ((aux_sym_5755 g).2 v aux_sym_6589 y).1.comp (analyticAt_const.prod analyticAt_id)

private lemma matrix_complex_eq_lem_53 (γ : aux_sym_5458 g) :
    aux_sym_2041 ℂ γ * Matrix.J (Fin g) ℂ * (aux_sym_2041 ℂ γ)ᵀ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map] at h
  have aux_sym_5952 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite]
  rw [aux_sym_5952] at h
  exact h

private lemma complex_eq_lem_574 (aux_sym_5755 : matrixComplexAnalyticDef_3) (γ : aux_sym_5458 g) {v v' : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) (hv' : v' ∈ aux_sym_7103 g)
    (j : aux_sym_3628 g) (hP : aux_sym_2041 ℂ γ * fromRows (sym v) (1 : aux_sym_3628 g) = fromRows (sym v') (1 : aux_sym_3628 g) * j)
    (κ : ℂ) (h_step_7003 : ∀ y, auxDef_12410 (sym v) y = κ * auxDef_12410 (sym v') (aux_sym_2041 ℂ γ *ᵥ y)) (y : aux_sym_8611 g → ℂ) :
    j *ᵥ aux_sym_10000 (sym v) y = κ • aux_sym_10000 (sym v') (aux_sym_2041 ℂ γ *ᵥ y) := by
  set A := aux_sym_2041 ℂ γ with hA
  set aux_sym_1681 := Matrix.J (Fin g) ℂ with h_step_21458
  let L : (aux_sym_8611 g → ℂ) →L[ℂ] (aux_sym_8611 g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ y, L y = A *ᵥ y := fun y => rfl
  have hd' : HasFDerivAt (auxDef_12410 (sym v')) (fderiv ℂ (auxDef_12410 (sym v')) (L y)) (L y) :=
    (complex_analytic_lem_89 aux_sym_5755 hv' (L y)).differentiableAt.hasFDerivAt
  have aux_sym_2511 : ∀ η, fderiv ℂ (auxDef_12410 (sym v)) y η = κ * fderiv ℂ (auxDef_12410 (sym v')) (A *ᵥ y) (A *ᵥ η) := by
    intro η
    have h_step_55675 : auxDef_12410 (sym v) = fun y => κ * (auxDef_12410 (sym v') ∘ L) y := funext fun y => h_step_7003 y
    rw [h_step_55675, ((hd'.comp y L.hasFDerivAt).const_mul κ).fderiv]
    rfl
  set X := fromRows (sym v) (1 : aux_sym_3628 g) *ᵥ aux_sym_10000 (sym v) y + (auxDef_12410 (sym v) y / 2) • y with hX
  set X' := fromRows (sym v') (1 : aux_sym_3628 g) *ᵥ aux_sym_10000 (sym v') (A *ᵥ y) +
    (auxDef_12410 (sym v') (A *ᵥ y) / 2) • (A *ᵥ y) with hX'
  have hc : -(2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hJX : aux_sym_1681 *ᵥ X = κ • (Aᵀ *ᵥ (aux_sym_1681 *ᵥ X')) := by
    apply dotProduct_eq
    intro u
    have e := aux_sym_2511 u
    rw [((aux_sym_5755 g).2 v aux_sym_6589 y).2.2.1 u, ((aux_sym_5755 g).2 v' hv' (A *ᵥ y)).2.2.1 (A *ᵥ u)] at e
    have aux_sym_5336 : (aux_sym_1681 *ᵥ X) ⬝ᵥ u = u ⬝ᵥ (aux_sym_1681 *ᵥ X) := dotProduct_comm _ _
    have aux_sym_5555 : (κ • (Aᵀ *ᵥ (aux_sym_1681 *ᵥ X'))) ⬝ᵥ u = κ * ((A *ᵥ u) ⬝ᵥ (aux_sym_1681 *ᵥ X')) := by
      rw [dotProduct_comm, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose]
    rw [aux_sym_5336, aux_sym_5555]
    rw [← h_step_21458, ← hX, ← hX'] at e
    apply mul_left_cancel₀ hc
    rw [e]
    ring
  have h_step_34477 : A *ᵥ X = κ • X' := by
    have h := congrArg (fun Z => (A * aux_sym_1681) *ᵥ Z) hJX
    simp only [mulVec_mulVec, mulVec_smul] at h
    have m1 : A * aux_sym_1681 * aux_sym_1681 = -A := by rw [mul_assoc, h_step_21458, J_squared, mul_neg, mul_one]
    have aux_sym_1112 : A * aux_sym_1681 * (Aᵀ * aux_sym_1681) = -1 := by rw [← mul_assoc, hA, h_step_21458, matrix_complex_eq_lem_53, J_squared]
    rw [m1, aux_sym_1112, neg_mulVec, neg_mulVec, one_mulVec, smul_neg, neg_inj] at h
    exact h
  have h_step_5868 : fromRows (sym v') (1 : aux_sym_3628 g) *ᵥ (j *ᵥ aux_sym_10000 (sym v) y) =
      fromRows (sym v') (1 : aux_sym_3628 g) *ᵥ (κ • aux_sym_10000 (sym v') (A *ᵥ y)) := by
    rw [hX, hX', mulVec_add, mulVec_smul, smul_add, smul_smul, h_step_7003 y, mul_div_assoc] at h_step_34477
    rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, mulVec_smul]
    exact add_right_cancel h_step_34477
  funext i
  have := congrFun h_step_5868 (Sum.inr i)
  simpa [fromRows_mulVec] using this

theorem aux_lem_22762 : auxDef_12871 := by
  intro aux_sym_7594 aux_sym_4350 aux_sym_4079 aux_sym_5755 aux_sym_4388 g γ hγ v aux_sym_6589
  obtain ⟨hden, hv', hP, -⟩ := (aux_sym_4350 g).2.2.2 γ v aux_sym_6589
  have hτ' : sym (auxDef_2809 γ v) = aux_sym_47 γ.1 (sym v) := ((aux_sym_4079 g v).2 γ hden).2.1
  obtain ⟨κ, hκ, aux_sym_8683⟩ := complex_ne_zero_lem_50 aux_sym_7594 aux_sym_5755 γ hγ (sym v) aux_sym_6589
  rw [← hτ'] at aux_sym_8683
  let L : (aux_sym_8611 g → ℂ) →L[ℂ] (aux_sym_8611 g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (aux_sym_2041 ℂ γ))
  have hL : ∀ y, L y = aux_sym_2041 ℂ γ *ᵥ y := fun y => rfl
  have h_step_7003 : ∀ y, auxDef_12410 (sym v) y = κ * auxDef_12410 (sym (auxDef_2809 γ v)) (aux_sym_2041 ℂ γ *ᵥ y) := by
    have h0 := aux_sym_4388 (aux_sym_8611 g) (fun y => auxDef_12410 (sym v) y - κ * auxDef_12410 (sym (auxDef_2809 γ v)) (L y))
      (fun y _ => (complex_analytic_lem_89 aux_sym_5755 aux_sym_6589 y).sub
        (analyticAt_const.mul ((complex_analytic_lem_89 aux_sym_5755 hv' (L y)).comp (L.analyticAt y))))
      (fun y => by simp only [hL]; exact sub_eq_zero.mpr (aux_sym_8683 y))
    intro y
    simpa [hL, sub_eq_zero] using h0 y
  exact ⟨κ, hκ, fun y => ⟨h_step_7003 y, complex_eq_lem_574 aux_sym_5755 γ aux_sym_6589 hv' _ hP κ h_step_7003 y⟩⟩

end aux_sym_9078.aux_sym_5475
