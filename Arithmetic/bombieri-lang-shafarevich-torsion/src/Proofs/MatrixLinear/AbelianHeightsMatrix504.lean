module
public import Proofs.MatrixLinear.CoreArithmeticNs3868MatrixDetProd
public import Proofs.MatrixLinear.AbelianHeightsMatrixExistsPred124

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private def matrixDef_504 (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ)
    (k : ℕ) : ((Fin g → ℂ) → ℂ) →ₗ[ℂ] ((Fin g → ℂ) → ℂ) where
  toFun f z := exp (k * q z) * f (A *ᵥ z + ε)
  map_add' f h := by
    funext z
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma matrix_linear_eq_of_matrix_lem_590 (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ)
    (q : (Fin g → ℂ) → ℂ) (a b : ℕ) (f h : (Fin g → ℂ) → ℂ) :
    matrixDef_504 A ε q (a + b) (f * h) = matrixDef_504 A ε q a f * matrixDef_504 A ε q b h := by
  funext z
  simp only [matrixDef_504, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Nat.cast_add, add_mul,
    Complex.exp_add]
  ring

private lemma matrix_linear_eq_of_matrix_det_lem_126 (A : Matrix (Fin g) (Fin g) ℂ) (hA : IsUnit A.det)
    (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ) (k : ℕ) (F : (Fin g → ℂ) → ℂ) :
    matrixDef_504 A ε q k
      (fun w => exp (-(k * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))) = F := by
  funext z
  have hz : A⁻¹ *ᵥ (A *ᵥ z + ε - ε) = z := by
    rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  simp only [matrixDef_504, LinearMap.coe_mk, AddHom.coe_mk, hz, ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem matrix_linear_eq_lem_7032 : CoreArithmeticNs3868.IsMatrixLinearEqPred970 := by
  intro c₀ L h_step_hyp_19088 h_step_hyp_24732 h_step_hyp_38192 h_step_hyp_54214 g
  obtain ⟨hc, h_step_hyp_26672⟩ := h_step_hyp_24732 g
  have hN := h_step_hyp_38192 g _ hc
  beta_reduce
  generalize L g (c₀ g) = N₀ at hN ⊢
  generalize c₀ g = c at hc h_step_hyp_26672 hN
  intro a b ha hb τ hτ F hF
  have ha0 : 0 < a := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right ha)
  have polynomial_rings_eq_lem_496 : 0 < b := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hb)
  obtain ⟨γ, hγ, h_step_hyp_59380⟩ := h_step_hyp_26672 τ hτ
  have h_step_hyp_17702 : Siegel (matrixMatrixDef_50 γ τ) := (h_step_hyp_19088 g γ hγ τ hτ).2.1
  obtain ⟨A, ε, q, hA, hT⟩ := h_step_hyp_54214 g γ hγ τ hτ
  set T := matrixDef_504 A ε q
  set F' : (Fin g → ℂ) → ℂ :=
    fun w => exp (-(((a + b : ℕ) : ℂ) * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))
  have h_step_hyp_59612 : T (a + b) F' = F := matrix_linear_eq_of_matrix_det_lem_126 A hA ε q (a + b) F
  have hF' : IsDiffSubmoduleMatrixEqPred (a + b) (matrixMatrixDef_50 γ τ) F' := by
    refine (hT (a + b) (Nat.add_pos_left ha0 b) F').2 ?_
    have : (fun z => exp (((a + b : ℕ) : ℂ) * q z) * F' (A *ᵥ z + ε)) = T (a + b) F' := rfl
    rw [this, h_step_hyp_59612]
    exact hF
  have hmem : F' ∈ IsSubmoduleMatrixAbsExistsPred6 a b (matrixMatrixDef_50 γ τ) :=
    hN a b (le_of_max_le_left ha) (le_of_max_le_left hb) _ h_step_hyp_17702 h_step_hyp_59380 F' hF'
  have hle : IsSubmoduleMatrixAbsExistsPred6 a b (matrixMatrixDef_50 γ τ) ≤
      (IsSubmoduleMatrixAbsExistsPred6 a b τ).comap (T (a + b)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, h, hf, hh, rfl⟩
    refine Submodule.subset_span ⟨T a f, T b h, (hT a ha0 f).1 hf, (hT b polynomial_rings_eq_lem_496 h).1 hh, ?_⟩
    exact matrix_linear_eq_of_matrix_lem_590 A ε q a b f h
  have := hle hmem
  rwa [Submodule.mem_comap, h_step_hyp_59612] at this

end Arithmetic2.AbelianHeights
