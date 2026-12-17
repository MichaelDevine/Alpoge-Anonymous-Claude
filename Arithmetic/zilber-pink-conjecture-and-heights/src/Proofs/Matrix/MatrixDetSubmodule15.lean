module
public import Proofs.MvPolynomial.MvpolyMatrixDet27
public import Proofs.MvPolynomial.MvpolyMatrixDet64

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private def matrixLinearMapRingHomDef_9 (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ)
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

private lemma eq_of_matrix_complex_lem_127 (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ)
    (q : (Fin g → ℂ) → ℂ) (a b : ℕ) (f h : (Fin g → ℂ) → ℂ) :
    matrixLinearMapRingHomDef_9 A ε q (a + b) (f * h) = matrixLinearMapRingHomDef_9 A ε q a f * matrixLinearMapRingHomDef_9 A ε q b h := by
  funext z
  simp only [matrixLinearMapRingHomDef_9, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Nat.cast_add, add_mul,
    Complex.exp_add]
  ring

private lemma exp_eq_of_matrix_det_lem (A : Matrix (Fin g) (Fin g) ℂ) (hA : IsUnit A.det)
    (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ) (k : ℕ) (F : (Fin g → ℂ) → ℂ) :
    matrixLinearMapRingHomDef_9 A ε q k
      (fun w => exp (-(k * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))) = F := by
  funext z
  have hz : A⁻¹ *ᵥ (A *ᵥ z + ε - ε) = z := by
    rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  simp only [matrixLinearMapRingHomDef_9, LinearMap.coe_mk, AddHom.coe_mk, hz, ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem aux_lem_16428 : AuxNs6654.auxDef_7065 := by
  intro c₀ L h_step_16885 h_step_21885 h_step_33728 h_step_47995 g
  obtain ⟨hc, h_step_23599⟩ := h_step_21885 g
  have hN := h_step_33728 g _ hc
  beta_reduce
  generalize L g (c₀ g) = N₀ at hN ⊢
  generalize c₀ g = c at hc h_step_23599 hN
  intro a b ha hb τ hτ F hF
  have ha0 : 0 < a := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right ha)
  have aux_sym_989 : 0 < b := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hb)
  obtain ⟨γ, hγ, h_step_52539⟩ := h_step_23599 τ hτ
  have h_step_15608 : AuxNs1421 (matrixComplexDef_22 γ τ) := (h_step_16885 g γ hγ τ hτ).2.1
  obtain ⟨A, ε, q, hA, hT⟩ := h_step_47995 g γ hγ τ hτ
  set T := matrixLinearMapRingHomDef_9 A ε q
  set F' : (Fin g → ℂ) → ℂ :=
    fun w => exp (-(((a + b : ℕ) : ℂ) * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))
  have h_step_52755 : T (a + b) F' = F := exp_eq_of_matrix_det_lem A hA ε q (a + b) F
  have hF' : matrixComplexDerivDef_6 (a + b) (matrixComplexDef_22 γ τ) F' := by
    refine (hT (a + b) (Nat.add_pos_left ha0 b) F').2 ?_
    have : (fun z => exp (((a + b : ℕ) : ℂ) * q z) * F' (A *ᵥ z + ε)) = T (a + b) F' := rfl
    rw [this, h_step_52755]
    exact hF
  have hmem : F' ∈ aux_decl_924 a b (matrixComplexDef_22 γ τ) :=
    hN a b (le_of_max_le_left ha) (le_of_max_le_left hb) _ h_step_15608 h_step_52539 F' hF'
  have hle : aux_decl_924 a b (matrixComplexDef_22 γ τ) ≤
      (aux_decl_924 a b τ).comap (T (a + b)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, h, hf, hh, rfl⟩
    refine Submodule.subset_span ⟨T a f, T b h, (hT a ha0 f).1 hf, (hT b aux_sym_989 h).1 hh, ?_⟩
    exact eq_of_matrix_complex_lem_127 A ε q a b f h
  have := hle hmem
  rwa [Submodule.mem_comap, h_step_52755] at this

end aux_sym_5167.aux_sym_6953
