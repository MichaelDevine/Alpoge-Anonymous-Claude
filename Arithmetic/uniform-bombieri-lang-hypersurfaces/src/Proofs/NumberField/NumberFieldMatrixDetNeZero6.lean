module
public import Proofs.NumberField.NumberFieldPolyMatrix23

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups


private lemma matrix_zmod_ne_zero_lem_3 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have aux_sym_6395 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, aux_sym_6395, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma matrix_zmod_lem_10 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private def matrixZmodDef_13 (p : ℕ) (g : SL(2, ℤ)) : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0} where
  toFun b := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, matrix_zmod_ne_zero_lem_3 g b.2⟩
  invFun b := ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, matrix_zmod_ne_zero_lem_3 g⁻¹ b.2⟩
  left_inv b := Subtype.ext (by simp only [← matrix_zmod_lem_10, inv_mul_cancel]; simp)
  right_inv b := Subtype.ext (by simp only [← matrix_zmod_lem_10, mul_inv_cancel]; simp)

theorem complex_of_zmod_prime_lem (hT : AuxStruct167) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {τ₀ : ℍ} (hj : IsIntegral ℤ (aux_sym_10519 τ₀)) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) :
    IsIntegral ℤ ((aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p v τ₀) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  classical
  let F : {b : Fin 2 → ZMod p // b ≠ 0} → ℍ → ℂ :=
    fun b τ => (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p b.1 τ
  have hE := fun b : {b : Fin 2 → ZMod p // b ≠ 0} => hT.fld_1800 k p b.1 b.2
  have h_step_3546 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0},
      ∀ i τ, F i (γ • τ) = F (e i) τ := by
    intro γ
    refine ⟨(matrixZmodDef_13 p γ).symm, fun i τ => ?_⟩
    have hi : (γ.1.map ((↑) : ℤ → ZMod p)).mulVec (((matrixZmodDef_13 p γ).symm i).1) = i.1 :=
      congrArg Subtype.val ((matrixZmodDef_13 p γ).apply_symm_apply i)
    simp only [F]
    rw [← hT.fld_2885 k p γ ((matrixZmodDef_13 p γ).symm i).1 τ, hi]
  exact of_prime_complex_lem_3 hT.fld_2444 F p (fun b => (hE b).choose) h_step_3546
    (fun b => (hE b).choose_spec.1) (fun b => (hE b).choose_spec.2) hj ⟨v, aux_sym_6589⟩

theorem le_of_number_field_matrix_lem_2 (hT : AuxStruct167) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) {l : ℕ} (hl : l.Prime)
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_step_45515 : aux_sym_9908 A τ₀ τ₀) (k : Fin 3)
    (v : Fin 2 → ZMod p) (aux_sym_6589 : v ≠ 0) (x : M) (hx : ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v τ₀) :
    w'.valuation M x ≤ 1 := by
  have hC : IsIntegral ℤ (ιM.toIntAlgHom x) := by
    rw [RingHom.toIntAlgHom_apply, hx]
    exact complex_of_zmod_prime_lem hT k p (of_matrix_det_lem_28 hT hl hA h_step_45515) aux_sym_6589
  have hxi : IsIntegral ℤ x := (isIntegral_algHom_iff _ ιM.injective).1 hC
  exact w'.valuation_le_one (K := M) (⟨x, hxi⟩ : 𝓞 M)

end AuxNs3019
