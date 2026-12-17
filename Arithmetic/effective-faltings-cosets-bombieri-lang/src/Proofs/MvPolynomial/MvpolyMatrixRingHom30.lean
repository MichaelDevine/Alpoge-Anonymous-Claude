module
public import Proofs.NumberField.NumberFieldMvpolyMatrix4

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open MvPolynomial

namespace AuxNs2743

variable {F : Type} [Field F]

def aux_sym_2463 (B : Matrix (Fin 2) (Fin 2) F) (i : Fin 2) : MvPolynomial (Fin 2) F :=
  ∑ k, C (B i k) * X k

theorem aux_lem_31281 (B : Matrix (Fin 2) (Fin 2) F) (i : Fin 2) :
    (aux_sym_2463 B i).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun k _ => ?_
  simpa using (isHomogeneous_C (Fin 2) (B i k)).mul (isHomogeneous_X F k)

theorem aeval_lem_17 {R : Type} [CommRing R] [Algebra F R] (B : Matrix (Fin 2) (Fin 2) F)
    (x : Fin 2 → R) (i : Fin 2) :
    aeval x (aux_sym_2463 B i) = ((B.map (algebraMap F R)).mulVec x) i := by
  simp [aux_sym_2463, Matrix.mulVec, dotProduct, Matrix.map_apply]

def mvpolyMatrixSumDef (A B : Matrix (Fin 2) (Fin 2) F) (p : Fin 2 → MvPolynomial (Fin 2) F) (e : Fin 2) :
    MvPolynomial (Fin 2) F :=
  ∑ j, C (A e j) * bind₁ (aux_sym_2463 B) (p j)

theorem of_mvpoly_matrix_lem_32 {δ : ℕ} (A B : Matrix (Fin 2) (Fin 2) F)
    {p : Fin 2 → MvPolynomial (Fin 2) F} (hp : ∀ j, (p j).IsHomogeneous δ) (e : Fin 2) :
    (mvpolyMatrixSumDef A B p e).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h : (bind₁ (aux_sym_2463 B) (p j)).IsHomogeneous (1 * δ) :=
    (hp j).aeval _ (aux_lem_31281 B)
  simpa using (isHomogeneous_C (Fin 2) (A e j)).mul h

theorem matrix_alg_hom_of_mvpoly_lem {R : Type} [CommRing R] [Algebra F R] (A B : Matrix (Fin 2) (Fin 2) F)
    (p : Fin 2 → MvPolynomial (Fin 2) F) (y : Fin 2 → R) :
    (fun e => aeval y (mvpolyMatrixSumDef A B p e)) =
      (A.map (algebraMap F R)).mulVec (fun j => aeval ((B.map (algebraMap F R)).mulVec y) (p j)) := by
  funext e
  simp only [mvpolyMatrixSumDef, map_sum, map_mul, aeval_C, aeval_bind₁, aeval_lem_17, Matrix.mulVec,
    dotProduct, Matrix.map_apply]
  rfl

end AuxNs2743

open AuxNs2743 in
theorem aux_lem_11038 : AuxNs2743 := by
  intro F _ δ f M
  set A : Matrix (Fin 2) (Fin 2) F := (M : Matrix (Fin 2) (Fin 2) F) with hA
  set B : Matrix (Fin 2) (Fin 2) F := ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) with hB
  have hBA : B * A = 1 := by
    rw [hA, hB, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hAB : A * B = 1 := by
    rw [hA, hB, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  refine ⟨⟨mvpolyMatrixSumDef A B f.form, of_mvpoly_matrix_lem_32 A B f.homogeneous, fun y hy => ?_⟩, fun x => ?_⟩
  · set φ := algebraMap F (AlgebraicClosure F)
    have aux_sym_6589 : (A.map φ).mulVec (fun j => aeval ((B.map φ).mulVec y) (f.form j)) = 0 := by
      rw [← matrix_alg_hom_of_mvpoly_lem]
      exact funext hy
    have hz : (fun j => aeval ((B.map φ).mulVec y) (f.form j)) = 0 := by
      have := congrArg (B.map φ).mulVec aux_sym_6589
      rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ φ.map_zero φ.map_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have h_step_19676 := f.coprime _ (fun j => congrFun hz j)
    have := congrArg (A.map φ).mulVec h_step_19676
    rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hAB, Matrix.map_one _ φ.map_zero φ.map_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
  · have h := matrix_alg_hom_of_mvpoly_lem (R := F) A B f.form (A.mulVec x)
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at h
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h
    rw [← hA]
    show (fun e => eval (A.mulVec x) (mvpolyMatrixSumDef A B f.form e)) = A.mulVec (fun j => eval x (f.form j))
    exact h

end aux_sym_5167.AuxNs1607
