module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation3

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
theorem of_weierstrass_lem_14 {K : Type} [Field K] (W : WeierstrassCurve K) {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.xRep 0 ≠ Q.xRep 0) :
    ((P + Q).xRep 0 + (P - Q).xRep 0) * (P.xRep 0 - Q.xRep 0) ^ 2 =
        weierstrassDef_32 W (P.xRep 0) (Q.xRep 0) ∧
      (P + Q).xRep 0 * (P - Q).xRep 0 * (P.xRep 0 - Q.xRep 0) ^ 2 =
        weierstrassDef_33 W (P.xRep 0) (Q.xRep 0) := by
  rcases P with _ | ⟨aux_sym_1780, aux_sym_10172, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨xQ, yQ, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  have h₁ : (Affine.Point.some aux_sym_1780 aux_sym_10172 hP' + .some xQ yQ hQ').xRep 1 = 1 := by
    rw [Affine.Point.xRep_add_of_X_ne hP' hQ' hx]; rfl
  have h₂ : (Affine.Point.some aux_sym_1780 aux_sym_10172 hP' - .some xQ yQ hQ').xRep 1 = 1 := by
    rw [Affine.Point.xRep_sub_of_X_ne hP' hQ' hx]; rfl
  obtain ⟨c, -, h⟩ :=
    Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x (.some aux_sym_1780 aux_sym_10172 hP') (.some xQ yQ hQ')
  rw [Affine.Point.addSubMap_sym2x_some_some, Affine.Point.sym2x_eq, h₁, h₂] at h
  have e₀ := congrFun h 0
  have e₁ := congrFun h 1
  have e₂ := congrFun h 2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, mul_one, one_mul, Pi.smul_apply,
    Matrix.cons_val_zero, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val] at e₀ e₁ e₂
  subst e₂
  refine ⟨?_, ?_⟩
  · rw [weierstrassDef_32, ← e₁]
    ring
  · rw [weierstrassDef_33, ← e₀]
    ring

end AuxNs3019
