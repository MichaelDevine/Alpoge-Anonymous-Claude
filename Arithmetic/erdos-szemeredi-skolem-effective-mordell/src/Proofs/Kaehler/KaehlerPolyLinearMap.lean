import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

theorem aux_lem_30560 : AuxNs3541 := by
  intro R B _ _ _ z hz
  let _ : Algebra (Polynomial R) B := (Polynomial.aeval z).toRingHom.toAlgebra
  have _ : IsScalarTower R (Polynomial R) B := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R B r = Polynomial.aeval z (algebraMap R (Polynomial R) r)
    rw [Polynomial.algebraMap_apply, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
  have _ : Algebra.Etale (Polynomial R) B := hz
  have hX : algebraMap (Polynomial R) B Polynomial.X = z := Polynomial.aeval_X z
  let e : KaehlerDifferential R B ≃ₗ[B] B :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (Polynomial R) B).symm ≪≫ₗ
      (LinearEquiv.baseChange (Polynomial R) B _ _ (KaehlerDifferential.polynomialEquiv R)) ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid (Polynomial R) B B
  have h_step_7548 : e (KaehlerDifferential.D R B z) = 1 := by
    simp only [e, LinearEquiv.trans_apply]
    rw [← hX, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearEquiv.baseChange_tmul, KaehlerDifferential.polynomialEquiv_D,
      Polynomial.derivative_X, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]
  refine ⟨e.toLinearMap.compDer (KaehlerDifferential.D R B), h_step_7548, fun b => ?_⟩
  apply e.injective
  simp [h_step_7548]

end aux_sym_5167.AuxNs2369
