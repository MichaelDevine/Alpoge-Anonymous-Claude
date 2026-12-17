module
public import Proofs.General.AuxModule82

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255

namespace AuxNs6846

variable {R : Type} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)

def ringHomDef_142 : R →+* DualNumber R where
  toFun r := TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp

end AuxNs6846

theorem aux_lem_22615 : AuxNs6846 := by
  intro R _ _ D ι _ _ Y Z h
  set incl := algebraMap R (DualNumber R)
  have aux_sym_5944 : (AuxNs6846.ringHomDef_142 D).mapMatrix Z =
      (1 + (DualNumber.eps : DualNumber R) • Y.map incl) * Z.map incl := by
    rw [add_mul, one_mul, Matrix.smul_mul, ← Matrix.map_mul, ← h]
    ext i j <;> simp [incl, TrivSqZeroExt.algebraMap_eq_inl, AuxNs6846.ringHomDef_142]
  have aux_sym_5060 := (AuxNs6846.ringHomDef_142 D).map_det Z
  have aux_sym_6395 : (Z.map incl).det = incl Z.det := (incl.map_det Z).symm
  have htrace : (Y.map incl).trace = incl Y.trace := (AddMonoidHom.map_trace incl.toAddMonoidHom Y).symm
  rw [aux_sym_5944, Matrix.det_mul, Matrix.det_one_add_smul, pow_two, DualNumber.eps_mul_eps, mul_zero, add_zero,
    aux_sym_6395, htrace] at aux_sym_5060
  have hsnd := congrArg TrivSqZeroExt.snd aux_sym_5060
  simp [incl, TrivSqZeroExt.algebraMap_eq_inl, AuxNs6846.ringHomDef_142] at hsnd
  exact hsnd

end AuxNs3019.AuxNs6255
