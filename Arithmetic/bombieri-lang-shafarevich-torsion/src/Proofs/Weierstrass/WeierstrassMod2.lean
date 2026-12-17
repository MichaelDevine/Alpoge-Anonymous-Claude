import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldValuation
import Proofs.Weierstrass.WeierstrassMod

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.C

open WeierstrassCurve.Affine aux_sym_8266.C.AuxNs3161

theorem aux_lem_3361 : aux_sym_8266.C.auxDef_13623 := by
  intro aux_sym_1797 h_step_41886 _ _ _ _ _ φ l
  have hW : (aux_sym_7379 l).toAffine.map φ = (aux_sym_7379 (φ l)).toAffine := by
    ext <;> simp [aux_sym_7379, aux_decl_67]
  have aux_sym_1793 : ∀ x y : aux_sym_1797, (aux_sym_7379 l).toAffine.Nonsingular x y →
      (aux_sym_7379 (φ l)).toAffine.Nonsingular (φ x) ((fun _ y => φ y) x y) := by
    intro x y h
    rw [← hW]
    exact ((aux_sym_7379 l).toAffine.map_nonsingular φ.injective x y).2 h
  have hneg : ∀ x y : aux_sym_1797, (fun _ y => φ y) x ((aux_sym_7379 l).toAffine.negY x y) =
      (aux_sym_7379 (φ l)).toAffine.negY (φ x) ((fun _ y => φ y) x y) := by
    intro x y
    rw [← hW]
    exact ((aux_sym_7379 l).toAffine.map_negY φ x y).symm
  have h_step_44231 : ∀ x1 aux_sym_9368 aux_sym_2778 y2 : aux_sym_1797, (aux_sym_7379 l).toAffine.Equation x1 aux_sym_2778 →
      (aux_sym_7379 l).toAffine.Equation aux_sym_9368 y2 → ¬(x1 = aux_sym_9368 ∧ aux_sym_2778 = (aux_sym_7379 l).toAffine.negY aux_sym_9368 y2) →
      (aux_sym_7379 (φ l)).toAffine.slope (φ x1) (φ aux_sym_9368) ((fun _ y => φ y) x1 aux_sym_2778) ((fun _ y => φ y) aux_sym_9368 y2) =
        φ ((aux_sym_7379 l).toAffine.slope x1 aux_sym_9368 aux_sym_2778 y2) := by
    intro x1 aux_sym_9368 aux_sym_2778 y2 _ _ _
    rw [← hW]
    exact (aux_sym_7379 l).toAffine.map_slope φ x1 aux_sym_9368 aux_sym_2778 y2
  have h_step_32619 : ∀ x1 aux_sym_9368 t : aux_sym_1797, φ ((aux_sym_7379 l).toAffine.addX x1 aux_sym_9368 t) =
      (aux_sym_7379 (φ l)).toAffine.addX (φ x1) (φ aux_sym_9368) (φ t) := by
    intro x1 aux_sym_9368 t
    rw [← hW]
    exact ((aux_sym_7379 l).toAffine.map_addX φ x1 aux_sym_9368 t).symm
  have h_step_48745 : ∀ x1 aux_sym_9368 aux_sym_2778 t : aux_sym_1797,
      (fun _ y => φ y) ((aux_sym_7379 l).toAffine.addX x1 aux_sym_9368 t) ((aux_sym_7379 l).toAffine.addY x1 aux_sym_9368 aux_sym_2778 t) =
        (aux_sym_7379 (φ l)).toAffine.addY (φ x1) (φ aux_sym_9368) ((fun _ y => φ y) x1 aux_sym_2778) (φ t) := by
    intro x1 aux_sym_9368 aux_sym_2778 t
    rw [← hW]
    exact ((aux_sym_7379 l).toAffine.map_addY φ x1 aux_sym_2778 aux_sym_9368 t).symm
  have h_step_23966 : ∀ x : aux_sym_1797, Function.Injective ((fun _ y => φ y) x) := fun _ => φ.injective
  refine ⟨AddMonoidHom.mk' (auxDef_14061 φ (fun _ y => φ y) aux_sym_1793)
      (aux_eq_lem_6024 φ (fun _ y => φ y) φ aux_sym_1793 hneg φ.injective h_step_23966 h_step_44231 h_step_32619 h_step_48745),
    aux_injective_lem_53 φ (fun _ y => φ y) aux_sym_1793 φ.injective h_step_23966, fun x y h => ⟨aux_sym_1793 x y h, rfl⟩⟩

end aux_sym_8266.C
