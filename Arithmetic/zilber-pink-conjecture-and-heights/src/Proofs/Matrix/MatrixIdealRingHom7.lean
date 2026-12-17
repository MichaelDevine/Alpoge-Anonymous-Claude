import Proofs.Derivation.DerivationMatrixSubmodule4
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomPrime2
import Proofs.Derivation.DerivationMatrixIdeal3
import Proofs.Matrix.MatrixDetIdealLe6
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_10933
open Matrix aux_sym_6424 Filter
open aux_sym_7836 (AuxNs4060)
variable {n l m m' p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : AuxStruct76 n m R} {a' : AuxStruct76 n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : aux_sym_5046 n A} {π : A}
theorem aux_lem_14530 (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) : AuxNs3454 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p _ _ H μ Λ _ => AuxStruct224 p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := aux_lem_2426 s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨aux_sym_10146, -, h3⟩ := aux_sym_7426 n l H s
  exact ⟨c0 + c1 + c2 + aux_sym_10146, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
variable (K : AuxStruct224 p H μ Λ) (o : a.AuxNs149 p H μ Λ) (d : aux_sym_6279 p I π)
include K o d
omit K o d
variable {D : AuxStruct54} {C : D.AuxNs171} [Fact p.Prime] (e : aux_sym_6649 D C p) {M : ℕ} {c : AuxNs6498.AuxStruct121 e.w C e.s M}
omit e in
theorem aux_lem_3894 (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) : ringHomDef_30 := fun D C g _ => (aux_lem_14530 ty nat aux_sym_7426 _ _ g.H g.hH.1).aux_lem_508 fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨aux_exists_lem_184 e m, fun φ f => ⟨aux_lem_7800 e m f, fun φ' f' A _ ψ x G => of_ring_hom_lem_70 e (h.2 ⊤ p _ Fact.out c (aux_sym_6537 e.toAuxStruct242)) m f f'⟩⟩⟩
end aux_sym_6671.aux_sym_4504.aux_sym_10933
