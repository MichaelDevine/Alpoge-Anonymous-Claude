import Proofs.Matrix.MatrixSubmoduleIdeal2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Derivation.DerivationMatrixIdeal3
import Proofs.Matrix.MatrixIdealRingHom17
import Proofs.Matrix.MatrixRingHom
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix MvPowerSeries
open aux_sym_7836 (AuxNs4060)
variable {n l p m : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A R : Type} [CommRing A] [CommRing R] {a : AuxStruct76 n m R}
theorem aux_lem_25218 (ty : idealDef_53) (fb : derivationIdealRingHomDef) (aux_sym_7426 : idealDef_23) : AuxNs3454 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p _ _ H μ Λ _ => aux_sym_4778 p H μ Λ := aux_sym_6671.aux_sym_4504.AuxNs3454.up (
  aux_lem_22925 ty (aux_lem_22925 fb (aux_lem_22925 aux_sym_7426 (of_ideal_prime_lem_7 fun _ _ _ _ _ _ _ hp o E aux_sym_7426 fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (aux_sym_7426 m R a k A I π x h).1⟩⟩))))
namespace aux_sym_4778
variable (W : aux_sym_4778 p H μ Λ) (o : a.AuxNs149 p H μ Λ)
include W
include o
end aux_sym_4778
theorem aux_lem_9872 (ty : idealDef_53) (fb : derivationIdealRingHomDef) (aux_sym_7426 : idealDef_23) (aux_sym_6886 : powerSeriesIdealRingHomDef) : idealRingHomDef_8 := aux_sym_6671.aux_sym_4504.AuxNs945.up ( aux_lem_22925 (aux_lem_25218 ty fb aux_sym_7426) (of_ideal_prime_lem_7 fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn aux_sym_5336 c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (of_ring_hom_lem_53 wn _) aux_sym_5336 c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.aux_lem_2414 o aux_sym_6886 w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨of_ring_hom_lem_96 ⟨aux_sym_2778, y2, h_step_28263⟩ constantCoeff (eq_of_ring_hom_lem_23 aux_sym_6886 hp w).symm, aux_sym_9215⟩)
  exact u' y ⟨⟨aux_sym_2778, y2, h_step_28263⟩, this⟩))
end aux_sym_6671.aux_sym_4504.aux_sym_6424
