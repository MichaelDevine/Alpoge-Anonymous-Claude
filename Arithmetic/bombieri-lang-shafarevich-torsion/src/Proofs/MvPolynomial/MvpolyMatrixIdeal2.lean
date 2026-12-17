import Proofs.IntermediateField.IntermediateFieldMvpolyPoly5
import Proofs.MvPolynomial.MvpolyIdealRingHomEq3
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleNeZero2
set_option autoImplicit false

noncomputable section
namespace aux_sym_7646.W
open MvPolynomial aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E Set

theorem aux_lem_10494 : AuxStruct3 → computableDef_20 → idealRingHomAevalDef_2 → auxDef_171 := by
  intro _ _ aux_sym_1545 N n k _ _ I w aux_sym_10448 hI li
  obtain ⟨P, pr, hP, l1⟩ := aux_sym_10448.integral k (RingHom.id k)
  rw [show (map (RingHom.id k) : aux_sym_123 N k →+* aux_sym_123 N k) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at hP
  have le : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
  obtain ⟨J, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := aux_sym_6529.aux_lem_9 I w hI fun P h f z m =>
    (aux_sym_10678.comp h one_pos m f).symm.trans (by rw [z, map_zero])
  obtain ⟨l, hl, nz⟩ := aux_sym_1545 N (n + 1) k J aux_sym_4350 fun l hl => aux_sym_5151 l (aux_sym_6529.aux_decl_194 (P := P) (o := ⟨0, n.succ_pos.trans_le le⟩)
    (fun f m => (hP f).2 fun _ => ⟨0, I.mul_mem_left _ m⟩) (fun f m => (hP f).1 m)
    (fun m => X_ne_zero _ (l1 _ m (isHomogeneous_X _ _)))
    (fun L _ φ x a b => (aux_sym_10448.smooth L φ x a b).imp fun _ h _ q => h.2.ge q) l (hl 0))
  obtain ⟨g, κ, inj, H⟩ := aux_sym_6529.aux_sym_288 li l hl fun x m z => nz k (RingHom.id k) x ⟨z, aux_sym_725 x m⟩
  refine ⟨g, κ, inj, fun K _ φ x q => ?_, fun v m z => by_contra fun v0 => ?_⟩
  · by_contra! z
    obtain ⟨i, hi⟩ := nz K φ _ ⟨mt (H K φ x).1 q.1, fun f m => by
      refine Eq.trans ?_ (q.2 _ (Ideal.subset_span ⟨f, aux_sym_7167 m, rfl⟩))
      refine Eq.trans ?_ (eval₂Hom_bind₁ φ x _ f).symm
      exact congrArg (eval₂ φ · f) (funext fun i => by simp [Matrix.mulVec, dotProduct])⟩
    exact hi ((H K φ x).2 z i)
  · obtain ⟨i, hi⟩ := nz k (RingHom.id k) _ ⟨mt (H k (RingHom.id k) v).1 v0, aux_sym_725 _ m⟩
    exact hi ((H k _ v).2 z i)

end aux_sym_7646.W
