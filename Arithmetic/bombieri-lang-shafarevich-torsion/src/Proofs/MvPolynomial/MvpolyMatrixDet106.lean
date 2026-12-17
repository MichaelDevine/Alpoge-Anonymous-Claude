import Proofs.General.AuxDefs6
import Proofs.Matrix.MatrixDetSubmoduleNeZero7

set_option autoImplicit false
namespace aux_sym_7646
open MvPolynomial IsLocalRing

theorem aux_lem_27167 : AuxStruct206 → auxDef_4491 := by
  intro aux_sym_6199 s N c d L _ O F g m hg ⟨F₀, e, r, I, u⟩
  subst e
  obtain ⟨g₀, e⟩ := aux_sym_5329.lift O g hg
  have aux_sym_6682 := aux_sym_6199.aux_sym_6299
  have m₀ : auxDef_4469 d F₀ := (support_map_of_injective F₀ O.subtype_injective).ge.trans m
  refine ⟨aux_sym_6299 g₀.val F₀, by rw [((aux_sym_6682 s N O F₀).2.2.2.2.2.1 L _).1, e], (aux_sym_6199.smooth N c O _ _ _ _ g₀ ?_).1 r, ?_⟩
  · rw [← (aux_sym_6199.move N O ⊥ g₀).2.2.2.2.1]
    exact (Submodule.span_span_of_tower O _ _).symm.trans ((congrArg (fun V : Submodule O (aux_sym_123 N O) => Submodule.span (aux_sym_123 N O) (V : Set (aux_sym_123 N O)))
      (((aux_sym_6199.aux_sym_6351 s N d).2 O F₀ m₀).2.1 g₀)).trans (Submodule.span_span_of_tower O _ _))
  have dt : ∀ I (H : aux_sym_6570 s N O), (aux_decl_537 I (map (residue O) H)).det ≠ 0 ↔ IsUnit (aux_decl_537 I H).det := fun I H => by
    rw [((aux_sym_6682 s N O H).2.2.2.2.2.1 _ _).2.2.1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, residue_ne_zero_iff_isUnit]
  have e' : map (residue O) (aux_sym_6299 g₀.val F₀) = aux_sym_6299 (Matrix.GeneralLinearGroup.map (residue O) g₀).val (map (residue O) F₀) :=
    ((aux_sym_6682 s N O F₀).2.2.2.2.2.1 _ _).1 _
  simp only [← dt] at u ⊢
  rw [e']
  generalize Matrix.GeneralLinearGroup.map (residue O) g₀ = h
  generalize map (residue O) F₀ = H at u
  have z0 : ∀ α, (0 : aux_sym_6570 s N (ResidueField O)).coeff α = 0 := fun _ => by simp
  refine aux_sym_5329.aux_sym_14 (fun α r => aux_decl_537 (fun _ => α) (aux_sym_6299 h.val H) r r) fun y hy => _root_.funext fun q => ?_
  have a : mvpolyMatrixSumDef_6 (Matrix.of fun i j => y (i, j)) (aux_sym_6299 h.val H) = 0 := MvPolynomial.ext _ _ fun α =>
    (((aux_sym_6682 s N _ (aux_sym_6299 h.val H)).2.2.2.2.2.2.1 _ (fun _ => α) q).trans (hy α)).trans (z0 α).symm
  have b := congrArg (aux_sym_6299 (h⁻¹).val) a
  rw [(aux_sym_6682 s N _ H).2.2.2.2.2.2.2.1, (aux_sym_6682 s N _ _).2.1, h.mul_inv, (aux_sym_6682 s N _ _).1, show aux_sym_6299 (h⁻¹).val (0 : aux_sym_6570 s N (ResidueField O)) = 0 from map_zero _] at b
  have t := Matrix.eq_zero_of_mulVec_eq_zero u (v := fun r => (h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val) r.1 r.2)
    (_root_.funext fun p => ((aux_sym_6682 s N _ H).2.2.2.2.2.2.1 _ I p).symm.trans (by rw [b]; exact z0 _))
  have t' : h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val = 0 := Matrix.ext fun i j => congrFun t (i, j)
  rw [Units.mul_left_eq_zero, Units.mul_right_eq_zero] at t'
  exact congrFun (congrFun t' q.1) q.2

end aux_sym_7646
