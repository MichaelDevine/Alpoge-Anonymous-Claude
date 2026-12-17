import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.Scheme.SchemeRingHom
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank12
import Proofs.Computability.Computable42
import Proofs.NumberField.NumberFieldPadicIdeal
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Additive in
open aux_sym_5167.aux_sym_6953.AuxNs6036 (aux_sym_3936) in
theorem aux_sym_3085.P.aux_sym_2516 (top : aux_sym_5167.aux_sym_6953.numberFieldMatrixFinrankDef_14) (mem : aux_sym_5167.aux_sym_6953.Dual.intermediateFieldNumberFieldAlgHomDef) : aux_sym_3085.numberFieldDef_77 := by
  intro K _ A
  refine ⟨?_, (mem K A).2.imp fun _ h => h.1⟩
  let X : SchemeGaloisNs.AuxNs4256 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨n, hn⟩ := (AuxNs4304.aux_sym_1929 K X).1
  obtain ⟨H, R, -, -, h⟩ := AuxNs4304.aux_lem_22309 (.inr top) (Module.finrank ℚ K + SchemeGaloisNs.dim X)
  obtain ⟨m, -, d, -, c, -⟩ := h (n + (Module.finrank ℚ K + (NumberField.discr K).natAbs)) K X (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    ⟨(Nat.le_add_right _ _).trans (Nat.le_add_left _ _), (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)⟩ fun w E o => hn w E ((Nat.le_add_right _ _).trans_lt o)
  refine ⟨m, ⟨⟨c.domain, c.ratio, c.cover, c.aux_sym_6992, c.inf_eq, fun R _ e P i j k a b => c.ratio_mul R (toMul P).left i j k a b, fun R _ e P Q j a b o => ?_⟩⟩⟩
  refine Additive.toMul.injective (Over.OverMorphism.ext (SchemeRingHomNs4.ext (c.affine j) a b fun s => ?_))
  obtain ⟨p, hp⟩ := c.generate j s
  have e1 : aux_sym_3936 (toMul P).left _ s = aux_sym_3936 (toMul Q).left _ s :=
    (hp R e (toMul P) a).trans ((congrArg (p.eval₂ e ·) (_root_.funext o)).trans (hp R e (toMul Q) b).symm)
  unfold aux_sym_3936 at e1
  exact (dite_eq_left a).symm.trans (e1.trans (dite_eq_left b))
