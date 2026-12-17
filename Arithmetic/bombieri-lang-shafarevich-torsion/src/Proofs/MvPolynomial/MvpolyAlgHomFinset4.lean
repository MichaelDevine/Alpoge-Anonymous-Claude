import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem3
import Proofs.NumberField.NumberFieldFinrankIdealLe6
set_option autoImplicit false
namespace aux_sym_7646.B
open MvPolynomial
theorem aux_lem_13449 : AlgHomStruct → numberFieldFinrankDef_83 → numberFieldFinrankIdealDef_40 → BirationalCaseInternal.auxDef_4835 := by
  intro o aux_sym_3431 aux_sym_8265 N n d r
  obtain ⟨a, D, aux_sym_8265⟩ := aux_sym_8265 N n d r
  obtain ⟨c, aux_sym_3431⟩ := aux_sym_3431 N n D a r
  refine ⟨c + c * (3 * (c * (a + 1))), fun K _ _ e S I aux_sym_1573 => ?_⟩
  obtain ⟨g, t, G, t0, l, s, gt, off⟩ := aux_sym_8265 K e S I aux_sym_1573
  obtain ⟨L, R, _, _, _, _, _, x, u, χ, f, aux_sym_6690, top, n0, z, dg, sz⟩ := aux_sym_3431 K e _ G (Nat.mul_pos t0 (Finset.prod_pos fun w _ => aux_sym_4603.aux_sym_233 w)) gt off
  have aux_sym_5926 : BirationalCaseInternal.auxDef_3164 (aux_decl_279 (gen (aux_sym_10091 (algebraMap K L) G))) x := ⟨aux_sym_6690.1.2, aux_sym_6690.2⟩
  rw [((o.gen N K _ G).2.2.2 L _).1, (o.field N K L _).2.1, s, (o.move N K I g).2.2.2.2.2.1] at aux_sym_5926
  exact ⟨L, R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, u, χ, f.trans (Nat.le_add_right _ _), aux_sym_9099.aux_sym_192 o.move aux_sym_5926, top, n0, z, dg.trans (Nat.le_add_right _ _),
    fun α => (aux_sym_4603.aux_decl_53 o.fld_2969 (sz α)).trans (aux_sym_4603.aux_sym_373 S t0 Module.finrank_pos f l)⟩
end aux_sym_7646.B
