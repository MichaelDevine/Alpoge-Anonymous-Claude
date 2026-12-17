import Proofs.MvPolynomial.MvpolyMatrixIdeal29
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealRingHom7
import Proofs.Matrix.MatrixIdealLocalRing19
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_10933
open Matrix aux_sym_6424 K A
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d M M' M'' : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P Q : aux_sym_3628 e} {α : aux_sym_5046 D.n ℚ} {η : aux_sym_5046 D.n (aux_sym_1633 p)}
  {a : AuxStruct121 e.w C e.s M} {b : AuxStruct121 e.w C e.s M'} {c c' : AuxStruct121 e.w C e.s 3} {h h' : aux_sym_5046 e.s.N ℂ} {φ : b.R →+* a.R} {Γ : aux_sym_5046 e.s.N a.R}
theorem aux_lem_5124 (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (fb : derivationIdealRingHomDef) (aux_sym_1524 : aux_sym_5566.localRingSubringFinsetDef) (aux_sym_7314 : auxDef_6781) (red : auxDef_6625) : AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 12)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => aux_sym_2532 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_lem_14530 ty nat aux_sym_7426 _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨aux_sym_10146, h3⟩ := aux_sym_3525 aux_sym_1524 g.hH.1
  obtain ⟨aux_sym_10046, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := aux_sym_7314.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ aux_decl_168 (by omega) (aux_sym_6537 e.toAuxStruct242), fun M a m x => (h2 ⊤ p _ aux_decl_168 (by omega) (aux_sym_6537 e.toAuxStruct242) _ _ _ (aux_decl_7 m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨aux_sym_10146, h3, of_prime_lem_82 aux_decl_168 (by omega) w.2.1⟩, aux_sym_7314,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (E : aux_sym_2532 e)
include E
end aux_sym_6671.aux_sym_4504.aux_sym_10933
