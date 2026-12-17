import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixSubmoduleLinearMap102

set_option autoImplicit false
namespace aux_sym_4729.AuxNs5718
open aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_4729.Y
theorem prime_lt_lem_3 [aux_sym_703] {S : AuxStruct232} {j k : ℕ} {X : Prop} {P : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop} {e : X = primeDef_117 P}
    (o : X) (h : aux_sym_5566.aux_sym_8546 (aux_sym_5566.aux_sym_4191 · j) X e) [Le 3 k] (a : j ≤ 16384 := by decide) : ∀ (D : AuxStruct54) (C : D.AuxNs171) (g : AuxStruct292 D C), Top.auxDef_13952 D →
    aux_sym_2678 ((aux_sym_10453 D).aux_decl_400 ((aux_sym_10453 C).aux_decl_400 ((aux_sym_10453 g).aux_decl_400 S))) k aux_sym_10453 fun c => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (e : aux_sym_6649 D C p), e.toAuxStruct292 = g → c < p → P e c :=
  fun D C g s => aux_sym_68 1 ((e ▸ o) D C g s) fun R b t => (h D C g s R ⟨b, t.2.2.1.1, t.2.2.1.2.1, t.2.2.1.2.2.1⟩).imp fun _ h =>
    ⟨h.1.trans (AuxNs924.aux_le_lem_5047 b a), h.2⟩
end aux_sym_4729.AuxNs5718
