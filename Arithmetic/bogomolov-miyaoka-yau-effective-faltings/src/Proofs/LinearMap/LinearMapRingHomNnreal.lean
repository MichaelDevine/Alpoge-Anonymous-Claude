import Proofs.Derivation.DerivationAlgHomFinsetEq3

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F) {P : aux_sym_9762 k F} {z : F}

noncomputable def linearMapRingHomDef_3 (co : algHomDef_52) (hz : P.aux_sym_61 z = 1) (n i : ℤ) : F →ₗ[k] k where
  toFun := aux_decl_138 X n z P i
  map_add' f g := by simp only [aux_decl_138, add_div, (co k F X P z hz).1]
  map_smul' c f := by simp only [aux_decl_138, smul_div_assoc, (co k F X P z hz).2.1, RingHom.id_apply, smul_eq_mul]

theorem aux_eq_lem_6843 (co : algHomDef_52) (hz : P.aux_sym_61 z = 1) (n i : ℤ) (q : F) : linearMapRingHomDef_3 X co hz n i q = aux_decl_138 X n z P i q := rfl

theorem aux_iff_lem_1283 (co : algHomDef_52) (hz : P.aux_sym_61 z = 1) (n i : ℤ) (q : F) :
    P.aux_decl_218 (i - n * X.K P) q ↔ ∀ l < i, aux_decl_138 X n z P l q = 0 :=
  ((co k F X P z hz).2.2.2.2.2.2.2.2.1 n i q).trans ((co k F X P z hz).2.2.2.2.1 _ _)

theorem aux_lem_22936 (cl : AuxNs2638) (n : ℤ) {E E' : AuxNs84 k F} (h : E ≤ E') : X.R n E ≤ X.R n E' :=
  aux_le_lem_9854 cl.aux_sym_3971 (add_le_add_right h _)

end aux_sym_5167.AuxNs6291.AuxNs253
