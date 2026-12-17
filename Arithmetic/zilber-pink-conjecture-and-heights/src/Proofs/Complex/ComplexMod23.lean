import Proofs.General.AuxEqLemmas48
import Proofs.Norm.NormLe3

set_option autoImplicit false
namespace aux_sym_4729.J
open aux_sym_6671
variable {F : Sc} {D : AuxStruct54} {R : ℕ}
def aux_sym_3867 (F : Sc) : Prop := ∀ R, A 9 R ≤ F R
theorem aux_sym_6807 (g : AuxStruct114 F) : aux_sym_3867 F := g.le
theorem aux_lem_32826 : K.auxDef_4762 ℂ := K.P.aux_sym_5331 ℂ
theorem aux_lem_2247 : K.auxDef_4762 ℝ := K.P.aux_sym_5331 ℝ
theorem aux_sym_1305 (g : aux_decl_957 F) {k : ℕ} (R : ℕ) (h : k ≤ 13 := by decide) : ack k R ≤ F R := (ack_mono_left R h).trans (g.aux_sym_1305 R)
theorem aux_lem_3922 (g : AuxStruct114 F) (s : aux_sym_2788 D R) (j : ℕ) : aux_sym_2788 D (F^[j] R) := aux_lem_26632 s (aux_lem_28344 g j.zero_le R)
theorem aux_eq_lem_7665 (F : Sc) (R : ℕ) : aux_sym_8270 F R = F (F^[98] R) := Function.iterate_succ_apply' F 98 R
theorem aux_eq_lem_6029 (F : Sc) (R : ℕ) : aux_sym_8270 F R = F (F (F^[97] R)) := (aux_eq_lem_7665 F R).trans (congrArg F (Function.iterate_succ_apply' F 97 R))
theorem aux_eq_lem_14690 (F : Sc) (R : ℕ) : aux_sym_8270 F R = F (F (F (F^[96] R))) := (aux_eq_lem_6029 F R).trans (congrArg (F <| F ·) (Function.iterate_succ_apply' F 96 R))
theorem aux_sym_862 (b : aux_sym_6058 R) : AuxNs34 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
theorem aux_sym_10139 (g : AuxStruct114 F) (R : ℕ) : R + 2 ≤ F R :=
  (show R + 2 ≤ A 1 R from le_trans (by omega) (add_lt_ack 6 R).le).trans ((AuxNs4961.aux_le_lem_8047 (by decide)).trans (g.le R))
theorem aux_le_lem_9636 (g : AuxStruct114 F) {j : ℕ} (h : j ≤ 882 := by decide) : A j (F R) ≤ aux_sym_8270 F R := AuxNs4961.aux_le_lem_6760 g h
end aux_sym_4729.J
