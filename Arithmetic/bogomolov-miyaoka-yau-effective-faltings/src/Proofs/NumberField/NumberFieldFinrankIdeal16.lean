import Proofs.General.AuxLemmas905
import Proofs.General.AuxLemmas709
import Proofs.Scheme.SchemeComputable
import Proofs.NumberField.NumberFieldMvpolyFinrank76
import Proofs.MvPolynomial.MvpolyIdealLocalizationNonempty

namespace aux_sym_5167.aux_sym_7037

open Module NumberField AuxNs2369

theorem aux_lem_16074 {A : ℕ → ℕ} (h : AuxNs68 A) : AuxNs5901 A := fun F _ _ C S a two good ha => by
  obtain ⟨z, G, top, aux_sym_4779, zero, le, small⟩ := h F C S two good
  refine ⟨z, G, aux_sym_4779, ⟨top, aux_sym_4779.ne_zero, zero, le⟩, le_trans ?_ (aux_lem_1077 S ha ha)⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  simp only [aux_sym_4157.ht, ← Finset.sum_div, aux_sym_3096.conductorSize_2] at small
  rw [div_le_iff₀ (by positivity)] at small
  refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
  unfold bound
  ring

theorem computable_lem_15 : Computable fun b => ack 28 (b + 5) :=
  computable₂_ack.comp (Computable.const 28) (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 5))

end aux_sym_5167.aux_sym_7037

namespace aux_sym_5167.AuxNs6225

open AuxStruct276

theorem aux_lem_20666 : AuxNs2938 ∧ numberFieldFinrankIdealDef_11 ∧ numberFieldFinrankIdealDef_44 :=
  aux_sym_7037.aux_sym_7389.aux_lem_483 aux_sym_7037.aux_sym_6476 aux_sym_6791 change (AuxNs112.aux_lem_22576 aux_sym_7810.2.2.1 aux_sym_7810.2.2.2.1 aux_sym_7810.2.2.2.2) aux_lem_33030
    AuxNs3358.aux_lem_33039 ((aux_sym_7037.aux_lem_16074 AuxNs2369.effectiveShafarevich).of_computable_lem_16 aux_sym_7037.computable_lem_15) _ AuxNs436.aux_decl_435.1
    AuxNs436.aux_decl_435.2.1

theorem aux_lem_483 : AuxNs2938 := aux_lem_20666.1

theorem aux_lem_32719 : numberFieldFinrankIdealDef_11 := aux_lem_20666.2.1

theorem aux_lem_28622 : numberFieldFinrankIdealDef_44 := aux_lem_20666.2.2

end aux_sym_5167.AuxNs6225
