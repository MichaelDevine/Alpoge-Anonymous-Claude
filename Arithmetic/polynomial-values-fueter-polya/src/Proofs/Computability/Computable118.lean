import Proofs.General.AuxLemmas1251
import Proofs.Computability.Computable120
import Proofs.NumberField.NumberFieldPolyTrace2
import Proofs.General.AuxLemmas1247
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq28
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler18
import Proofs.IntermediateField.IntermediateFieldValuationPolyEqZero2
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler20
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler19
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerMem6

namespace aux_sym_5167.ComputableNs2
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 AuxNs3019 AuxNs3019.AuxNs6255 AuxNs3019.aux_sym_2892

def auxDef_2228 (g : ℕ) : ℕ := ack 14 (g + 5)

def auxDef_3693 : ℕ → ℕ := aux_sym_1727^[11] fun b => ack (4 * b + 21) (b + 5)

theorem computable_lem_141 : Computable auxDef_2228 :=
  computable₂_ack.comp (Computable.const 14) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem aux_eq_lem_6128 : auxDef_3693 = aux_sym_1727 (aux_sym_1727 auxDef_10187) := by
  have h : ∀ {α : Type} (f : α → α) x, f^[11] x = f (f (f^[9] x)) := fun _ _ => rfl
  rw [auxDef_3693, auxDef_10187, h]

theorem computable_lem_826 : Computable auxDef_3693 := by
  rw [aux_eq_lem_6128]
  exact aux_sym_1529 _ (aux_sym_1529 _ (computable_lem_288 aux_sym_1529))

private theorem aux_eq_lem_338 {α : Type} (f : α → α) (x : α) : f^[1] (f (f^[7] x)) = f^[9] x := by
  rw [Function.iterate_one, ← Function.iterate_succ_apply' f 7 x, ← Function.iterate_succ_apply' f 8 x]

private theorem aux_le_lem_8234 (G : ℕ → ℕ) (hG : ∀ b, G b ≤ (ack 4)^[5] b) (b : ℕ) :
    aux_sym_1727^[1] (aux_sym_1727 (aux_sym_1727^[7] G)) b ≤ (ack 13)^[5] b := by
  have h_step_256 := aux_le_lem_872 hG 9 b
  rw [show (4 + 9 : ℕ) = 13 from rfl] at h_step_256
  rw [aux_eq_lem_338]
  exact h_step_256

private theorem aux_eq_lem_8112 : auxDef_8637 = aux_sym_1727 (aux_sym_1727^[7] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) := rfl

private theorem aux_le_lem_737 (b : ℕ) : aux_sym_1727^[1] auxDef_8637 b ≤ (ack 13)^[5] b :=
  (Eq.le (congrArg (fun F : ℕ → ℕ => aux_sym_1727^[1] F b) aux_eq_lem_8112)).trans
    (aux_le_lem_8234 (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515) aux_le_lem_1323 b)

theorem aux_lem_8601 : AuxNs156 1 auxDef_8637 auxDef_2228 := by
  have hG : aux_sym_8606 auxDef_8637 := by
    rw [auxDef_8637]
    exact aux_lem_12342.aux_sym_1727
  refine ⟨hG, fun b => ?_⟩
  have hA := aux_le_lem_1409 13 5 b
  rw [show (13 + 1 : ℕ) = 14 from rfl, Nat.add_comm 5 b] at hA
  rw [auxDef_2228]
  exact (aux_le_lem_737 b).trans hA

theorem aux_lem_20451 : aux_sym_8606 auxDef_10187 := by
  have h : aux_sym_8606 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((aux_lem_12342.2 b).trans (aux_le_lem_8476 b)).trans (ack_le_ack (by omega) le_rfl)⟩
  rw [auxDef_10187]
  exact h.aux_sym_9103 9

theorem aux_lem_21267 {G : ℕ → ℕ} (h : aux_sym_8606 G) : AuxNs156 1 G (aux_sym_1727 G) := ⟨h, fun _ => le_rfl⟩

theorem aux_lem_24428 : auxDef_8823 (aux_sym_1727 auxDef_10187) :=
  (aux_lem_28149 (aux_lem_21267 aux_lem_20451)).2 AuxNs2929.aux_lem_30288.1

theorem aux_lem_22870 : Integral.auxDef_8742 :=
  Integral.of_trace_lem_4 aux_lem_16940 (aux_lem_27956 aux_lem_5960 aux_decl_175) (aux_lem_28119 aux_decl_175)
    aux_decl_175

theorem aux_lem_12847 : Integral.primeDef_36 (auxDef_2228 0) := ((aux_lem_22870 _ _ aux_lem_8601).1 aux_lem_18364).1

theorem aux_lem_13129 : AuxNs874.AuxNs2034 (auxDef_2228 0) :=
  AuxNs874.aux_lem_26024 aux_lem_12847

theorem aux_lem_32465 : Integral.numberFieldFinrankLogDef_32 auxDef_2228 :=
  ((aux_lem_22870 _ _ aux_lem_8601).1 aux_lem_18364).2.1

theorem aux_sym_3758 : Integral.auxDef_10317 auxDef_2228 := ((aux_lem_22870 _ _ aux_lem_8601).1 aux_lem_18364).2.2

theorem aux_lem_31452 : Integral.numberFieldFinrankLogDef_15 auxDef_2228 :=
  Integral.aux_lem_10124 aux_lem_16940 _ _ aux_lem_8601.1
    (fun b => (aux_lem_8601.1.aux_sym_1554 (by norm_num) b).trans
      (by have h := aux_lem_8601.2 b; rwa [Function.iterate_one] at h)) aux_lem_18364

theorem aux_lem_26806 : Integral.numberFieldFinrankDef_12 auxDef_3693 := by
  rw [aux_eq_lem_6128]
  exact (aux_lem_22870 _ _ (aux_lem_21267 aux_lem_20451.aux_sym_1727)).2.1 aux_lem_24428

theorem aux_lem_28248 : polyDef_115 ∧ finrankSubmoduleAlgHomDef :=
  aux_lem_19241 aux_lem_5960 aux_decl_175 (aux_lem_28119 aux_decl_175)

end aux_sym_5167.ComputableNs2
