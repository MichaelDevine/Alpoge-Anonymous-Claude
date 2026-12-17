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

theorem computable_lem_840 {B : ℕ → ℕ} {m : ℕ} (hB : B = fun g => ack m (g + 5)) : Computable B := by
  subst hB
  exact computable₂_ack.comp (Computable.const m) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem aux_eq_lem_6822 {α : Type} (f : α → α) {x y z : α} (hz : z = f^[11] x) (hy : y = f^[9] x) : z = f (f y) := by
  subst hz hy
  rfl

theorem computable_lem_812 {G B : ℕ → ℕ} (hB : B = aux_sym_1727 (aux_sym_1727 G)) (h : Computable G) : Computable B := by
  subst hB
  exact aux_sym_1529 _ (aux_sym_1529 _ h)

theorem aux_lem_14718 {G V V' F B : ℕ → ℕ} {k m : ℕ} (small : ∀ b, G b ≤ (ack 4)^[5] b) (hF : F = aux_sym_1727 V) (hV : V = V')
    (hV' : V' = aux_sym_1727^[7] G) (good : aux_sym_8606 V) (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    AuxNs156 k F B := by
  subst hF hV hV' hm hB
  refine ⟨good.aux_sym_1727, fun b => ?_⟩
  rw [← Function.iterate_succ_apply' aux_sym_1727 7, ← Function.iterate_add_apply]
  exact ((aux_le_lem_872 small (k + 8) b).trans (aux_le_lem_1409 _ 5 b)).trans_eq (congrArg (ack _) (Nat.add_comm 5 b))

theorem aux_eq_lem_652 : auxDef_8637 = aux_sym_1727 AuxNs5844.vojtaConstInternal := Eq.refl auxDef_8637

theorem aux_eq_lem_8721 : AuxNs5844.vojtaConstInternal = auxDef_3659 E.aux_sym_9577 aux_sym_10515 := Eq.refl AuxNs5844.vojtaConstInternal

theorem aux_eq_lem_945 : auxDef_3659 = fun B s => aux_sym_1727^[7] (finsetSumDef_54 B s) := Eq.refl auxDef_3659

theorem aux_eq_lem_4497 : auxDef_10187 = aux_sym_1727^[9] fun b => ack (4 * b + 21) (b + 5) := Eq.refl auxDef_10187

theorem aux_lem_2808 {B : ℕ → ℕ} {k m : ℕ} (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    AuxNs156 k auxDef_8637 B :=
  aux_lem_14718 aux_le_lem_1323 aux_eq_lem_652 aux_eq_lem_8721 (congrFun (congrFun aux_eq_lem_945 _) _) aux_lem_12342 hB hm

theorem aux_lem_28685 {V V' B : ℕ → ℕ} (hB : B = aux_sym_1727^[9] fun b => ack (4 * b + 21) (b + 5)) (good : aux_sym_8606 V)
    (hV : V = V') (le : ∀ g, V' g ≤ ack 12 (g + 5)) : aux_sym_8606 B := by
  subst hV
  have h : aux_sym_8606 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((good.2 b).trans (le b)).trans (ack_le_ack (by omega) le_rfl)⟩
  generalize (fun b => ack (4 * b + 21) (b + 5)) = D at hB h
  subst hB
  exact h.aux_sym_9103 9

theorem aux_lem_21267 {G : ℕ → ℕ} (h : aux_sym_8606 G) : AuxNs156 1 G (aux_sym_1727 G) := ⟨h, fun _ => by rw [Function.iterate_one]⟩

theorem aux_eq_lem_3250 : auxDef_2228 = fun g => ack 14 (g + 5) := Eq.refl auxDef_2228

theorem aux_eq_lem_8293 : auxDef_3693 = aux_sym_1727^[11] fun b => ack (4 * b + 21) (b + 5) := Eq.refl auxDef_3693

theorem computable_lem_141 : Computable auxDef_2228 := computable_lem_840 aux_eq_lem_3250

theorem aux_eq_lem_6128 : auxDef_3693 = aux_sym_1727 (aux_sym_1727 auxDef_10187) := aux_eq_lem_6822 aux_sym_1727 aux_eq_lem_8293 aux_eq_lem_4497

theorem computable_lem_826 : Computable auxDef_3693 :=
  computable_lem_812 aux_eq_lem_6128 (computable_lem_288 aux_sym_1529)

theorem aux_lem_8601 : AuxNs156 1 auxDef_8637 auxDef_2228 := aux_lem_2808 aux_eq_lem_3250 (by norm_num)

theorem aux_lem_20451 : aux_sym_8606 auxDef_10187 :=
  aux_lem_28685 aux_eq_lem_4497 aux_lem_12342 aux_eq_lem_8721 aux_le_lem_8476

theorem aux_lem_25264 {G : ℕ → ℕ} (h : aux_sym_8606 G) (all : auxDef_3679 G) : auxDef_8823 (aux_sym_1727 G) :=
  (aux_lem_28149 (aux_lem_21267 h)).2 all.1

theorem aux_lem_24428 : auxDef_8823 (aux_sym_1727 auxDef_10187) := aux_lem_25264 aux_lem_20451 AuxNs2929.aux_lem_30288

theorem aux_lem_22870 : Integral.auxDef_8742 :=
  Integral.of_trace_lem_4 aux_lem_16940 (aux_lem_27956 aux_lem_5960 aux_decl_175) (aux_lem_28119 aux_decl_175)
    aux_decl_175

structure AuxStruct129 (B : ℕ → ℕ) : Prop where
  int : Integral.primeDef_36 (B 0)
  aux_sym_9212 : Integral.numberFieldFinrankLogDef_32 B
  aux_sym_3758 : Integral.auxDef_10317 B
  field : Integral.numberFieldFinrankLogDef_15 B

theorem aux_lem_17822 {G B : ℕ → ℕ} (h : AuxNs156 1 G B) (fibre : auxDef_1089 G) : AuxStruct129 B := by
  obtain ⟨a, b, c⟩ := (aux_lem_22870 _ _ h).1 fibre
  refine ⟨a, b, c, Integral.aux_lem_10124 aux_lem_16940 _ _ h.1 (fun n => ?_) fibre⟩
  have := h.2 n
  rw [Function.iterate_one] at this
  exact (h.1.aux_sym_1554 (by norm_num) n).trans this

theorem aux_decl_426 : AuxStruct129 auxDef_2228 := aux_lem_17822 aux_lem_8601 aux_lem_18364

theorem aux_lem_12847 : Integral.primeDef_36 (auxDef_2228 0) := aux_decl_426.int

theorem aux_lem_13129 : AuxNs874.AuxNs2034 (auxDef_2228 0) :=
  AuxNs874.aux_lem_26024 aux_lem_12847

theorem aux_lem_32465 : Integral.numberFieldFinrankLogDef_32 auxDef_2228 := aux_decl_426.aux_sym_9212

theorem aux_sym_3758 : Integral.auxDef_10317 auxDef_2228 := aux_decl_426.aux_sym_3758

theorem aux_lem_31452 : Integral.numberFieldFinrankLogDef_15 auxDef_2228 := aux_decl_426.field

theorem aux_lem_27804 {G B : ℕ → ℕ} (hB : B = aux_sym_1727 (aux_sym_1727 G)) (h : aux_sym_8606 G) (fibre : auxDef_8823 (aux_sym_1727 G)) :
    Integral.numberFieldFinrankDef_12 B := by
  subst hB
  exact (aux_lem_22870 _ _ (aux_lem_21267 h.aux_sym_1727)).2.1 fibre

theorem aux_lem_26806 : Integral.numberFieldFinrankDef_12 auxDef_3693 :=
  aux_lem_27804 aux_eq_lem_6128 aux_lem_20451 aux_lem_24428

theorem aux_lem_28248 : polyDef_115 ∧ finrankSubmoduleAlgHomDef :=
  aux_lem_19241 aux_lem_5960 aux_decl_175 (aux_lem_28119 aux_decl_175)

end aux_sym_5167.ComputableNs2
