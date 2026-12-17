module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

open Encodable

private theorem aux_eq_lem_4614 (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · change m = (2 * m + 1) / 2
    omega
  · change m + 1 = (2 * m + 1 + 1) / 2
    omega

private theorem computable_lem_519 {α : Type} [Primcodable α] {f : α → ℤ} (hf : Primrec f) :
    Primrec fun a => (f a).natAbs :=
  ((Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)).comp
      (Primrec.encode.comp hf)).of_eq fun a => (aux_eq_lem_4614 (f a)).symm

private def listDef_10 (p : List ℤ × List ℤ) : ℕ :=
  ((p.1 ++ p.2).map Int.natAbs).foldr max 0

private theorem computable_lem_637 : Primrec listDef_10 :=
  (Primrec.list_foldr (Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (computable_lem_519 Primrec.snd).to₂) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

private theorem le_of_list_lem_21 {l : List ℤ} {z : ℤ} (hz : z ∈ l) :
    z.natAbs ≤ (l.map Int.natAbs).foldr max 0 := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hz with rfl | hz
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hz)

private theorem le_of_list_lem_8 {p : List ℤ × List ℤ} {z : ℤ} (hz : z ∈ p.1 ++ p.2) :
    |z| ≤ (listDef_10 p : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le_of_list_lem_21 hz

private theorem le_of_list_lem_15 (p : List ℤ × List ℤ) (i : Fin p.1.length) :
    |p.1.get i| ≤ (listDef_10 p : ℤ) :=
  le_of_list_lem_8 (List.mem_append_left _ (List.get_mem _ _))

private theorem le_of_list_lem_6 (p : List ℤ × List ℤ) (i : ℕ) :
    |p.2.getD i 0| ≤ (listDef_10 p : ℤ) := by
  by_cases hi : i < p.2.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact le_of_list_lem_8 (List.mem_append_right _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (by omega), abs_zero]
    exact Int.natCast_nonneg _

private def listDef_48 (p : List ℤ × List ℤ) : ℕ → Bool
  | 0 => decide (recSeqList_2 p.1 p.2 0 = 0)
  | n + 1 => listDef_48 p n || decide (recSeqList_2 p.1 p.2 (n + 1) = 0)

private theorem iff_of_list_lem_12 (p : List ℤ × List ℤ) (n : ℕ) :
    listDef_48 p n = true ↔ ∃ k ≤ n, recSeqList_2 p.1 p.2 k = 0 := by
  induction n with
  | zero =>
    rw [listDef_48, decide_eq_true_iff]
    exact ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨k, hk, h⟩ => by rwa [Nat.le_zero.1 hk] at h⟩
  | succ n ih =>
    rw [listDef_48, Bool.or_eq_true, ih, decide_eq_true_iff]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n + 1, le_rfl, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact Or.inl ⟨k, by omega, h⟩
      · exact Or.inr h

private theorem computable_eq_zero_lem {α : Type} [Primcodable α] {f : α → ℤ}
    (hf : Computable f) : Computable fun a => decide (f a = 0) :=
  ((Primrec.eq.decide : Primrec₂ fun a b : ℤ => decide (a = b)).to_comp.comp hf
    (Computable.const 0)).of_eq fun _ => decide_eq_decide.2 Iff.rfl

private theorem computable_list_lem_10 (hu : computableListDef_2) :
    Computable fun x : (List ℤ × List ℤ) × ℕ => listDef_48 x.1 x.2 := by
  have hu' : Computable fun q : (List ℤ × List ℤ) × ℕ => recSeqList_2 q.1.1 q.1.2 q.2 := hu
  have hd := computable_eq_zero_lem hu'
  have h0 : Computable fun x : (List ℤ × List ℤ) × ℕ => decide (recSeqList_2 x.1.1 x.1.2 0 = 0) :=
    (hd.comp (Computable.fst.pair (Computable.const 0))).of_eq fun _ => rfl
  have hz : Computable fun y : ((List ℤ × List ℤ) × ℕ) × (ℕ × Bool) =>
      decide (recSeqList_2 y.1.1.1 y.1.1.2 (y.2.1 + 1) = 0) :=
    (hd.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))).of_eq fun _ => rfl
  have hs : Computable₂ fun (x : (List ℤ × List ℤ) × ℕ) (y : ℕ × Bool) =>
      (y.2 || decide (recSeqList_2 x.1.1 x.1.2 (y.1 + 1) = 0)) :=
    ((Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd) hz).of_eq fun _ => rfl).to₂
  refine (Computable.nat_rec Computable.snd h0 hs).of_eq ?_
  rintro ⟨p, n⟩
  induction n with
  | zero => exact (listDef_48.eq_1 p).symm
  | succ n ih =>
    rw [listDef_48.eq_2, ← ih]

theorem aux_lem_19469 : computableDef_73 := by
  intro hu B hB hbound
  unfold SkolemDecidableInternal
  rw [ComputablePred.computable_iff]
  have aux_sym_7917 : Computable fun p : List ℤ × List ℤ => B p.1.length (listDef_10 p) :=
    (hB.comp (Computable.list_length.comp Computable.fst) computable_lem_637.to_comp).of_eq
      fun _ => rfl
  refine ⟨fun p => listDef_48 p (B p.1.length (listDef_10 p)),
    ((computable_list_lem_10 hu).comp (Computable.id.pair aux_sym_7917)).of_eq fun _ => rfl, ?_⟩
  funext p
  refine propext ⟨fun h => (iff_of_list_lem_12 p _).2 ?_, fun h => ?_⟩
  · exact hbound p.1.length (listDef_10 p) (fun i => p.1.get i) (fun i => p.2.getD i 0)
      (le_of_list_lem_15 p) (fun i => le_of_list_lem_6 p i) h
  · obtain ⟨k, -, hk⟩ := (iff_of_list_lem_12 p _).1 h
    exact ⟨k, hk⟩

end aux_sym_5167.AuxNs191.AuxNs380
