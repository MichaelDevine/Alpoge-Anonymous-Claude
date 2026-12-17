module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

open Encodable

private lemma aux_eq_lem_15131 (z : ℤ) :
    encode (Equiv.intEquivNatSumNat z) = encode z := by
  cases z <;> rfl

private lemma computable_lem_780 : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => (aux_eq_lem_15131 z).symm)

private lemma computable_lem_298 :
    Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by
    rw [← aux_eq_lem_15131, Equiv.apply_symm_apply])

private def auxDef_10605 (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

private def auxDef_4263 (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private lemma computable_lem_757 : Primrec auxDef_10605 := by
  refine (Primrec.sumCasesOn computable_lem_780
    (Primrec.pair Primrec.snd (Primrec.const 0)).to₂
    (Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂).of_eq fun z => ?_
  cases z with
  | ofNat n => change (n, 0) = (n, (-(n : ℤ)).toNat); simp
  | negSucc n => rfl

private lemma computable_lem_216 : Primrec auxDef_4263 := by
  have hle : PrimrecPred fun p : ℕ × ℕ => p.2 ≤ p.1 :=
    Primrec.nat_le.comp Primrec.snd Primrec.fst
  refine (Primrec.ite hle
    (computable_lem_298.comp
      (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)))
    (computable_lem_298.comp
      (Primrec.sumInr.comp (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))))).of_eq ?_
  rintro ⟨a, b⟩
  simp only [auxDef_4263]
  split_ifs with h
  · change ((a - b : ℕ) : ℤ) = _
    push_cast [h]
    ring
  · change Int.negSucc (b - a - 1) = _
    rw [Int.negSucc_eq]
    push_cast [show 1 ≤ b - a by omega, show a ≤ b by omega]
    ring

private lemma computable_lem_198 : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h1 := computable_lem_757.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := computable_lem_757.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (computable_lem_216.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
    (Primrec.nat_add.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [auxDef_4263, auxDef_10605]
  push_cast
  linear_combination hz + hw

private lemma computable_lem_111 : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h1 := computable_lem_757.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := computable_lem_757.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (computable_lem_216.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.snd.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.fst.comp h2))))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [auxDef_4263, auxDef_10605]
  push_cast
  linear_combination ((w.toNat : ℤ) - ((-w).toNat : ℤ)) * hz + z * hw

private lemma computable_list_lem_34 : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (computable_lem_198.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private def listSumDef_9 (c w : List ℤ) : ℤ :=
  ((List.range c.length).map fun j => c.getD j 0 * w.getD (c.length - 1 - j) 0).sum

private def listDef_40 (c w : List ℤ) : List ℤ := w.tail ++ [listSumDef_9 c w]

private def listDef_30 (c u0 : List ℤ) : List ℤ :=
  (List.range c.length).map fun i => u0.getD i 0

private def listDef_74 (c u0 : List ℤ) (k : ℕ) : ℤ :=
  ((listDef_40 c)^[k] (listDef_30 c u0)).getD 0 0

private lemma list_sum_eq_lem_7 (c : List ℤ) (s : Fin c.length → ℤ) :
    listSumDef_9 c (List.ofFn s) = ∑ i : Fin c.length, c.get i * s (Fin.rev i) := by
  rw [← List.sum_ofFn, listSumDef_9]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.rev, h1,
    show c.length - 1 - j < c.length by omega, show c.length - (j + 1) = c.length - 1 - j by omega]

private lemma list_eq_lem_3 (c : List ℤ) (hN : 0 < c.length) (s : Fin c.length → ℤ) :
    List.ofFn (recStep_2 c.length (fun i => c.get i) s) = listDef_40 c (List.ofFn s) := by
  simp only [listDef_40]
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn, recStep_2]
  split_ifs with h <;> dsimp only at h
  · rw [List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp [list_sum_eq_lem_7]

private lemma list_lem_8 (c : List ℤ) (hN : 0 < c.length) (k : ℕ)
    (s : Fin c.length → ℤ) :
    (listDef_40 c)^[k] (List.ofFn s) =
      List.ofFn ((recStep_2 c.length (fun i => c.get i))^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      list_eq_lem_3 c hN]

private lemma aux_sym_7698 (k : ℕ) :
    (listDef_40 [])^[k] [] = [] ∨ (listDef_40 [])^[k] [] = [0] := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    right
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> rfl

private lemma eq_of_list_lem_15 (c u0 : List ℤ) (k : ℕ) :
    listDef_74 c u0 k = recSeqList_2 c u0 k := by
  rcases Nat.eq_zero_or_pos c.length with h | hN
  · obtain rfl := List.length_eq_zero_iff.1 h
    have : listDef_30 [] u0 = [] := rfl
    rw [listDef_74, this, recSeqList_2, recSeq_2]
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte]
    rcases aux_sym_7698 k with h' | h' <;> rw [h'] <;> rfl
  · have h_step_18679 : listDef_30 c u0 = List.ofFn fun i : Fin c.length => u0.getD i 0 := by
      apply List.ext_getElem (by simp [listDef_30])
      intro j h1 h2
      simp [listDef_30]
    rw [listDef_74, h_step_18679, list_lem_8 c hN, recSeqList_2, recSeq_2]
    simp [List.getD_eq_getElem?_getD, hN]

private lemma computable_lem_41 : Primrec₂ listSumDef_9 := by
  have hN : Primrec fun p : List ℤ × List ℤ => p.1.length := Primrec.list_length.comp Primrec.fst
  have h_step_12338 : Primrec₂ fun (p : List ℤ × List ℤ) (j : ℕ) =>
      p.1.getD j 0 * p.2.getD (p.1.length - 1 - j) 0 :=
    computable_lem_111.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hN.comp Primrec.fst) (Primrec.const 1))
          Primrec.snd))
  exact computable_list_lem_34.comp (Primrec.list_map (Primrec.list_range.comp hN) h_step_12338)

private lemma computable_lem_866 : Primrec₂ listDef_40 :=
  Primrec.list_concat.comp (Primrec.list_tail.comp Primrec.snd) computable_lem_41

private lemma computable_lem_678 : Primrec₂ listDef_30 :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private lemma computable_list_lem_4 :
    Primrec fun q : (List ℤ × List ℤ) × ℕ => listDef_74 q.1.1 q.1.2 q.2 :=
  (Primrec.list_getD 0).comp
    (Primrec.nat_iterate Primrec.snd
      (computable_lem_678.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (computable_lem_866.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    (Primrec.const 0)

theorem aux_lem_21258 : computableListDef_2 :=
  (computable_list_lem_4.of_eq fun q => eq_of_list_lem_15 q.1.1 q.1.2 q.2).to_comp

end aux_sym_5167.AuxNs191.AuxNs380
