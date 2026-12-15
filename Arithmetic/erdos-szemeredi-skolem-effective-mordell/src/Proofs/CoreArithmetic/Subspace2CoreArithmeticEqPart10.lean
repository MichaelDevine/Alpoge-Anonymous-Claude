module
public import Proofs.ArtinGalois.Subspace2SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic2.Roth.Subspace2

open Encodable

private lemma core_arithmetic_eq_lem_23406 (z : ℤ) :
    encode (Equiv.intEquivNatSumNat z) = encode z := by
  cases z <;> rfl

private lemma core_arithmetic_eq_lem_22646 : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => (core_arithmetic_eq_lem_23406 z).symm)

private lemma core_arithmetic_prop_lem_1384 :
    Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by
    rw [← core_arithmetic_eq_lem_23406, Equiv.apply_symm_apply])

private def coreArithmeticDef_2212 (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

private def coreArithmeticDef_898 (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private lemma abs_eq_lem_1338 : Primrec coreArithmeticDef_2212 := by
  refine (Primrec.sumCasesOn core_arithmetic_eq_lem_22646
    (Primrec.pair Primrec.snd (Primrec.const 0)).to₂
    (Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂).of_eq fun z => ?_
  cases z with
  | ofNat n => change (n, 0) = (n, (-(n : ℤ)).toNat); simp
  | negSucc n => rfl

private lemma core_arithmetic_le_lem_1764 : Primrec coreArithmeticDef_898 := by
  have hle : PrimrecPred fun p : ℕ × ℕ => p.2 ≤ p.1 :=
    Primrec.nat_le.comp Primrec.snd Primrec.fst
  refine (Primrec.ite hle
    (core_arithmetic_prop_lem_1384.comp
      (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)))
    (core_arithmetic_prop_lem_1384.comp
      (Primrec.sumInr.comp (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))))).of_eq ?_
  rintro ⟨a, b⟩
  simp only [coreArithmeticDef_898]
  split_ifs with h
  · change ((a - b : ℕ) : ℤ) = _
    push_cast [h]
    ring
  · change Int.negSucc (b - a - 1) = _
    rw [Int.negSucc_eq]
    push_cast [show 1 ≤ b - a by omega, show a ≤ b by omega]
    ring

private lemma core_arithmetic_eq_lem_6058 : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h1 := abs_eq_lem_1338.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := abs_eq_lem_1338.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (core_arithmetic_le_lem_1764.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
    (Primrec.nat_add.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [coreArithmeticDef_898, coreArithmeticDef_2212]
  push_cast
  linear_combination hz + hw

private lemma core_arithmetic_eq_lem_3420 : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h1 := abs_eq_lem_1338.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := abs_eq_lem_1338.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (core_arithmetic_le_lem_1764.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.snd.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.fst.comp h2))))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [coreArithmeticDef_898, coreArithmeticDef_2212]
  push_cast
  linear_combination ((w.toNat : ℤ) - ((-w).toNat : ℤ)) * hz + z * hw

private lemma core_arithmetic_lt_lem_898 : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (core_arithmetic_eq_lem_6058.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private def coreArithmeticDef_2150 (c w : List ℤ) : ℤ :=
  ((List.range c.length).map fun j => c.getD j 0 * w.getD (c.length - 1 - j) 0).sum

private def coreArithmeticDef_1204 (c w : List ℤ) : List ℤ := w.tail ++ [coreArithmeticDef_2150 c w]

private def coreArithmeticDef_874 (c u0 : List ℤ) : List ℤ :=
  (List.range c.length).map fun i => u0.getD i 0

private def sumDef_492 (c u0 : List ℤ) (k : ℕ) : ℤ :=
  ((coreArithmeticDef_1204 c)^[k] (coreArithmeticDef_874 c u0)).getD 0 0

private lemma core_arithmetic_prop_of_sum_lem_44 (c : List ℤ) (s : Fin c.length → ℤ) :
    coreArithmeticDef_2150 c (List.ofFn s) = ∑ i : Fin c.length, c.get i * s (Fin.rev i) := by
  rw [← List.sum_ofFn, coreArithmeticDef_2150]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.rev, h1,
    show c.length - 1 - j < c.length by omega, show c.length - (j + 1) = c.length - 1 - j by omega]

private lemma core_arithmetic_eq_lem_1538 (c : List ℤ) (hN : 0 < c.length) (s : Fin c.length → ℤ) :
    List.ofFn (recStep c.length (fun i => c.get i) s) = coreArithmeticDef_1204 c (List.ofFn s) := by
  simp only [coreArithmeticDef_1204]
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn, recStep]
  split_ifs with h <;> dsimp only at h
  · rw [List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp [core_arithmetic_prop_of_sum_lem_44]

private lemma core_arithmetic_eq_lem_11248 (c : List ℤ) (hN : 0 < c.length) (k : ℕ)
    (s : Fin c.length → ℤ) :
    (coreArithmeticDef_1204 c)^[k] (List.ofFn s) =
      List.ofFn ((recStep c.length (fun i => c.get i))^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      core_arithmetic_eq_lem_1538 c hN]

private lemma core_arithmetic_eq_lem_17814 (k : ℕ) :
    (coreArithmeticDef_1204 [])^[k] [] = [] ∨ (coreArithmeticDef_1204 [])^[k] [] = [0] := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    right
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> rfl

private lemma core_arithmetic_eq_lem_1866 (c u0 : List ℤ) (k : ℕ) :
    sumDef_492 c u0 k = recSeqList c u0 k := by
  rcases Nat.eq_zero_or_pos c.length with h | hN
  · obtain rfl := List.length_eq_zero_iff.1 h
    have : coreArithmeticDef_874 [] u0 = [] := rfl
    rw [sumDef_492, this, recSeqList, recSeq]
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte]
    rcases core_arithmetic_eq_lem_17814 k with h' | h' <;> rw [h'] <;> rfl
  · have h_eq_zero_hyp_48 : coreArithmeticDef_874 c u0 = List.ofFn fun i : Fin c.length => u0.getD i 0 := by
      apply List.ext_getElem (by simp [coreArithmeticDef_874])
      intro j h1 h2
      simp [coreArithmeticDef_874]
    rw [sumDef_492, h_eq_zero_hyp_48, core_arithmetic_eq_lem_11248 c hN, recSeqList, recSeq]
    simp [List.getD_eq_getElem?_getD, hN]

private lemma core_arithmetic_eq_lem_1292 : Primrec₂ coreArithmeticDef_2150 := by
  have hN : Primrec fun p : List ℤ × List ℤ => p.1.length := Primrec.list_length.comp Primrec.fst
  have h_abs_hyp_36 : Primrec₂ fun (p : List ℤ × List ℤ) (j : ℕ) =>
      p.1.getD j 0 * p.2.getD (p.1.length - 1 - j) 0 :=
    core_arithmetic_eq_lem_3420.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hN.comp Primrec.fst) (Primrec.const 1))
          Primrec.snd))
  exact core_arithmetic_lt_lem_898.comp (Primrec.list_map (Primrec.list_range.comp hN) h_abs_hyp_36)

private lemma core_arithmetic_eq_lem_25540 : Primrec₂ coreArithmeticDef_1204 :=
  Primrec.list_concat.comp (Primrec.list_tail.comp Primrec.snd) core_arithmetic_eq_lem_1292

private lemma core_arithmetic_eq_lem_19952 : Primrec₂ coreArithmeticDef_874 :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private lemma core_arithmetic_eq_lem_3518 :
    Primrec fun q : (List ℤ × List ℤ) × ℕ => sumDef_492 q.1.1 q.1.2 q.2 :=
  (Primrec.list_getD 0).comp
    (Primrec.nat_iterate Primrec.snd
      (core_arithmetic_eq_lem_19952.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (core_arithmetic_eq_lem_25540.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    (Primrec.const 0)

theorem core_arithmetic_eq_lem_16404 : IsComputableEqPred16 :=
  (core_arithmetic_eq_lem_3518.of_eq fun q => core_arithmetic_eq_lem_1866 q.1.1 q.1.2 q.2).to_comp

end Arithmetic2.Roth.Subspace2
