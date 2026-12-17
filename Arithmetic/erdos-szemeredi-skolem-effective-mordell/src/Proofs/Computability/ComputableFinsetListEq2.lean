import Proofs.NumberField.NumberFieldPolyFinrank11
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Encodable

section Integers

variable {α : Type} [Primcodable α]

private theorem aux_eq_lem_3463 (m : ℕ) : encode (Int.ofNat m) = 2 * m := rfl

private theorem aux_eq_lem_10892 (m : ℕ) : encode (Int.negSucc m) = 2 * m + 1 := rfl

private theorem aux_eq_zero_lem_1979 (z : ℤ) :
    z.toNat = if encode z % 2 = 0 then encode z / 2 else 0 := by
  rcases z with m | m
  · change m = if 2 * m % 2 = 0 then 2 * m / 2 else 0
    split_ifs <;> omega
  · change 0 = if (2 * m + 1) % 2 = 0 then (2 * m + 1) / 2 else 0
    split_ifs <;> omega

private theorem aux_eq_lem_4614 (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · change m = (2 * m + 1) / 2
    omega
  · change m + 1 = (2 * m + 1 + 1) / 2
    omega

private theorem aux_le_lem_7133 (a b : ℕ) :
    encode ((a : ℤ) - b) = if b ≤ a then 2 * (a - b) else 2 * (b - a) - 1 := by
  split_ifs with h
  · have e : (a : ℤ) - b = Int.ofNat (a - b) := by rw [Int.ofNat_eq_natCast]; omega
    rw [e, aux_eq_lem_3463]
  · have e : (a : ℤ) - b = Int.negSucc (b - a - 1) := by rw [Int.negSucc_eq]; omega
    rw [e, aux_eq_lem_10892]
    omega

private theorem computable_lem_577 {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).toNat :=
  ((Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).comp (Primrec.encode.comp hf)).of_eq fun a =>
    (aux_eq_zero_lem_1979 (f a)).symm

private theorem computable_lem_519 {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).natAbs :=
  ((Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)).comp
      (Primrec.encode.comp hf)).of_eq fun a => (aux_eq_lem_4614 (f a)).symm

private theorem computable_lem_267 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a : ℤ) - g a :=
  Primrec.encode_iff.1 ((Primrec.ite (Primrec.nat_le.comp hg hf)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hf hg))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hg hf))
      (Primrec.const 1))).of_eq fun _ => (aux_le_lem_7133 _ _).symm)

private theorem aux_eq_lem_10018 (z : ℤ) : z = (z.toNat : ℤ) - ((z.natAbs - z.toNat : ℕ) : ℤ) := by
  omega

private theorem computable_lem_665 {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a := by
  refine (computable_lem_267
    (Primrec.nat_add.comp (computable_lem_577 hf) (computable_lem_577 hg))
    (Primrec.nat_add.comp (Primrec.nat_sub.comp (computable_lem_519 hf) (computable_lem_577 hf))
      (Primrec.nat_sub.comp (computable_lem_519 hg) (computable_lem_577 hg)))).of_eq fun a => ?_
  conv_rhs => rw [aux_eq_lem_10018 (f a), aux_eq_lem_10018 (g a)]
  push_cast
  ring

private theorem computable_lem_184 {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a := by
  have hpf := computable_lem_577 hf
  have hpg := computable_lem_577 hg
  have aux_sym_6672 := Primrec.nat_sub.comp (computable_lem_519 hf) hpf
  have hng := Primrec.nat_sub.comp (computable_lem_519 hg) hpg
  refine (computable_lem_267
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hpg) (Primrec.nat_mul.comp aux_sym_6672 hng))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hng) (Primrec.nat_mul.comp aux_sym_6672 hpg))).of_eq
    fun a => ?_
  conv_rhs => rw [aux_eq_lem_10018 (f a), aux_eq_lem_10018 (g a)]
  push_cast
  ring

private theorem computable_le_lem_11 {f : α → ℤ} (hf : Primrec f) :
    Primrec fun a => decide (0 ≤ f a) :=
  (Primrec.eq.decide.comp (computable_lem_519 hf) (computable_lem_577 hf)).of_eq fun a =>
    decide_eq_decide.mpr (by constructor <;> intro h <;> omega)

end Integers

section Lists

private theorem computable_sum_lem_3 : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (computable_lem_665 (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private theorem list_sum_lem_3 (a w : List ℤ) : (List.zipWith (· * ·) a w).sum =
    ((List.range a.length).map fun i => a.getI i * w.getI i).sum := by
  induction a generalizing w with
  | nil => simp
  | cons x a ih =>
    cases w with
    | nil => simp [List.range_succ_eq_map, Function.comp_def]
    | cons y w => simp [List.range_succ_eq_map, ih w, Function.comp_def]

private theorem computable_lem_653 :
    Primrec fun y : List ℤ × List ℤ => (List.zipWith (· * ·) y.1 y.2).sum :=
  (computable_sum_lem_3.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (computable_lem_184 (Primrec.list_getI.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.list_getI.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)).of_eq
    fun y => (list_sum_lem_3 y.1 y.2).symm

private theorem computable_list_lem_16 :
    Primrec fun y : List ℤ × List ℤ => aux_sym_9667 y.1 y.2 :=
  (Primrec.list_append.comp (Primrec.list_tail.comp Primrec.snd)
    (Primrec.list_cons.comp computable_lem_653 (Primrec.const []))).of_eq fun _ => rfl

private theorem eq_of_list_lem_61 (l : List ℤ) : l.headI = l.headD 0 := by
  cases l <;> rfl

theorem computable_list_lem_7 :
    Primrec fun x : (List ℤ × List ℤ) × ℕ => aux_sym_9754 x.1.1 x.1.2 x.2 :=
  (Primrec.list_headI.comp (Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
    (computable_list_lem_16.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)).to₂)).of_eq
    fun _ => eq_of_list_lem_61 _

theorem computable_list_lem_21 :
    Primrec fun p : List ℤ × List ℤ => listDef_12 p.1 p.2 :=
  (Primrec.list_foldr (Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (computable_lem_519 Primrec.snd).to₂) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

def listDef_56 (p : List ℤ × List ℤ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1)).foldr
    (fun m b => (decide (m < lo) || decide (0 ≤ aux_sym_9754 p.1 p.2 m)) && b) true

theorem computable_list_lem_35 :
    Primrec fun x : (List ℤ × List ℤ) × (ℕ × ℕ) => listDef_56 x.1 x.2.1 x.2.2 :=
  (Primrec.list_foldr
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const true)
    (Primrec.and.comp
      (Primrec.or.comp
        (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (computable_le_lem_11 (computable_list_lem_7.comp
          ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)))))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

theorem iff_of_list_lem_4 (p : List ℤ × List ℤ) (lo hi : ℕ) :
    listDef_56 p lo hi = true ↔ ∀ m, lo ≤ m → m ≤ hi → 0 ≤ aux_sym_9754 p.1 p.2 m := by
  have key : ∀ l : List ℕ, l.foldr
      (fun m b => (decide (m < lo) || decide (0 ≤ aux_sym_9754 p.1 p.2 m)) && b) true =
      true ↔ ∀ m ∈ l, lo ≤ m → 0 ≤ aux_sym_9754 p.1 p.2 m := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.foldr_cons, Bool.and_eq_true, ih, List.forall_mem_cons, Bool.or_eq_true,
        decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact ⟨fun h'' => absurd h'' (by omega), h'⟩
        · exact ⟨fun _ => h, h'⟩
      · rintro ⟨h, h'⟩
        refine ⟨?_, h'⟩
        by_cases hy : y < lo
        · exact Or.inl hy
        · exact Or.inr (h (by omega))
  rw [listDef_56, key]
  simp only [List.mem_range]
  exact ⟨fun h m h1 h2 => h m (by omega) h1, fun h m h1 h2 => h m h2 (by omega)⟩

end Lists

section Window

variable (a init : List ℤ)

private theorem aux_eq_lem_13832 (hk : 0 < init.length) (m : ℕ) :
    ((aux_sym_9667 a)^[m] init).length = init.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', aux_sym_9667, List.length_append, List.length_tail, ih,
      List.length_singleton]
    omega

private theorem aux_lt_lem_540 (hk : 0 < init.length) :
    ∀ i m, i < init.length →
      ((aux_sym_9667 a)^[m] init).getI i = aux_sym_9754 a init (m + i) := by
  intro i
  induction i with
  | zero =>
    intro m _
    rw [add_zero, aux_sym_9754, ← eq_of_list_lem_61]
    cases (aux_sym_9667 a)^[m] init <;> rfl
  | succ i ih =>
    intro m hi
    have hlen := aux_eq_lem_13832 a init hk m
    rw [show m + (i + 1) = m + 1 + i by omega, ← ih (m + 1) (by omega),
      Function.iterate_succ_apply', aux_sym_9667]
    generalize (aux_sym_9667 a)^[m] init = w at hlen ⊢
    cases w with
    | nil => simp at hlen; omega
    | cons x w =>
      simp only [List.length_cons] at hlen
      rw [List.tail_cons, List.getI_cons_succ, List.getI_append _ _ _ (by omega)]

private theorem list_eq_lem_4 (d : ℤ) :
    ∀ l : List ℤ, (l ++ [d]).getI l.length = d := by
  intro l
  induction l <;> simp_all

private theorem list_sum_eq_lem_12 (g : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem aux_lem_12495 (hlen : init.length = a.length) (hk : 0 < a.length) :
    SatisfiesIntegerRecurrence (fun i : Fin a.length => a.get i) (aux_sym_9754 a init) := by
  intro m
  have hk' : 0 < init.length := hlen ▸ hk
  have hw := aux_eq_lem_13832 a init hk' m
  rw [show m + a.length = m + 1 + (init.length - 1) by omega,
    ← aux_lt_lem_540 a init hk' _ _ (by omega), Function.iterate_succ_apply',
    aux_sym_9667]
  have ht : ((aux_sym_9667 a)^[m] init).tail.length = init.length - 1 := by
    rw [List.length_tail, hw]
  rw [← ht, list_eq_lem_4, list_sum_lem_3, list_sum_eq_lem_12, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getI_eq_getElem _ i.2, aux_lt_lem_540 a init hk' _ _ (by omega)]
  rfl

private theorem aux_eq_zero_lem_388 (m : ℕ) : aux_sym_9754 [] [] m = 0 := by
  have key : ∀ m, (aux_sym_9667 [])^[m] [] = [] ∨ (aux_sym_9667 [])^[m] [] = [0] := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> simp [h, aux_sym_9667]
  rcases key m with h | h <;> simp [aux_sym_9754, h]

private theorem aux_le_lem_3208 {z : ℤ} (hz : z ∈ a ++ init) :
    |z| ≤ (listDef_12 a init : ℤ) := by
  have key : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro x hx
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih x hx)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast key _ _ (List.mem_map_of_mem hz)

end Window

theorem aux_lem_14452 : listDef_73 := by
  intro a init hs
  refine ⟨?_, hs.2, fun i => ?_, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos a.length with h | h
    · have ha : a = [] := List.length_eq_zero_iff.1 h
      have hi : init = [] := List.length_eq_zero_iff.1 (hs.1.trans h)
      subst ha hi
      intro m
      simp [aux_eq_zero_lem_388]
    · exact aux_lem_12495 a init hs.1 h
  · exact aux_le_lem_3208 a init (List.mem_append_left _ (List.get_mem a i))
  · have hk : 0 < init.length := by have := hs.1; omega
    have hi' : i < init.length := by have := hs.1; omega
    have e := aux_lt_lem_540                a init hk i 0 hi'
    rw [Function.iterate_zero_apply, zero_add, List.getI_eq_getElem _ hi'] at e
    rw [← e]
    exact aux_le_lem_3208 a init             (List.mem_append_right _ (List.getElem_mem hi'))

end aux_sym_5167.AuxNs191.AuxNs80
