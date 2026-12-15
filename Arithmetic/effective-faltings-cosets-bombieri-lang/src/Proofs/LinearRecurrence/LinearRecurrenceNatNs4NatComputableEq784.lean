import Mathlib.Computability.Partrec
import Proofs.CoreArithmetic.LinearRecurrenceNatNs10PolynomialRings846

namespace ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs4

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_eq_lem_784 : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_eq_lem_1150 (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_eq_lem_1030 {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_eq_lem_1032 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_eq_lem_90 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_eq_lem_1074 {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_eq_lem_1096 : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_eq_lem_790 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_eq_lem_1208 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_eq_lem_1074 Primrec.nat_mul (computable_eq_lem_1096
      (computable_eq_lem_1032 Computable.snd)) (computable_eq_lem_90 Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_eq_lem_1048 : Computable fun a => f a + g a :=
  computable_eq_lem_1074 Primrec.nat_add hf hg

@[fun_prop] theorem computable_eq_lem_326 : Computable fun a => f a - g a :=
  computable_eq_lem_1074 Primrec.nat_sub hf hg

@[fun_prop] theorem computable_eq_lem_1212 : Computable fun a => f a * g a :=
  computable_eq_lem_1074 Primrec.nat_mul hf hg

@[fun_prop] theorem computable_eq_lem_512 : Computable fun a => f a ^ g a :=
  computable_eq_lem_1074 (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_eq_lem_1300 {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_eq_lem_90 Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem linear_recurrence_prop_of_computable_lem_4 {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_eq_lem_848 : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_eq_lem_1154 : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_eq_lem_742 {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_eq_lem_1032 Computable.snd))
      (computable_eq_lem_90 Computable.snd)
      (hh.comp ((computable_eq_lem_1032 Computable.fst).pair
        ((computable_eq_lem_90 (computable_eq_lem_90 Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_eq_lem_848 hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_eq_lem_484 {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_eq_lem_742 (computable_eq_lem_1154 hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_eq_lem_90 Computable.snd).pair
      (computable_eq_lem_1032 Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_eq_lem_338 {h : α → β → σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_eq_lem_484 hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (linear_recurrence_prop_of_computable_lem_4 (computable_eq_lem_90 Computable.snd)
      (hh.comp (Computable.fst.pair (computable_eq_lem_1032 Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_eq_lem_356 {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_eq_lem_484 hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs4

section

namespace ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs10

open Encodable
variable {α : Type*} [Primcodable α]

theorem linear_recurrence_eq_lem_268 (n : ℕ) : encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  simp only [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.trans_apply,
    Equiv.natSumNatEquivNat_apply, Equiv.coe_fn_mk, Sum.elim_inl]

theorem linear_recurrence_eq_lem_666 (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]

theorem linear_recurrence_eq_lem_102 : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.1 (Primrec.nat_double.of_eq fun n => (linear_recurrence_eq_lem_268 n).symm)

theorem linear_recurrence_eq_lem_840 : Primrec Int.negSucc :=
  Primrec.encode_iff.1 (Primrec.nat_double_succ.of_eq fun n => (linear_recurrence_eq_lem_666 n).symm)

theorem linear_recurrence_eq_lem_558 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a : ℤ) - (g a : ℤ)) := by
  have h : Primrec (fun a => if g a ≤ f a then ((f a - g a : ℕ) : ℤ)
      else Int.negSucc (g a - f a - 1)) :=
    Primrec.ite (Primrec.nat_le.comp hg hf) (linear_recurrence_eq_lem_102.comp (Primrec.nat_sub.comp hf hg))
      (linear_recurrence_eq_lem_840.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hg hf)
        (Primrec.const 1)))
  refine h.of_eq fun a => ?_
  split_ifs <;> omega

theorem computable_eq_lem_1336 : Primrec polynomialRingsDef_846 :=
  Primrec.list_map (Primrec.list_range.comp Primrec.nat_double_succ)
    (Primrec₂.mk (linear_recurrence_eq_lem_558 Primrec.snd Primrec.fst))

end ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs10

namespace ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs2

attribute [fun_prop] Computable
variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_eq_lem_916 : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_eq_lem_540 (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_eq_lem_566 {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_eq_lem_560 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_eq_lem_964 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_eq_lem_232 {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_eq_lem_1020 : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_eq_lem_1118 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_eq_lem_1200 : Computable fun a => LinearRecurrenceNatNs10.polynomialRingsDef_846 (f a) :=
  LinearRecurrenceNatNs10.computable_eq_lem_1336.to_comp.comp hf

@[fun_prop] theorem computable_eq_lem_900 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_eq_lem_232 Primrec.nat_mul (computable_eq_lem_1020 (computable_eq_lem_560 Computable.snd))
      (computable_eq_lem_964 Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_eq_lem_818 : Computable fun a => f a + g a :=
  computable_eq_lem_232 Primrec.nat_add hf hg

@[fun_prop] theorem computable_eq_lem_1218 : Computable fun a => f a * g a :=
  computable_eq_lem_232 Primrec.nat_mul hf hg

@[fun_prop] theorem computable_eq_lem_1184 : Computable fun a => f a ^ g a :=
  computable_eq_lem_232 (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_eq_lem_994 {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_eq_lem_964 Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem linear_recurrence_prop_of_computable_lem_2 {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_eq_lem_578 (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg

@[fun_prop] theorem computable_eq_lem_154 : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_eq_lem_282 : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_eq_lem_236 {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_eq_lem_560 Computable.snd))
      (computable_eq_lem_964 Computable.snd)
      (hh.comp ((computable_eq_lem_560 Computable.fst).pair
        ((computable_eq_lem_964 (computable_eq_lem_964 Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_eq_lem_154 hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_eq_lem_1240 {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_eq_lem_236 (computable_eq_lem_282 hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_eq_lem_964 Computable.snd).pair
      (computable_eq_lem_560 Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_eq_lem_128 {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_eq_lem_1240 hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (linear_recurrence_prop_of_computable_lem_2 (computable_eq_lem_964 Computable.snd)
      (hh.comp (Computable.fst.pair (computable_eq_lem_560 Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_eq_lem_300 {h : α → β → List σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (computable_eq_lem_1240 hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (computable_eq_lem_578 (hh.comp (Computable.fst.pair (computable_eq_lem_560 Computable.snd)))
      (computable_eq_lem_964 Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_eq_lem_386 {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_eq_lem_1240 hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs2

namespace ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs10

open WithZero Module

theorem computable_eq_lem_380 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

end ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs10

end
