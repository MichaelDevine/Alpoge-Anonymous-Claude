import Mathlib.Computability.Partrec
import Proofs.Matrix.MatrixComplexComputable2

namespace aux_sym_4781.AuxNs25.ComputableListNs

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_lem_509 : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_lem_771 (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_lem_661 {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_lem_663 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_lem_32 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_lem_700 {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_lem_719 : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_list_lem_19 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_lem_802 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_lem_700 Primrec.nat_mul (computable_lem_719
      (computable_lem_663 Computable.snd)) (computable_lem_32 Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_lem_674 : Computable fun a => f a + g a :=
  computable_lem_700 Primrec.nat_add hf hg

@[fun_prop] theorem computable_lem_190 : Computable fun a => f a - g a :=
  computable_lem_700 Primrec.nat_sub hf hg

@[fun_prop] theorem computable_lem_804 : Computable fun a => f a * g a :=
  computable_lem_700 Primrec.nat_mul hf hg

@[fun_prop] theorem computable_lem_321 : Computable fun a => f a ^ g a :=
  computable_lem_700 (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_lem_852 {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_lem_32 Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computable_lem_324 {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_lem_544 : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_lem_775 : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_lem_486 {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_lem_663 Computable.snd))
      (computable_lem_32 Computable.snd)
      (hh.comp ((computable_lem_663 Computable.fst).pair
        ((computable_lem_32 (computable_lem_32 Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_lem_544 hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_lem_297 {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_lem_486 (computable_lem_775 hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_lem_32 Computable.snd).pair
      (computable_lem_663 Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_lem_200 {h : α → β → σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_lem_297 hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computable_lem_324 (computable_lem_32 Computable.snd)
      (hh.comp (Computable.fst.pair (computable_lem_663 Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_sum_of_list_lem {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_lem_297 hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end aux_sym_4781.AuxNs25.ComputableListNs

section

namespace aux_sym_4781.AuxNs25.AuxNs5323

open Encodable
variable {α : Type*} [Primcodable α]

theorem aux_eq_lem_4205 (n : ℕ) : encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  simp only [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.trans_apply,
    Equiv.natSumNatEquivNat_apply, Equiv.coe_fn_mk, Sum.elim_inl]

theorem aux_eq_lem_10892 (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]

theorem computable_lem_88 : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.1 (Primrec.nat_double.of_eq fun n => (aux_eq_lem_4205 n).symm)

theorem computable_lem_741 : Primrec Int.negSucc :=
  Primrec.encode_iff.1 (Primrec.nat_double_succ.of_eq fun n => (aux_eq_lem_10892 n).symm)

theorem computable_lem_482 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a : ℤ) - (g a : ℤ)) := by
  have h : Primrec (fun a => if g a ≤ f a then ((f a - g a : ℕ) : ℤ)
      else Int.negSucc (g a - f a - 1)) :=
    Primrec.ite (Primrec.nat_le.comp hg hf) (computable_lem_88.comp (Primrec.nat_sub.comp hf hg))
      (computable_lem_741.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hg hf)
        (Primrec.const 1)))
  refine h.of_eq fun a => ?_
  split_ifs <;> omega

theorem computable_lem_872 : Primrec auxDef_9396 :=
  Primrec.list_map (Primrec.list_range.comp Primrec.nat_double_succ)
    (Primrec₂.mk (computable_lem_482 Primrec.snd Primrec.fst))

end aux_sym_4781.AuxNs25.AuxNs5323

namespace aux_sym_4781.AuxNs25.AuxNs1043

attribute [fun_prop] Computable
variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_lem_585 : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_lem_345 (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_lem_360 {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_lem_354 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_lem_614 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_lem_125 {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_lem_655 : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_list_lem_30 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_lem_798 : Computable fun a => AuxNs5323.auxDef_9396 (f a) :=
  AuxNs5323.computable_lem_872.to_comp.comp hf

@[fun_prop] theorem computable_lem_576 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_lem_125 Primrec.nat_mul (computable_lem_655 (computable_lem_354 Computable.snd))
      (computable_lem_614 Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_lem_529 : Computable fun a => f a + g a :=
  computable_lem_125 Primrec.nat_add hf hg

@[fun_prop] theorem computable_lem_807 : Computable fun a => f a * g a :=
  computable_lem_125 Primrec.nat_mul hf hg

@[fun_prop] theorem computable_lem_787 : Computable fun a => f a ^ g a :=
  computable_lem_125 (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_lem_639 {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_lem_614 Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computable_lem_302 {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_lem_368 (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg

@[fun_prop] theorem computable_lem_74 : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_lem_164 : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_lem_127 {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_lem_354 Computable.snd))
      (computable_lem_614 Computable.snd)
      (hh.comp ((computable_lem_354 Computable.fst).pair
        ((computable_lem_614 (computable_lem_614 Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_lem_74 hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_lem_817 {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_lem_127 (computable_lem_164 hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_lem_614 Computable.snd).pair
      (computable_lem_354 Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_lem_56 {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_lem_817 hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computable_lem_302 (computable_lem_614 Computable.snd)
      (hh.comp (Computable.fst.pair (computable_lem_354 Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_of_list_lem_9 {h : α → β → List σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (computable_lem_817 hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (computable_lem_368 (hh.comp (Computable.fst.pair (computable_lem_354 Computable.snd)))
      (computable_lem_614 Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_sum_of_list_lem_2 {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_lem_817 hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end aux_sym_4781.AuxNs25.AuxNs1043

namespace aux_sym_4781.AuxNs25.AuxNs5323

open WithZero Module

theorem computable_lem_229 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

end aux_sym_4781.AuxNs25.AuxNs5323

end
