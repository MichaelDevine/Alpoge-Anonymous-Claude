module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNs810
public import Proofs.LinearRecurrence.MatrixLinearNs120NatCoreArithmeticEq

@[expose] public section

namespace Arithmetic2.AbelianHeights

variable {α β : Type} [Primcodable α] [Primcodable β]

@[fun_prop] private theorem computable_eq_lem_1178 {f : α → List β} {n : α → ℕ} (hf : Computable f)
    (hn : Computable n) : Computable fun a => (f a).take (n a) :=
  Primrec.list_take.to_comp.comp hn hf

@[fun_prop] private theorem computable_eq_lem_178 [BEq β] [LawfulBEq β] {f g : α → β}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a == g a := by
  classical
  exact (LinearRecurrenceNatNs6.computable_eq_lem_50 (LinearRecurrenceNatNs6.computable_eq_lem_590 hf hg) (Computable.const true) (Computable.const false)).of_eq
    fun a => by
    by_cases h : f a = g a <;> simp [h]

@[fun_prop] private theorem computable_eq_lem_456 {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a && g a :=
  Primrec.and.to_comp.comp hf hg

@[fun_prop] private theorem computable_abs_eq_lem {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a || g a :=
  Primrec.or.to_comp.comp hf hg

@[fun_prop] private theorem computable_eq_lem_710 {f : α → Bool} (hf : Computable f) :
    Computable fun a => !f a :=
  Primrec.not.to_comp.comp hf

@[fun_prop] private theorem computable_eq_lem_494 {f : α → List β} {h : α → β → Bool}
    (hf : Computable f) (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).all (h a) :=
  (LinearRecurrenceNatNs6.foldr hf (h := fun a b r => h a b && r) (s := fun _ => true) (by fun_prop)
    (by fun_prop)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] private theorem computable_eq_lem_368 {f : α → List ℕ} {x : α → ℕ}
    (hf : Computable f) (hx : Computable x) : Computable fun a => (f a).contains (x a) :=
  (LinearRecurrenceNatNs6.foldr hf (h := fun a b r => (x a == b) || r) (s := fun _ => false) (by fun_prop)
    (by fun_prop)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; simp [Bool.beq_eq_decide_eq]

@[fun_prop] private theorem computable_eq_lem_176 {i j : α → ℕ} {f g : α → β} (hi : Computable i)
    (hj : Computable j) (hf : Computable f) (hg : Computable g) :
    Computable fun a => if i a = j a then f a else g a :=
  LinearRecurrenceNatNs6.computable_eq_lem_50 (LinearRecurrenceNatNs6.computable_eq_lem_590 hi hj) hf hg

@[fun_prop] private theorem computable_eq_lem_818 {f g : α → PolynomialRingsNs810} (hf : Computable f)
    (hg : Computable g) : Computable fun a => PolynomialRingsNs810.add (f a) (g a) :=
  Computable.list_append.comp hf hg

@[fun_prop] private theorem computable_eq_lem_844 {f : α → PolynomialRingsNs810} (hf : Computable f) :
    Computable fun a => PolynomialRingsNs810.mvpoly_poly_eq_lem_14 (f a) := by
  unfold PolynomialRingsNs810.mvpoly_poly_eq_lem_14; fun_prop

@[fun_prop] private theorem computable_eq_lem_146 {f g : α → List ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => PolynomialRingsNs810.polynomialRingsDef_554 (f a) (g a) := by
  unfold PolynomialRingsNs810.polynomialRingsDef_554; fun_prop

@[fun_prop] private theorem computable_eq_lem_1218 {f g : α → PolynomialRingsNs810} (hf : Computable f)
    (hg : Computable g) : Computable fun a => PolynomialRingsNs810.mul (f a) (g a) := by
  unfold PolynomialRingsNs810.mul; fun_prop

@[fun_prop] private theorem computable_eq_lem_540 {f : α → ℤ} (hf : Computable f) :
    Computable fun a => PolynomialRingsNs810.const (f a) := by
  unfold PolynomialRingsNs810.const; fun_prop

private theorem core_arithmetic_eq_lem_18198 (p : PolynomialRingsNs810) (k : ℕ) :
    PolynomialRingsNs810.pow p k = (PolynomialRingsNs810.mul p)^[k] (PolynomialRingsNs810.const 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

@[fun_prop] private theorem computable_eq_lem_1184 {f : α → PolynomialRingsNs810} {k : α → ℕ} (hf : Computable f)
    (hk : Computable k) : Computable fun a => PolynomialRingsNs810.pow (f a) (k a) :=
  (LinearRecurrenceNatNs6.iterate (h := fun a => PolynomialRingsNs810.mul (f a)) (by fun_prop) hk
    (computable_eq_lem_540 (Computable.const 1))).of_eq fun a => (core_arithmetic_eq_lem_18198 _ _).symm

@[fun_prop] private theorem computable_eq_lem_874 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => PolynomialRingsNs810.polynomialRingsDef_42 (f a) := by
  unfold PolynomialRingsNs810.polynomialRingsDef_42; fun_prop

@[fun_prop] private theorem computable_eq_lem_1138 {i : α → ℕ} {f : α → PolynomialRingsNs810} (hi : Computable i)
    (hf : Computable f) : Computable fun a => PolynomialRingsNs810.mvpoly_poly_eq_of_computable_lem (i a) (f a) := by
  unfold PolynomialRingsNs810.mvpoly_poly_eq_of_computable_lem; fun_prop

@[fun_prop] private theorem computable_eq_lem_1114 {n : α → ℕ} {f : α → PolynomialRingsNs810} (hn : Computable n)
    (hf : Computable f) : Computable fun a => PolynomialRingsNs810.trunc (n a) (f a) := by
  unfold PolynomialRingsNs810.trunc; fun_prop

@[fun_prop] private theorem computable_eq_lem_542 {f : α → List (PolynomialRingsNs810 × PolynomialRingsNs810)}
    (hf : Computable f) : Computable fun a => PolynomialRingsNs810.polynomialRingsDef_58 (f a) := by
  unfold PolynomialRingsNs810.polynomialRingsDef_58; fun_prop

@[fun_prop] private theorem computable_eq_lem_234 {f : α → List ℤ} (hf : Computable f) :
    Computable fun a => PolynomialRingsNs810.polynomialRingsDef_18 (f a) := by
  unfold PolynomialRingsNs810.polynomialRingsDef_18; fun_prop

@[fun_prop] private theorem computable_eq_lem_382 {n : α → ℕ} {l : α → List ℤ}
    {f : α → PolynomialRingsNs810} (hn : Computable n) (hl : Computable l) (hf : Computable f) :
    Computable fun a => PolynomialRingsNs810.polynomialRingsDef_478 (n a) (l a) (f a) := by
  unfold PolynomialRingsNs810.polynomialRingsDef_478; fun_prop

@[fun_prop] private theorem computable_eq_lem_582 {n : α → ℕ} {f : α → PolynomialRingsNs810} {e : α → List ℕ}
    (hn : Computable n) (hf : Computable f) (he : Computable e) :
    Computable fun a => PolynomialRingsNs810.polynomialRingsDef_182 (n a) (f a) (e a) := by
  unfold PolynomialRingsNs810.polynomialRingsDef_182; fun_prop

@[fun_prop] private theorem computable_eq_lem_854 {n : α → ℕ} {f g : α → PolynomialRingsNs810} (hn : Computable n)
    (hf : Computable f) (hg : Computable g) :
    Computable fun a => PolynomialRingsNs810.polynomialRingsDef_572 (n a) (f a) (g a) := by
  unfold PolynomialRingsNs810.polynomialRingsDef_572; fun_prop

@[fun_prop] private theorem computable_eq_lem_1070 {n : α → ℕ} {ok : α → ℕ → Bool}
    {f : α → PolynomialRingsNs810} (hn : Computable n) (h_step_hyp_7150 : Computable fun x : α × ℕ => ok x.1 x.2)
    (hf : Computable f) : Computable fun a => PolynomialRingsNs810.absDef_58 (n a) (ok a) (f a) := by
  unfold PolynomialRingsNs810.absDef_58; fun_prop

@[fun_prop] private theorem computable_eq_lem_682 {n : α → ℕ} {f : α → PolynomialRingsNs810} (hn : Computable n)
    (hf : Computable f) : Computable fun a => PolynomialRingsNs810.size (n a) (f a) := by
  unfold PolynomialRingsNs810.size; fun_prop

theorem computable_eq_lem_898 : IsComputableEqPred110 :=
  ⟨computable_eq_lem_818 Computable.fst Computable.snd, computable_eq_lem_844 Computable.id,
    computable_eq_lem_1218 Computable.fst Computable.snd, computable_eq_lem_1184 Computable.fst Computable.snd,
    computable_eq_lem_540 Computable.id, computable_eq_lem_874 Computable.id,
    computable_eq_lem_1138 Computable.fst Computable.snd, computable_eq_lem_1114 Computable.fst Computable.snd,
    computable_eq_lem_542 Computable.id, by fun_prop, by fun_prop, by fun_prop,
    computable_eq_lem_682 Computable.fst Computable.snd⟩

end Arithmetic2.AbelianHeights

