module

public import Proofs.Topology.SubringFilterLog
public import Foundations.TripleEqualityIndicatorVariant2
import Proofs.Finset.LogFinsetSum8

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace AuxStruct18
variable {P Q : Type} (F : AuxStruct18 P)

@[ext] theorem ext {F G : AuxStruct18 P} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr

private theorem aux_lem_319 (y : V → P) : F.val (aux_sym_2072 (AuxStruct13.aux_sym_62 V) y) = 0 := by
  have h1 : AuxNs451 (aux_sym_6806 (AuxStruct13.aux_sym_62 V) (AuxStruct13.aux_sym_62 V)) (AuxStruct13.aux_sym_62 V) := AuxNs451.sub' (fun _ _ => ()) fun _ =>
      mul_one 1
  have h2 : AuxNs451 (AuxStruct13.aux_sym_62 V) (aux_sym_6806 (AuxStruct13.aux_sym_62 V) (AuxStruct13.aux_sym_62 V)) := AuxNs451.sub' (fun _ _ => ((), ())) fun
      _ =>
    (mul_one 1).symm
  have := F.mul _ _ y AuxStruct13.one_ne_zero' AuxStruct13.one_ne_zero'
  linarith [F.mono _ _ y h1 (aux_ne_zero_lem_132 AuxStruct13.one_ne_zero' AuxStruct13.one_ne_zero'), F.mono _ _ y h2
      AuxStruct13.one_ne_zero']

private theorem aux_eq_zero_lem_2006 [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (aux_sym_2072 T y) = 0 :=
  F.aux_sym_10984 T y fun u => isEmptyElim u

theorem aux_sym_189 (x : AuxNs835 P) : 0 ≤ F.val x := by
  obtain ⟨V, X, T, y⟩ := x
  by_cases hT : T = 0
  · subst hT; exact (F.zero y).ge
  rcases isEmpty_or_nonempty V with hV | hV
  · exact (aux_eq_zero_lem_2006 F T y).ge
  have h := AuxNs451.aux_lem_228 (fun (_ : V) (_ : Unit) => (1 : ℚ)) hT
  simp only [prod_const_one] at h
  exact (aux_lem_319 F y).ge.trans (F.mono _ _ y h AuxStruct13.one_ne_zero')

theorem aux_sym_81 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs451 S T) (y : V → P) :
    F.val (aux_sym_2072 S y) ≤ F.val (aux_sym_2072 T y) := by
  by_cases hS : S = 0
  · subst hS; rw [F.zero]; exact F.aux_sym_189 _
  exact F.mono S T y h hS

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs2333 S T) (y : V → P) :
    F.val (aux_sym_2072 S y) = F.val (aux_sym_2072 T y) :=
  le_antisymm (F.aux_sym_81 h.1.aux_sym_81 y) (F.aux_sym_81 h.2.aux_sym_81 y)
protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (aux_sym_2072 (c • T) y) = F.val (aux_sym_2072 T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [aux_eq_zero_lem_2006, aux_eq_zero_lem_2006]
  exact le_antisymm (F.aux_sym_81 (AuxNs451.smul c T) y)
    (by simpa [smul_smul, hc] using F.aux_sym_81 (AuxNs451.smul c⁻¹ (c • T)) y)

theorem aux_sym_351 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (aux_sym_2072 (aux_sym_6806 S T) y) ≤ F.val (aux_sym_2072 S y) + F.val (aux_sym_2072 T y) := by
  by_cases hST : S = 0 ∨ T = 0
  · have : aux_sym_6806 S T = 0 := by rcases hST with rfl | rfl <;> funext z <;> simp [aux_sym_6806]
    rw [this, F.zero]; exact      add_nonneg (F.aux_sym_189 _) (F.aux_sym_189 _)
  push_neg at hST
  exact (F.mul S T y hST.1 hST.2).le

private theorem aux_eq_zero_lem_2085 {S : (∀ v, X v) → ℚ} (h : ∀ z, S z = 1) (y : V → P) : F.val (aux_sym_2072 S
    y) = 0 :=
  le_antisymm ((F.aux_sym_81 (AuxNs451.sub' (T := AuxStruct13.aux_sym_62 V) (fun _ _ => ()) fun x => by simp [h, AuxStruct13.aux_sym_62])
      y).trans
    (aux_lem_319 F y).le) (F.aux_sym_189 _)

private theorem sum_prod_eq_of_finset_lem_30 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype
    (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) (s : Finset ι) :
    F.val (aux_sym_2072 (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (aux_sym_2072 (T
        i) y) := by
  choose w hw using fun i => Function.ne_iff.1 (h i)
  have aux_sym_8036 (s : Finset ι) : (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 := fun
      hs => by
    obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 (congrFun hs fun v i => w i v)
    exact hw i hi
  induction s using Finset.induction_on with
  | empty => simpa using aux_eq_zero_lem_2085 F (fun z => by simp) y
  | insert j s hj ih =>
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) (aux_sym_8036 s)]
    refine le_antisymm (F.aux_sym_81 (AuxNs451.sub' (fun v x => (x j, x)) fun x => ?_) y)
      (F.aux_sym_81 (AuxNs451.sub' (fun v x => Function.update x.2 j x.1) fun x => ?_) y)
    · simp [aux_sym_6806, prod_insert hj]
    · simp only [aux_sym_6806, prod_insert hj, Function.update_self]
      exact congrArg _ (prod_congr rfl fun i hi => by simp [Function.update_of_ne
          (ne_of_mem_of_not_mem hi hj)])

protected theorem aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X
    i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (aux_sym_2072 (aux_decl_529 T) y) = ∑ i, F.val (aux_sym_2072 (T i) y) :=
  sum_prod_eq_of_finset_lem_30 F T h y univ

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (aux_sym_2072 (aux_sym_9569 n T) y) = n * F.val
    (aux_sym_2072 T y) := by
  by_cases hT : T = 0
  · subst hT
    rw [F.zero, mul_zero]
    rcases n with _ | n
    · exact aux_eq_zero_lem_2085 F (fun z => by simp [aux_sym_9569]) y
    · have : aux_sym_9569 (n + 1) (0 : (∀ v, X v) → ℚ) = 0 := funext fun z => by simp [aux_sym_9569]
      rw [this, F.zero]
  rw [aux_eq_lem_10077, F.aux_decl_529 _ fun _ => hT]
  simp

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (aux_sym_2072 (aux_sym_4249.push h T) y) = F.val (aux_sym_2072 T (y ∘ h)) := by
  by_cases hT : T = 0
  · subst hT
    rw [show aux_sym_4249.push h (0 : (∀ v, X v) → ℚ) = 0 from rfl, F.zero, F.zero]
  exact F.push h T y hT

theorem le_of_prod_lem_5 [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V →
    V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (aux_sym_2072 S y) ≤ F.val (aux_sym_2072 T (y ∘ h)) := by
  by_cases hT : T = 0
  · have : S = 0 := funext fun z => by simp [hS, hT]
    rw [this, F.zero]; exact F.aux_sym_189 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push']
  refine F.aux_sym_81 (AuxNs451.aux_sym_60 a (fun v' x v => if aux_sym_6589 : h v = v' then r v (aux_sym_6589 ▸ x) else t v) fun z => ?_) y
  rw [hS z]; simp [aux_sym_4249.push]

theorem aux_lem_333 [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' →
    Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (aux_sym_2072 (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v)))
        y) =
      F.val (aux_sym_2072 S (y ∘ .inl)) + F.val (aux_sym_2072 T (y ∘ .inr)) := by
  apply le_antisymm
  · set S₁ : (∀ w, W w) → ℚ := fun z => S fun v => l v (z (.inl v))
    set T₁ : (∀ w, W w) → ℚ := fun z => T fun v => r v (z (.inr v))
    refine (F.aux_sym_81 (AuxNs451.sub' (T := aux_sym_6806 S₁ T₁) (fun _ x => (x, x)) fun z => rfl) y).trans
      ((F.aux_sym_351 _ _ y).trans (add_le_add ?_ ?_))
    · exact F.le_of_prod_lem_5 Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun z => by simp [S₁]) y
    · exact F.le_of_prod_lem_5 Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun z => by simp [T₁]) y
  · rw [← F.push', ← F.push', ← F.mul _ _ _ (aux_ne_zero_lem_129 hS _) (aux_ne_zero_lem_129 hT _)]
    refine F.aux_sym_81 (AuxNs451.sub' (fun w p => match w with
      | .inl v => (l v).symm (p.1 v)
      | .inr v => (r v).symm (p.2 v)) fun z => ?_) y
    simp [aux_sym_6806, aux_sym_4249.push]

private theorem log_card_eq_of_finset_lem_6 {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S : Finset V) (c :
    ℝ) (y : V → P) :
    F.val (aux_sym_2072 (finset_aux (A := A) S) y) = c * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · exact aux_eq_zero_lem_2006 F _ y
  · have : finset_aux (A := A) S = 0 := funext fun z => isEmptyElim (z v)
    rw [this, F.zero]

private theorem log_finset_eq_lem_3 (y : V → P) :
    F.val (aux_sym_2072 (finset_aux (A := Bool) (univ : Finset V)) y) = F.g y * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm

private theorem aux_lem_121 {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (y : V → P) :
    F.val (aux_sym_2072 (finset_aux (A := Fin n → A) (univ : Finset V)) y) =
      n * F.val (aux_sym_2072 (finset_aux (A := A) (univ : Finset V)) y) := by
  rw [← F.congr (of_finset_lem_283 _ n) y, F.pow]

protected theorem aux_sym_303 {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (aux_sym_2072 (finset_aux (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact log_card_eq_of_finset_lem_6 F _ _ y
  have hg : 0 ≤ F.g y := div_nonneg (F.aux_sym_189 _) (Real.log_nonneg one_le_two)
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (AuxStruct13.aux_le_lem_9687 (c := F.g y * Real.log 2) fun
      n => ?_))
  obtain ⟨k, h1, h2⟩ : ∃ k, 2 ^ k ≤ Fintype.card A ^ n ∧ Fintype.card A ^ n < 2 ^ (k + 1) :=
    ⟨_, Nat.pow_log_le_self 2 (pow_ne_zero _ Fintype.card_ne_zero), Nat.lt_pow_succ_log_self
        one_lt_two _⟩
  have e1 := F.aux_sym_81 (of_finset_card_lem_8 (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).aux_sym_81 y
  have e2 := F.aux_sym_81 (of_finset_card_lem_8 (A := Fin n → A) (B := Fin (k + 1) → Bool) univ (by simpa using
      h2.le)).aux_sym_81 y
  have r1 := Real.log_le_log (by positivity) (by exact_mod_cast h1 : (2 : ℝ) ^ k ≤ (Fintype.card A :
      ℝ) ^ n)
  have r2 := Real.log_le_log (by positivity) (by exact_mod_cast h2.le : (Fintype.card A : ℝ) ^ n ≤
      2 ^ (k + 1))
  rw [aux_lem_121, aux_lem_121, log_finset_eq_lem_3] at e1 e2
  rw [Real.log_pow, Real.log_pow] at r1 r2
  push_cast at e2 r2
  rw [← Nat.abs_cast n, ← abs_mul, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left r2 hg, mul_le_mul_of_nonneg_left r1 hg]

theorem log_card_eq_of_finset_lem_3 {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (aux_sym_2072 (finset_aux (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact log_card_eq_of_finset_lem_6 F S _ y
  rw [← F.aux_sym_303]
  refine le_antisymm (F.le_of_prod_lem_5 Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_)
      y) ?_
  · simp [finset_aux]
  · refine (F.push' Subtype.val _ y).symm.trans_le (F.aux_sym_81 (AuxNs451.sub' (fun v x => if aux_sym_6589 : v ∈ S then x
      ⟨v, aux_sym_6589⟩ else a₀) fun z => ?_) y)
    simp +contextual [finset_aux, aux_sym_4249.push]

theorem aux_sym_342 (y : V → P) : 0 ≤ F.g y :=
  div_nonneg (F.aux_sym_189 _) (Real.log_nonneg one_le_two)

theorem aux_lem_22657 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range
    y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [AuxStruct18.g, aux_eq_zero_lem_2006, zero_div]; exact F.aux_sym_342 y'
  choose f hf using fun v => h ⟨v, rfl⟩
  obtain rfl : y = y' ∘ f := funext fun v => (hf v).symm
  unfold AuxStruct18.g
  gcongr
  rw [← F.push']
  exact F.aux_sym_81 (AuxStruct13.finset_lem_17 f) y'

theorem aux_eq_lem_2826 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range
    y') :
    F.g y = F.g y' :=
  le_antisymm (F.aux_lem_22657 h.le) (F.aux_lem_22657 h.ge)
theorem aux_eq_lem_4838 {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (aux_sym_2072 (finset_aux (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [F.log_card_eq_of_finset_lem_3, AuxStruct18.d, F.aux_eq_lem_2826 (y' := ![y u, y v])]
  ext p
  simp [Fin.exists_fin_two, eq_comm]
  exact or_comm

protected theorem aux_decl_662 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (aux_sym_2072
        (aux_decl_662 en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  rw [AuxStruct13.aux_lem_14907, F.aux_decl_529 _ fun e => ne_zero_of_finset_lem_31 _]
  simp only [F.aux_eq_lem_4838]

theorem aux_sym_1976 (p q : P) : 0 ≤ F.d p q :=
  F.aux_sym_342 _
theorem aux_sym_5506 (p : P) : F.d p p = 0 := by
  rw [AuxStruct18.d, AuxStruct18.g, F.aux_sym_10984 _ _ fun i j => by fin_cases i <;> fin_cases j <;> rfl, zero_div]

theorem aux_sym_336 (p q : P) : F.d p q = F.d q p :=
  F.aux_eq_lem_2826 (by ext r; simp [Fin.exists_fin_two, or_comm])

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠
    0 → x v ∈ A) :
    F.val (aux_sym_2072 T (Function.update y v q)) ≤ F.val (aux_sym_2072 T y) + Real.log A.card * F.d (y v) q := by
  have e1 : Function.update y v q = (fun w : Option V => w.elim q y) ∘ Function.update some v
      none := by
    rw [Function.comp_update]; rfl
  rw [e1, ← F.push']
  refine (F.aux_sym_81 (AuxNs2818.card_of_finset_lem_6 T some v none A hA).aux_sym_81 _).trans ((F.aux_sym_351 _ _ _).trans ?_)
  rw [F.push', F.aux_eq_lem_4838, Fintype.card_fin, mul_comm (F.d _ _)]
  rfl

theorem log_card_le_lem_20 (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀
    v, x v ∈ A v) :
    F.val (aux_sym_2072 T y') ≤ F.val (aux_sym_2072 T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  have key : ∀ s : Finset V, F.val (aux_sym_2072 T (s.piecewise y' y)) ≤
      F.val (aux_sym_2072 T y) + ∑ v ∈ s, Real.log (A v).card * F.d (y v) (y' v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.piecewise_insert, sum_insert ha]
      refine (F.move T _ a (y' a) (A a) fun x hx => hA x hx a).trans ?_
      rw [Finset.piecewise_eq_of_notMem _ _ _ ha]
      linarith
  simpa using key univ

theorem aux_le_lem_7654 (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have h := F.move (finset_aux (A := Bool) (univ : Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ
      _
  rw [show Function.update ![p, q] 1 r = ![p, r] by ext i; fin_cases i <;> simp, log_finset_eq_lem_3 F,
      log_finset_eq_lem_3 F] at h
  simp at h
  change F.d p r * _ ≤ F.d p q * _ + _ * F.d q r at h
  exact le_of_mul_le_mul_right (by linarith) (Real.log_pos one_lt_two)

theorem aux_le_lem_7145 (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y :=
  F.aux_lem_22657 (by rintro _ ⟨i, rfl⟩; fin_cases i; exacts [⟨u, rfl⟩, ⟨v, rfl⟩])

theorem sum_le_lem_365 (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.log_card_le_lem_20 (finset_aux (A := Bool) (univ : Finset V)) (fun _ => p) y (fun _ => univ)
    fun _ _ _ => mem_univ _
  rw [log_finset_eq_lem_3 F y, F.aux_sym_10984 (finset_aux (A := Bool) (univ : Finset V)) (fun _ => p) fun _ _ => rfl,
    zero_add] at h
  simp [← mul_sum] at h
  exact le_of_mul_le_mul_right (by linarith) (Real.log_pos one_lt_two)

private theorem aux_sym_266 (S T : (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hS : F.val (aux_sym_2072 S y) ≤ b)
    (hT : F.val (aux_sym_2072 T y) ≤ b) : F.val (aux_sym_2072 (S + T) y) ≤ b + F.g y * Real.log 2 := by
  have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.aux_sym_342 y) (Real.log_nonneg one_le_two)
  by_cases h1 : S = 0
  · subst h1; rw [zero_add]; linarith
  by_cases h2 : T = 0
  · subst h2; rw [add_zero]; linarith
  by_cases h3 : S + T = 0
  · rw [h3, F.zero]; linarith [F.aux_sym_189 (aux_sym_2072 S y)]
  refine (F.add S T y h1 h2 h3).trans ?_
  rw [log_finset_eq_lem_3]; linarith [max_le hS hT]

private theorem log_sum_le_of_finset_lem_35 {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b)
    (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (aux_sym_2072 (T i) y) ≤ b) :
    F.val (aux_sym_2072 (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | aux_sym_8036
    · rw [sum_empty, F.zero]; simpa using hb
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm (by simpa using hs) aux_sym_8036.card_pos)
      simpa using h i (mem_singleton_self i)
  | succ m ih =>
    obtain ⟨t, aux_sym_1270, ht⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
    rw [pow_succ] at hs
    have h1 : #(s \ t) ≤ 2 ^ m := by rw [card_sdiff_of_subset aux_sym_1270]; omega
    have h2 : #t ≤ 2 ^ m := by omega
    rw [← sum_sdiff aux_sym_1270]
    refine (aux_sym_266 F _ _ y (ih _ h1 fun i hi => h i (sdiff_subset hi))
      (ih _ h2 fun i hi => h i (aux_sym_1270 hi))).trans_eq ?_
    push_cast; ring

theorem exp_le_lem_257 (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS :
    S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (aux_sym_2072 (S + T) y) / G) ≤
      Real.exp (F.val (aux_sym_2072 S y) / G) + Real.exp (F.val (aux_sym_2072 T y) / G) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [aux_eq_zero_lem_2006, zero_div, Real.exp_zero]; norm_num
  obtain ⟨a, ha⟩ : ∃ a, F.val (aux_sym_2072 S y) = G * a := ⟨_, (mul_div_cancel₀ _ h0.ne').symm⟩
  obtain ⟨b, hb⟩ : ∃ b, F.val (aux_sym_2072 T y) = G * b := ⟨_, (mul_div_cancel₀ _ h0.ne').symm⟩
  have ha0 : 0 ≤ a := by nlinarith [F.aux_sym_189 (aux_sym_2072 S y)]
  rw [ha, hb, mul_div_cancel_left₀ _ h0.ne', mul_div_cancel_left₀ _ h0.ne']
  set L := Real.log (Real.exp a + Real.exp b)
  have hL : a ≤ L := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) (by linarith [Real.exp_pos b])
  refine aux_sym_6343.aux_le_lem_2390 (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, h_step_15942⟩ := AuxStruct13.finset_sum_eq_lem_138 S T n
  have key : ∀ k ∈ range (n + 1), F.val (aux_sym_2072 (W k) y) ≤ G * (n * L) := by
    intro k hk
    refine ((F.aux_sym_81 (h_step_15942 k) y).trans (F.aux_sym_351 _ _ y)).trans ?_
    refine (add_le_add le_rfl (F.aux_sym_351 (aux_sym_9569 k S) (aux_sym_9569 (n - k) T) y)).trans ?_
    rw [F.aux_sym_303, F.pow, F.pow, ha, hb, Fintype.card_coe, card_powersetCard, card_univ,
        Fintype.card_fin]
    have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1
        (mem_range.1 hk))
    have c2 : Real.log (Real.exp a ^ k * Real.exp b ^ (n - k) * n.choose k) ≤ n * L := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      rw [add_pow]
      apply single_le_sum _ hk
      intros; positivity
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.log_exp, Real.log_exp] at c2
    nlinarith [mul_le_mul_of_nonneg_left c2 h0.le, mul_le_mul_of_nonneg_right hG (Real.log_nonneg
        hC)]
  have hsum := log_sum_le_of_finset_lem_35 F W y (mul_nonneg h0.le (mul_nonneg n.cast_nonneg (ha0.trans hL)))
      (Nat.log 2 (n + 1) + 1) (range (n + 1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) key
  rw [← hW, F.pow] at hsum
  have hm := Real.log_le_log (by positivity) (by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 n.succ_ne_zero)
        zero_le_two :
      (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1))
  rw [Real.log_pow] at hm
  rw [pow_one, ← Real.exp_nat_mul, ← Real.exp_log (by positivity : (0 : ℝ) < 2 * (n + 1)),
    ← Real.exp_log (by positivity : 0 < Real.exp a + Real.exp b), ← Real.exp_nat_mul, ←
        Real.exp_add,
    Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ h0]
  have h5 := mul_le_mul_of_nonneg_right hG (mul_nonneg (Nat.cast_nonneg (Nat.log 2 (n + 1) + 1))
    (Real.log_nonneg one_le_two))
  push_cast at hsum hm h5
  show _ ≤ (_ + _ * L) * G
  nlinarith [mul_le_mul_of_nonneg_left hm h0.le]

theorem exp_sum_le_of_finset_lem_4 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V →
    P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (aux_sym_2072 (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (aux_sym_2072 (T i) y) / G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [sum_cons, sum_cons]
    by_cases h1 : T i = 0
    · rw [h1, zero_add, F.zero, zero_div, Real.exp_zero]; linarith
    by_cases h2 : ∑ j ∈ s, T j = 0
    · rw [h2, add_zero]
      linarith [sum_nonneg fun j (_ : j ∈ s) => (Real.exp_pos (F.val (aux_sym_2072 (T j) y) / G)).le]
    exact (F.exp_le_lem_257 _ _ y hG h0 h1 h2).trans (add_le_add le_rfl ih)

theorem aux_lem_504 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (aux_sym_2072 (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (aux_sym_2072 (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, T i ≠ 0 := by by_contra! hc; exact h0 (by simp [hc])
  have hs0 : 0 ≤ s := (F.aux_sym_189 _).trans (h i hi)
  have hT (j) : F.val (aux_sym_2072 (T j) y) ≤ s := by
    by_cases hj : T j = 0
    · rw [hj, F.zero]; exact hs0
    · exact h j hj
  rcases (F.aux_sym_342 y).eq_or_lt with hg0 | h_step_25605
  · rw [← hg0, zero_mul, add_zero]
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [aux_eq_zero_lem_2006]; exact hs0
    have := F.aux_sym_81 (AuxNs451.aux_sym_303 (∑ i, T i) id fun x _ => ⟨x, rfl⟩) y
    rw [F.aux_sym_303, ← hg0, zero_mul] at this
    linarith
  haveI : Nonempty ι := ⟨i⟩
  have := Real.log_le_log (Real.exp_pos _) ((F.exp_sum_le_of_finset_lem_4 univ univ_nonempty T y le_rfl h_step_25605).trans
    (sum_le_card_nsmul univ _ _ fun j _ => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hT j)
        h_step_25605.le)))
  rw [Real.log_exp, card_univ, nsmul_eq_mul, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp,
    div_le_iff₀ h_step_25605, add_mul, div_mul_cancel₀ _ h_step_25605.ne'] at this
  linarith

theorem aux_le_lem_613 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (aux_sym_2072 (T i) y) ≤
        s) :
    F.val (aux_sym_2072 (aux_sym_3244 T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, h_step_38964⟩ := sum_eq_lem_366 T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  · rw [h0, F.zero]; exact add_nonneg hs (mul_nonneg (F.aux_sym_342 y) (Real.log_natCast_nonneg _))
  exact F.aux_lem_504 S y (fun i _ => (F.aux_sym_81 (h_step_38964 i).aux_sym_81 y).trans (h i)) h0

theorem aux_le_lem_919 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (aux_sym_2072 (T i) y) ≤ F.val (aux_sym_2072 (aux_sym_3244 T)
        y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [aux_eq_zero_lem_2006, aux_eq_zero_lem_2006]
  exact F.aux_sym_81 (AuxNs2818.aux_lem_6773 T i).aux_sym_81 y

theorem aux_le_lem_6496 {x : AuxNs835 P} {N r : ℝ} (hN : x.AuxNs1751 N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.log_card_le_lem_20 x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  calc ∑ v, Real.log (A v).card * F.d (x.y v) (y' v) ≤ ∑ v, Real.log (A v).card * r :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)
    _ = r * ∑ v, Real.log (A v).card := by rw [mul_sum]; simp [mul_comm]
    _ ≤ r * N := mul_le_mul_of_nonneg_left hN hr

theorem aux_le_lem_2997 {x : AuxNs835 P} {N r : ℝ} (hN : x.AuxNs1751 N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y
    v) ≤ r) :
    F.val x ≤ r * N := by
  have := F.aux_le_lem_6496 (x := { x with y := fun _ => p }) hN x.y hr h
  rwa [F.aux_sym_10984 x.T (fun _ => p) fun _ _ => rfl, zero_add] at this

def aux_sym_254 (f : Q → P) : AuxStruct18 Q where
  val x := F.val { x with y := f ∘ x.y }
  zero y := F.zero _
  mono S T y := F.mono S T _
  mul S T y := F.mul S T _
  push h T y := F.push h T _
  add S T y := F.add S T _
  aux_sym_10984 T y h := F.aux_sym_10984 T _ fun u v => congrArg f (h u v)

@[simp] theorem aux_eq_lem_12958 (f : Q → P) (T : (∀ v, X v) → ℚ) (y : V → Q) :
    (F.aux_sym_254 f).val (aux_sym_2072 T y) = F.val (aux_sym_2072 T (f ∘ y)) := rfl
@[simp] theorem aux_eq_lem_2955 (f : Q → P) (y : V → Q) : (F.aux_sym_254 f).g y = F.g (f ∘ y) := rfl
@[simp] theorem aux_eq_lem_2930 (f : Q → P) (p q : Q) : (F.aux_sym_254 f).d p q = F.d (f p) (f q) := by
  unfold AuxStruct18.d
  rw [aux_eq_lem_2955]
  congr 1
  ext i; fin_cases i <;> rfl
theorem AuxNs462.aux_sym_254 {O : AuxNs5159} {F : AuxStruct18 P} (h : F.AuxNs462 O) (f : Q → P) : (F.aux_sym_254 f).AuxNs462 O := by
  intro V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact h S T (f ∘ y) h1 h2 h3 h4 h5

def aux_sym_226 (c : ℝ) (hc : 0 ≤ c) : AuxStruct18 P where
  val x := c * F.val x
  zero y := by rw [F.zero, mul_zero]
  mono S T y h h0 := mul_le_mul_of_nonneg_left (F.mono S T y h h0) hc
  mul S T y hS hT := by rw [F.mul S T y hS hT, mul_add]
  push h T y h0 := by rw [F.push h T y h0]
  add S T y hS hT h := by
    have := mul_le_mul_of_nonneg_left (F.add S T y hS hT h) hc
    rwa [mul_add, mul_max_of_nonneg _ _ hc] at this
  aux_sym_10984 T y h := by rw [F.aux_sym_10984 T y h, mul_zero]

@[simp] theorem aux_eq_lem_1466 (c : ℝ) (hc : 0 ≤ c) (x : AuxNs835 P) : (F.aux_sym_226 c hc).val x = c * F.val
    x := rfl
@[simp] theorem aux_eq_lem_4807 (c : ℝ) (hc : 0 ≤ c) (y : V → P) : (F.aux_sym_226 c hc).g y = c * F.g y :=
  mul_div_assoc _ _ _
@[simp] theorem aux_eq_lem_10586 (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.aux_sym_226 c hc).d p q = c * F.d p q :=
  F.aux_eq_lem_4807 c hc ![p, q]
theorem AuxNs462.aux_sym_226 {O : AuxNs5159} {F : AuxStruct18 P} (h : F.AuxNs462 O) (c : ℝ) (hc : 0 ≤ c) : (F.aux_sym_226 c hc).AuxNs462
    O := by
  intro V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact mul_le_mul_of_nonneg_left (h S T y h1 h2 h3 h4 h5) hc

theorem eventually_eq_of_tendsto_nhds_lem {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → AuxStruct18 P) (f : AuxNs835 P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : AuxStruct18 P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).AuxNs462 O) → F.AuxNs462 O := by
  refine ⟨⟨f, fun y => tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero
      y).symm),
    fun S T y hST hS => le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y hST hS,
    fun S T y hS hT => tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y
        hS hT).symm),
    fun k T y hT => tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push k T y hT).symm),
    fun S T y hS hT hST => le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _))
      fun i => (G i).add S T y hS hT hST,
    fun T y hy => tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).aux_sym_10984 T y
        hy).symm)⟩,
    rfl, ?_⟩
  intro O hO V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y h1 h2 h3 h4 h5)

theorem tendsto_nhds_exists_lem_6 {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → AuxStruct18 P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : AuxStruct18 P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).AuxNs462 O) → F.AuxNs462 O := by
  choose b hb using h
  have hlim (x : AuxNs835 P) : ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := by
    obtain ⟨R, hR⟩ : ∃ R, ∀ᶠ i in (𝒰 : Filter ι), (G i).val x ∈ Set.Icc 0 R := by
      rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
      · exact ⟨0, .of_forall fun i => ⟨(G i).aux_sym_189 x, ((G i).aux_sym_10984 x.T x.y fun u => isEmptyElim
          u).le⟩⟩
      refine ⟨(∑ v, |b (x.y v₀) (x.y v)|) * x.sumLogIndexCard,
        (eventually_all.2 fun v => hb (x.y v₀) (x.y v)).mono fun i hi => ⟨(G i).aux_sym_189 x, ?_⟩⟩
      exact (G i).aux_le_lem_2997 x.aux_lem_3916 (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v =>
        (hi v).trans ((le_abs_self _).trans
          (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ
              v)))
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (by rwa [Ultrafilter.coe_map, le_principal_iff])
    exact ⟨a, by rwa [Ultrafilter.coe_map] at ha⟩
  choose f hf using hlim
  obtain ⟨F, rfl, hMod⟩ := eventually_eq_of_tendsto_nhds_lem G f hf
  exact ⟨F, hf, hMod⟩

theorem tendsto_nhds_of_filter_lem_4 {ι : Type*} {l : Filter ι} {G : ι → AuxStruct18 P} {F : AuxStruct18 P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) :=
  (h _).div_const (Real.log 2)

open Classical in
noncomputable def aux_sym_2522 (y : V → P) (G : ℝ) (T : aux_sym_6343.aux_decl_822 ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (aux_sym_2072 T.f y) / G)

private theorem exp_eq_lem_33 (y : V → P) (G : ℝ) {T : aux_sym_6343.aux_decl_822 ℚ V} (hT : T.f ≠ 0) :
    F.aux_sym_2522 y G T = Real.exp (F.val (aux_sym_2072 T.f y) / G) := by
  rw [aux_sym_2522, if_neg hT]

theorem aux_lem_1186 [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : aux_sym_6343.aux_sym_5458 (F.aux_sym_2522
    y G) := by
  have e0 (T : aux_sym_6343.aux_decl_822 ℚ V) (h : T.f = 0) : F.aux_sym_2522 y G T = 0 := if_pos h
  have hnn (T : aux_sym_6343.aux_decl_822 ℚ V) : 0 ≤ F.aux_sym_2522 y G T := by unfold aux_sym_2522; positivity
  refine {
    mono := fun S T hST => ?_
    add := fun X _ S T => ?_
    zero := fun X _ => e0 _ rfl
    one := ?_
    mul := fun S T => ?_ }
  · by_cases hS : S.f = 0
    · rw [e0 S hS]; exact hnn T
    rw [exp_eq_lem_33 F y G hS, exp_eq_lem_33 F y G (AuxNs451.aux_sym_356 hST hS)]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.aux_sym_81 hST y) h0.le)
  · by_cases hS : S = 0
    · subst hS; rw [e0 (aux_sym_6343.aux_sym_5630 0) rfl, zero_add, zero_add]
    by_cases hT : T = 0
    · subst hT; rw [e0 (aux_sym_6343.aux_sym_5630 0) rfl, add_zero, add_zero]
    by_cases hST : S + T = 0
    · rw [e0 _ hST]; exact add_nonneg (hnn _) (hnn _)
    unfold aux_sym_2522
    rw [if_neg hST, if_neg hS, if_neg hT]
    exact F.exp_le_lem_257 S T y hG h0 hS hT
  · rw [exp_eq_lem_33 F y G (T := 1) AuxStruct13.one_ne_zero', show F.val (aux_sym_2072 (1 : aux_sym_6343.aux_decl_822 ℚ V).f y) = 0
      from
      aux_lem_319 F y, zero_div, Real.exp_zero]
  · by_cases hS : S.f = 0
    · rw [e0 S hS, zero_mul, e0]; show aux_sym_6343.aux_sym_6806 S.f T.f = 0; funext z; simp [aux_sym_6343.aux_sym_6806, hS]
    by_cases hT : T.f = 0
    · rw [e0 T hT, mul_zero, e0]; show aux_sym_6343.aux_sym_6806 S.f T.f = 0; funext z; simp [aux_sym_6343.aux_sym_6806, hT]
    rw [exp_eq_lem_33 F y G (T := S * T) (aux_ne_zero_lem_132 hS hT), exp_eq_lem_33 F y G hS, exp_eq_lem_33 F y G hT,
      ← Real.exp_add, ← add_div]
    exact congrArg (fun t => Real.exp (t / G)) (F.mul S.f T.f y hS hT)

theorem aux_eq_lem_1938 [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    aux_sym_6343.d (F.aux_sym_2522 y G) u v = F.d (y u) (y v) / G := by
  have e : aux_sym_6343.aux_sym_3790 ℚ Bool u v v = finset_aux (A := Bool) {u, v} := by
    funext z; simp [AuxStruct13.aux_eq_lem_8035, aux_sym_6343.aux_sym_3790, aux_sym_6343.aux_sym_1225]
  have aux_sym_8036 : (aux_sym_6343.aux_sym_5630 (aux_sym_6343.aux_sym_3790 ℚ Bool u v v)).f ≠ 0 := by rw [e]; exact ne_zero_of_finset_lem_31 _
  have : F.val (aux_sym_2072 (aux_sym_6343.aux_sym_5630 (aux_sym_6343.aux_sym_3790 ℚ Bool u v v)).f y) = F.d (y u) (y v) * Real.log 2 := by
    show F.val (aux_sym_2072 (aux_sym_6343.aux_sym_3790 ℚ Bool u v v) y) = _
    rw [e, F.aux_eq_lem_4838, Fintype.card_bool, Nat.cast_ofNat]
  rw [aux_sym_6343.d, aux_sym_6343.g, exp_eq_lem_33 F y G aux_sym_8036, Real.log_exp, this]
  have := Real.log_pos one_lt_two
  field_simp

theorem log_eq_lem_22 [Fintype P] [DecidableEq P] [Inhabited P] {φ : aux_sym_6343.aux_decl_822 ℚ P → ℝ} (h :
    aux_sym_6343.aux_sym_5458 φ) :
    ∃ F : AuxStruct18 P, ∀ x : AuxNs835 P, F.val x = Real.log (φ (aux_sym_6343.aux_sym_5630 (aux_sym_4249.push x.y x.T))) :=
  ⟨AuxStruct13.logFinsetDef h, fun x => rfl⟩

end AuxStruct18

end aux_sym_4249
