module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTensorLiouvilleLe
public import Foundations.TensorSpectrum.AbelianHeightsLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs62CombinatoricsGraphLe

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace LogPlacedTensorCost
variable {P Q : Type} (F : LogPlacedTensorCost P)

@[ext] theorem ext {F G : LogPlacedTensorCost P} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr

private theorem tensor_liouville_eq_zero_lem_2 (y : V → P) : F.val (core_arithmetic_eq_lem_4396 (CoreArithmeticNs62.mvpoly_poly_eq_lem V) y) = 0 := by
  have h0 := CoreArithmeticNs62.one_ne_zero' (V := V)
  have h1 : TensorRestricts (tensorKronecker (CoreArithmeticNs62.mvpoly_poly_eq_lem V) (CoreArithmeticNs62.mvpoly_poly_eq_lem V)) (CoreArithmeticNs62.mvpoly_poly_eq_lem V) :=
    TensorRestricts.sub' (fun _ _ => ()) fun _ => by simp [tensorKronecker, CoreArithmeticNs62.mvpoly_poly_eq_lem]
  have h2 : TensorRestricts (CoreArithmeticNs62.mvpoly_poly_eq_lem V) (tensorKronecker (CoreArithmeticNs62.mvpoly_poly_eq_lem V) (CoreArithmeticNs62.mvpoly_poly_eq_lem V)) :=
    TensorRestricts.sub' (fun _ _ => ((), ())) fun _ => by simp [tensorKronecker, CoreArithmeticNs62.mvpoly_poly_eq_lem]
  have := le_antisymm (F.mono _ _ y h1 (core_arithmetic_ne_zero_lem_108 h0 h0)) (F.mono _ _ y h2 h0)
  rw [F.mul _ _ y h0 h0] at this
  linarith

private theorem tensor_liouville_eq_zero_lem_80 [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (core_arithmetic_eq_lem_4396 T y) = 0 :=
  F.matrix_linear_prop_lem_2592 T y fun u => isEmptyElim u

private theorem abs_eq_zero_lem_348 (T : (∀ v, X v) → ℚ) (y : V → P) : 0 ≤ F.val (core_arithmetic_eq_lem_4396 T y) := by
  by_cases hT : T = 0
  · rw [hT, F.zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.tensor_liouville_eq_zero_lem_80]
  have h : TensorRestricts (CoreArithmeticNs62.mvpoly_poly_eq_lem V) T := by
    convert TensorRestricts.prod_eq_lem (X := fun _ : V => Unit) (fun _ _ => 1) hT using 1
    funext x; simp [CoreArithmeticNs62.mvpoly_poly_eq_lem]
  exact (F.tensor_liouville_eq_zero_lem_2 y).symm.trans_le (F.mono _ _ y h CoreArithmeticNs62.one_ne_zero')

theorem tensor_liouville_le_lem_6 (x : CoreArithmeticNs444 P) : 0 ≤ F.val x := F.abs_eq_zero_lem_348 x.T x.y

theorem tensor_liouville_le_lem_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : TensorRestricts S T) (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 S y) ≤ F.val (core_arithmetic_eq_lem_4396 T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]; exact F.tensor_liouville_le_lem_6 _
  · exact F.mono S T y h hS

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : CoreArithmeticNs1324 S T) (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 S y) = F.val (core_arithmetic_eq_lem_4396 T y) := le_antisymm (F.tensor_liouville_le_lem_2 h.1.tensor_liouville_le_lem_2 y) (F.tensor_liouville_le_lem_2 h.2.tensor_liouville_le_lem_2 y)
protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 (c • T) y) = F.val (core_arithmetic_eq_lem_4396 T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.tensor_liouville_eq_zero_lem_80, F.tensor_liouville_eq_zero_lem_80]
  refine le_antisymm (F.tensor_liouville_le_lem_2 (TensorRestricts.smul c T) y) (F.tensor_liouville_le_lem_2 ?_ y)
  simpa [smul_smul, inv_mul_cancel₀ hc] using TensorRestricts.smul c⁻¹ (c • T)

theorem tensor_liouville_le_lem_8 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 (tensorKronecker S T) y) ≤ F.val (core_arithmetic_eq_lem_4396 S y) + F.val (core_arithmetic_eq_lem_4396 T y) := by
  by_cases h : tensorKronecker S T = 0
  · rw [h, F.zero]; exact add_nonneg (F.tensor_liouville_le_lem_6 _) (F.tensor_liouville_le_lem_6 _)
  refine (F.mul S T y ?_ ?_).le <;> rintro rfl <;> exact h (funext fun z => by simp [tensorKronecker])

private theorem tensor_liouville_eq_zero_lem_84 {S : (∀ v, X v) → ℚ} (h : ∀ z, S z = 1) (y : V → P) : F.val (core_arithmetic_eq_lem_4396 S y) = 0 :=
  le_antisymm ((F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (T := CoreArithmeticNs62.mvpoly_poly_eq_lem V) (fun _ _ => ()) h) y).trans (F.tensor_liouville_eq_zero_lem_2 y).le) (F.tensor_liouville_le_lem_6 _)

private theorem sum_prod_mem_lem_210 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) (s : Finset ι) :
    F.val (core_arithmetic_eq_lem_4396 (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (core_arithmetic_eq_lem_4396 (T i) y) := by
  choose t ht using fun i => Function.ne_iff.1 (h i)
  induction s using Finset.induction_on with
  | empty => exact F.tensor_liouville_eq_zero_lem_84 (fun _ => prod_empty) y
  | insert j s hj ih =>
    have h0 : (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 :=
      Function.ne_iff.2 ⟨fun v i => t i v, prod_ne_zero_iff.2 fun i _ => ht i⟩
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) h0]
    refine le_antisymm (F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun _ x => (x j, x)) fun z => ?_) y)
      (F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun v x => Function.update (β := fun i => X i v) x.2 j x.1) fun z => ?_) y)
    · rw [prod_insert hj]; rfl
    · simp only [prod_insert hj, tensorKronecker, Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      simp only [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

protected theorem sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 (sum_eq_lem_390 T) y) = ∑ i, F.val (core_arithmetic_eq_lem_4396 (T i) y) := F.sum_prod_mem_lem_210 T h y univ

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (core_arithmetic_eq_lem_4396 (tensorPower n T) y) = n * F.val (core_arithmetic_eq_lem_4396 T y) := by
  by_cases hT : T ≠ 0
  · rw [core_arithmetic_eq_lem_15606, F.sum_eq_lem_390 _ fun _ => hT]; simp
  obtain rfl := not_not.1 hT
  rw [F.zero, mul_zero]
  rcases n with _ | n
  · exact F.tensor_liouville_eq_zero_lem_84 (fun _ => by simp [tensorPower]) y
  · rw [show tensorPower (n + 1) (0 : (∀ v, X v) → ℚ) = 0 from funext fun _ => by simp [tensorPower], F.zero]

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (core_arithmetic_eq_lem_4396 (PlacedTensorLiouville.push h T) y) = F.val (core_arithmetic_eq_lem_4396 T (y ∘ h)) := by
  by_cases hT : T = 0
  · subst hT; exact (F.zero y).trans (F.zero _).symm
  · exact F.push h T y hT

theorem tensor_liouville_le_of_prod_lem [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V → V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (core_arithmetic_eq_lem_4396 S y) ≤ F.val (core_arithmetic_eq_lem_4396 T (y ∘ h)) := by
  by_cases hT : T = 0
  · rw [show S = 0 from funext fun z => by simp [hS, hT], F.zero]; exact F.tensor_liouville_le_lem_6 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push' h T y]
  refine F.tensor_liouville_le_lem_2 (TensorRestricts.core_arithmetic_prop_lem_12 a (fun v' x v => if core_arithmetic_eq_lem_15176 : h v = v' then r v (core_arithmetic_eq_lem_15176 ▸ x) else t v) fun z => ?_) y
  simp [hS, PlacedTensorLiouville.push]

theorem tensor_liouville_eq_lem_10 [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' → Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (core_arithmetic_eq_lem_4396 (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v))) y) =
      F.val (core_arithmetic_eq_lem_4396 S (y ∘ .inl)) + F.val (core_arithmetic_eq_lem_4396 T (y ∘ .inr)) := by
  refine le_antisymm ?_ ?_
  · refine (F.tensor_liouville_le_lem_2 (T := tensorKronecker (fun z : ∀ v, W v => S fun v => l v (z (.inl v)))
      fun z : ∀ v, W v => T fun v => r v (z (.inr v))) (TensorRestricts.sub' (fun _ x => (x, x)) fun _ => rfl) y).trans ?_
    exact (F.tensor_liouville_le_lem_8 _ _ y).trans (add_le_add
      (F.tensor_liouville_le_of_prod_lem Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun _ => by simp) y)
      (F.tensor_liouville_le_of_prod_lem Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun _ => by simp) y))
  · rw [← F.push' _ S, ← F.push' _ T, ← F.mul _ _ y (core_arithmetic_ne_zero_lem_100 hS _) (core_arithmetic_ne_zero_lem_100 hT _)]
    refine F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun w x => match w with
      | .inl v => (l v).symm (x.1 v)
      | .inr v => (r v).symm (x.2 v)) fun z => ?_) y
    simp [tensorKronecker, PlacedTensorLiouville.push]

private theorem tensor_liouville_prop_lem_222 {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S : Finset V) (c : ℝ) (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := A) S) y) = c * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.tensor_liouville_eq_zero_lem_80 _ y
  · rw [Subsingleton.elim (core_arithmetic_prop_lem_1934 (A := A) S) 0]; exact F.zero y

private theorem tensor_liouville_prop_lem_142 (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V)) y) = F.g y * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm

private theorem tensor_liouville_prop_lem {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Fin n → A) (univ : Finset V)) y) =
      n * F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := A) (univ : Finset V)) y) := by
  rw [← F.congr (core_arithmetic_prop_lem_2816 univ n) y, F.pow]

protected theorem tensor_liouville_prop_lem_2 {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact F.tensor_liouville_prop_lem_222 _ _ y
  have hq : 0 < Fintype.card A := Fintype.card_pos
  have hg : 0 ≤ F.g y := div_nonneg (F.tensor_liouville_le_lem_6 _) (Real.log_nonneg one_le_two)
  have hb := F.tensor_liouville_prop_lem_142 y
  have key : ∀ n : ℕ, |n * (F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := A) (univ : Finset V)) y) - F.g y * Real.log (Fintype.card A))| ≤
      F.g y * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card A ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    have u1 := F.tensor_liouville_le_lem_2 (core_arithmetic_prop_of_card_lem_10 (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).tensor_liouville_le_lem_2 y
    have core_arithmetic_eq_lem_20322 := F.tensor_liouville_le_lem_2 (core_arithmetic_prop_of_card_lem_10 (A := Fin n → A) (B := Fin (k + 1) → Bool) univ (by simpa using h2)).tensor_liouville_le_lem_2 y
    rw [F.tensor_liouville_prop_lem, F.tensor_liouville_prop_lem, hb] at u1 core_arithmetic_eq_lem_20322
    have l1 : k * Real.log 2 ≤ n * Real.log (Fintype.card A) := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
    have sqrtNormIntegralDef : n * Real.log (Fintype.card A) ≤ (k + 1 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
    have m1 := mul_le_mul_of_nonneg_left l1 hg
    have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left sqrtNormIntegralDef hg
    push_cast at core_arithmetic_eq_lem_20322 log_sum_prod_exists_lem
    rw [abs_le]
    constructor <;> linarith
  have := CoreArithmeticNs62.core_arithmetic_le_lem_6144 fun n => by simpa only [abs_mul, Nat.abs_cast] using key n
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

theorem tensor_liouville_prop_lem_124 {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact F.tensor_liouville_prop_lem_222 _ _ y
  rw [← F.tensor_liouville_prop_lem_2]
  refine le_antisymm (F.tensor_liouville_le_of_prod_lem Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_) y) ?_
  · simp [core_arithmetic_prop_lem_1934]
  · refine (F.push' Subtype.val (core_arithmetic_prop_lem_1934 (A := A) (univ : Finset S)) y).symm.trans_le (F.tensor_liouville_le_lem_2 ?_ y)
    refine TensorRestricts.sub' (fun v x => if core_arithmetic_eq_lem_15176 : v ∈ S then x ⟨v, core_arithmetic_eq_lem_15176⟩ else a₀) fun z => ?_
    unfold PlacedTensorLiouville.push core_arithmetic_prop_lem_1934
    congr 1
    refine propext ⟨fun H u hu v core_arithmetic_eq_lem_15176 => ?_, fun H u _ v _ => ?_⟩
    · simpa [hu, core_arithmetic_eq_lem_15176] using H ⟨u, hu⟩ (mem_univ _) ⟨v, core_arithmetic_eq_lem_15176⟩ (mem_univ _)
    · simpa using H u u.2 v v.2

theorem log_le_lem_16 (y : V → P) : 0 ≤ F.g y := div_nonneg (F.tensor_liouville_le_lem_6 _) (Real.log_nonneg one_le_two)

theorem tensor_liouville_le_lem_202 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [g, F.tensor_liouville_eq_zero_lem_80, zero_div]; exact F.log_le_lem_16 _
  choose f hf using fun v => h (Set.mem_range_self v)
  obtain rfl : y = y' ∘ f := funext fun v => (hf v).symm
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  rw [← F.push']
  exact F.tensor_liouville_le_lem_2 (CoreArithmeticNs62.core_arithmetic_prop_lem_660 f) y'

theorem tensor_liouville_eq_lem_158 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range y') :
    F.g y = F.g y' := le_antisymm (F.tensor_liouville_le_lem_202 h.le) (F.tensor_liouville_le_lem_202 h.ge)
theorem tensor_liouville_prop_lem_76 {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [F.tensor_liouville_prop_lem_124, d, F.tensor_liouville_eq_lem_158 (y' := ![y u, y v])]
  ext p
  simp [eq_comm, or_comm]

protected theorem log_card_sum_eq_lem_8 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (core_arithmetic_eq_lem_4396 (log_card_sum_eq_lem_8 en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  rw [CoreArithmeticNs62.core_arithmetic_eq_lem_11530]
  refine (F.sum_eq_lem_390 _ (fun e => core_arithmetic_ne_zero_lem_664 _) y).trans (sum_congr rfl fun e _ => F.tensor_liouville_prop_lem_76 ..)

theorem tensor_liouville_eq_zero_lem_14 (p q : P) : 0 ≤ F.d p q := F.log_le_lem_16 _
theorem tensor_liouville_eq_zero_lem_36 (p : P) : F.d p p = 0 := by
  rw [d, g, F.matrix_linear_prop_lem_2592 _ _ fun u v => by fin_cases u <;> fin_cases v <;> rfl, zero_div]

theorem log_card_ne_zero_lem (p q : P) : F.d p q = F.d q p := F.tensor_liouville_eq_lem_158 (by ext; simp [or_comm])

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠ 0 → x v ∈ A) :
    F.val (core_arithmetic_eq_lem_4396 T (Function.update y v q)) ≤ F.val (core_arithmetic_eq_lem_4396 T y) + Real.log A.card * F.d (y v) q := by
  have h := F.tensor_liouville_le_lem_2 (CoreArithmeticNs1646.core_arithmetic_prop_lem_1680 T some v none A hA).tensor_liouville_le_lem_2 fun w => w.elim q y
  have hy : (fun w : Option V => w.elim q y) ∘ Function.update some v none = Function.update y v q := by
    rw [Function.comp_update]; rfl
  rw [F.push', hy] at h
  refine h.trans ((F.tensor_liouville_le_lem_8 _ _ _).trans_eq ?_)
  rw [F.push', F.tensor_liouville_prop_lem_76, Fintype.card_fin, mul_comm]
  rfl

theorem log_card_sum_le_lem_14 (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀ v, x v ∈ A v) :
    F.val (core_arithmetic_eq_lem_4396 T y') ≤ F.val (core_arithmetic_eq_lem_4396 T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  have key : ∀ s : Finset V, F.val (core_arithmetic_eq_lem_4396 T (s.piecewise y' y)) ≤
      F.val (core_arithmetic_eq_lem_4396 T y) + ∑ v ∈ s, Real.log (A v).card * F.d (y v) (y' v) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      have := F.move T (s.piecewise y' y) v (y' v) (A v) fun x hx => hA x hx v
      rw [piecewise_eq_of_notMem _ _ _ core_arithmetic_eq_lem_15176] at this
      rw [piecewise_insert, sum_insert core_arithmetic_eq_lem_15176]
      linarith
  simpa using key univ

theorem tensor_liouville_le_lem_212 (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have h := F.move (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ _
  have hy : Function.update ![p, q] 1 r = ![p, r] := by ext i; fin_cases i <;> rfl
  rw [hy, F.tensor_liouville_prop_lem_142, F.tensor_liouville_prop_lem_142] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [d, mul_add, mul_comm] using h

theorem sum_le_lem_1030 (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y := F.tensor_liouville_le_lem_202 (by simp [Set.insert_subset_iff])

theorem sum_le_lem_1246 (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.log_card_sum_le_lem_14 (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V)) (fun _ => p) y (fun _ => univ) fun _ _ _ => mem_univ _
  rw [F.matrix_linear_prop_lem_2592 _ (fun _ => p) fun _ _ => rfl, F.tensor_liouville_prop_lem_142, zero_add, ← mul_sum] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [mul_comm] using h

private theorem log_le_lem_14 (S T : (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hS : F.val (core_arithmetic_eq_lem_4396 S y) ≤ b)
    (hT : F.val (core_arithmetic_eq_lem_4396 T y) ≤ b) : F.val (core_arithmetic_eq_lem_4396 (S + T) y) ≤ b + F.g y * Real.log 2 := by
  have hu : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.log_le_lem_16 y) (Real.log_nonneg one_le_two)
  by_cases h1 : S = 0
  · rw [h1, zero_add]; linarith
  by_cases h2 : T = 0
  · rw [h2, add_zero]; linarith
  by_cases h3 : S + T = 0
  · rw [h3, F.zero]; linarith [F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 S y)]
  exact (F.add S T y h1 h2 h3).trans (add_le_add (max_le hS hT) (F.tensor_liouville_prop_lem_142 y).le)

private theorem log_sum_le_of_card_lem_6 {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b) (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (core_arithmetic_eq_lem_4396 (T i) y) ≤ b) :
    F.val (core_arithmetic_eq_lem_4396 (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa [F.zero] using hb
    · obtain rfl : s = {i} := eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => card_le_one.1 hs j hj i hi⟩
      simpa using h
  | succ m ih =>
    obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := exists_subset_card_eq (show s.card / 2 ≤ s.card by omega)
    rw [pow_succ] at hs
    rw [← sum_sdiff primeSpectrumIdealPrimeDef]
    refine (F.log_le_lem_14 _ _ y (ih _ ?_ fun i hi => h i (sdiff_subset hi)) (ih _ ?_ fun i hi => h i (primeSpectrumIdealPrimeDef hi))).trans_eq ?_
    · rw [card_sdiff_of_subset primeSpectrumIdealPrimeDef]; omega
    · omega
    · push_cast; ring

theorem exp_le_lem_486 (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS : S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (core_arithmetic_eq_lem_4396 (S + T) y) / G) ≤
      Real.exp (F.val (core_arithmetic_eq_lem_4396 S y) / G) + Real.exp (F.val (core_arithmetic_eq_lem_4396 T y) / G) := by
  have ha := F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 S y)
  have hb := F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 T y)
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [F.tensor_liouville_eq_zero_lem_80]
  set α := Real.exp (F.val (core_arithmetic_eq_lem_4396 S y) / G) with hα
  set β := Real.exp (F.val (core_arithmetic_eq_lem_4396 T y) / G) with hβ
  have hα1 : 1 ≤ α := Real.one_le_exp (by positivity)
  have h_le_hyp_2972 : 1 ≤ β := Real.one_le_exp (by positivity)
  have hg := F.log_le_lem_16 y
  refine TensorSpectrum.abelian_heights_le_lem_300 (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := CoreArithmeticNs62.sum_mem_lem_1736 S T n
  have deriv_coeff_nat_deg_le_lem_6 : 1 ≤ (α + β) ^ n := one_le_pow₀ (by linarith)
  have h_mem_hyp_1310 : ∀ k ∈ range (n + 1), F.val (core_arithmetic_eq_lem_4396 (W k) y) ≤ G * Real.log ((α + β) ^ n) := fun k hk => by
    have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have h1 := (F.tensor_liouville_le_lem_2 (hres k) y).trans ((F.tensor_liouville_le_lem_8 _ _ y).trans (add_le_add_right (F.tensor_liouville_le_lem_8 _ _ y) _))
    rw [F.tensor_liouville_prop_lem_2, F.pow, F.pow, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] at h1
    have h2 : α ^ k * β ^ (n - k) * n.choose k ≤ (α + β) ^ n := by
      rw [add_pow]
      exact single_le_sum (f := fun k => α ^ k * β ^ (n - k) * n.choose k) (fun _ _ => by positivity) hk
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, hα, hβ, Real.log_exp, Real.log_exp, mul_add, mul_add, mul_left_comm G, mul_left_comm G,
      mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hC)
    linarith
  have h5 := F.log_sum_le_of_card_lem_6 W y (mul_nonneg h0.le (Real.log_nonneg deriv_coeff_nat_deg_le_lem_6)) (Nat.log 2 (n + 1) + 1) (range (n + 1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) h_mem_hyp_1310
  have core_arithmetic_eq_lem_23628 : (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1) := by
    have := Nat.pow_log_le_self 2 n.succ_ne_zero
    rw [pow_succ']
    gcongr
    exact_mod_cast this
  generalize Nat.log 2 (n + 1) + 1 = m at h5 core_arithmetic_eq_lem_23628
  rw [← hW, F.pow] at h5
  have h7 : n * (F.val (core_arithmetic_eq_lem_4396 (S + T) y) / G) ≤ Real.log (2 ^ m) + Real.log ((α + β) ^ n) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (Real.log_nonneg one_le_two)) m.cast_nonneg
    rw [← mul_div_assoc, div_le_iff₀ h0, Real.log_pow 2]
    linarith
  rw [← Real.exp_nat_mul, pow_one]
  refine (Real.exp_le_exp.2 h7).trans ?_
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  gcongr

theorem exp_sum_le_lem_30 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V → P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (core_arithmetic_eq_lem_4396 (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (core_arithmetic_eq_lem_4396 (T i) y) / G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih =>
    rw [sum_cons, sum_cons]
    refine le_trans ?_ (add_le_add_right ih _)
    by_cases h1 : T i = 0
    · rw [h1, zero_add]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    by_cases h2 : ∑ i ∈ s, T i = 0
    · rw [h2, add_zero]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    exact F.exp_le_lem_486 _ _ y hG h0 h1 h2

private theorem abs_eq_zero_lem_124 (T : (∀ v, X v) → ℚ) {y : V → P} (hg : F.g y = 0) : F.val (core_arithmetic_eq_lem_4396 T y) = 0 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.tensor_liouville_eq_zero_lem_80 T y
  have := F.tensor_liouville_le_lem_2 (TensorRestricts.tensor_liouville_prop_lem_2 T id fun x _ => ⟨x, rfl⟩) y
  rw [F.tensor_liouville_prop_lem_2, hg, zero_mul] at this
  exact le_antisymm this (F.tensor_liouville_le_lem_6 _)

theorem log_card_sum_le_lem_2 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (core_arithmetic_eq_lem_4396 (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hs : 0 ≤ s := (F.tensor_liouville_le_lem_6 _).trans (h i₀ hi₀)
  have h' : ∀ i, F.val (core_arithmetic_eq_lem_4396 (T i) y) ≤ s := fun i => by
    by_cases hi : T i = 0
    · rwa [hi, F.zero]
    · exact h i hi
  rcases (F.log_le_lem_16 y).eq_or_lt with hg | hg
  · rw [F.abs_eq_zero_lem_124 _ hg.symm, ← hg, zero_mul, add_zero]; exact hs
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have h1 := (F.exp_sum_le_lem_30 univ ⟨i₀, mem_univ _⟩ T y le_rfl hg).trans
    (sum_le_card_nsmul _ _ (Real.exp (s / F.g y)) fun i _ =>
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h' i) hg.le))
  rw [card_univ, nsmul_eq_mul, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hg, add_mul,
    div_mul_cancel₀ _ hg.ne'] at h1
  linarith

theorem log_card_le_lem_12 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (core_arithmetic_eq_lem_4396 (T i) y) ≤ s) :
    F.val (core_arithmetic_eq_lem_4396 (sum_eq_of_has_deriv_lem T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, hres⟩ := sum_eq_lem_1062 T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  · rw [h0, F.zero]
    exact add_nonneg hs (mul_nonneg (F.log_le_lem_16 y) (Real.log_natCast_nonneg _))
  · exact F.log_card_sum_le_lem_2 S y (fun i _ => (F.tensor_liouville_le_lem_2 (hres i).tensor_liouville_le_lem_2 y).trans (h i)) h0

theorem tensor_liouville_le_lem_38 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (core_arithmetic_eq_lem_4396 (T i) y) ≤ F.val (core_arithmetic_eq_lem_4396 (sum_eq_of_has_deriv_lem T) y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.tensor_liouville_eq_zero_lem_80, F.tensor_liouville_eq_zero_lem_80]
  · exact F.tensor_liouville_le_lem_2 (CoreArithmeticNs1646.sum_eq_lem_510 T i).tensor_liouville_le_lem_2 y

theorem tensor_liouville_prop_lem_156 {x : CoreArithmeticNs444 P} {N r : ℝ} (hN : x.CoreArithmeticNs948 N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.log_card_sum_le_lem_14 x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)) ?_
  rw [← sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hN hr

theorem tensor_liouville_le_lem_90 {x : CoreArithmeticNs444 P} {N r : ℝ} (hN : x.CoreArithmeticNs948 N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y v) ≤ r) :
    F.val x ≤ r * N := by
  have := F.tensor_liouville_prop_lem_156 (x := core_arithmetic_eq_lem_4396 x.T fun _ => p) hN x.y hr h
  rwa [F.matrix_linear_prop_lem_2592 x.T (fun _ => p) fun _ _ => rfl, zero_add] at this

def tensorLiouvilleDef_10 (f : Q → P) : LogPlacedTensorCost Q where
  val x := F.val { x with y := f ∘ x.y }
  zero y := F.zero _
  mono S T y := F.mono S T _
  mul S T y := F.mul S T _
  push h T y := F.push h T _
  add S T y := F.add S T _
  matrix_linear_prop_lem_2592 T y h := F.matrix_linear_prop_lem_2592 T _ fun u v => congrArg f (h u v)

@[simp] theorem tensor_liouville_eq_lem_760 (f : Q → P) (T : (∀ v, X v) → ℚ) (y : V → Q) :
    (F.tensorLiouvilleDef_10 f).val (core_arithmetic_eq_lem_4396 T y) = F.val (core_arithmetic_eq_lem_4396 T (f ∘ y)) := rfl
@[simp] theorem tensor_liouville_eq_lem_168 (f : Q → P) (y : V → Q) : (F.tensorLiouvilleDef_10 f).g y = F.g (f ∘ y) := rfl
@[simp] theorem tensor_liouville_eq_lem_166 (f : Q → P) (p q : Q) : (F.tensorLiouvilleDef_10 f).d p q = F.d (f p) (f q) := by
  have : f ∘ ![p, q] = ![f p, f q] := by ext i; fin_cases i <;> rfl
  simp only [d, tensor_liouville_eq_lem_168, this]
theorem TensorLiouvilleNs16.tensorLiouvilleDef_10 {O : TensorLiouvilleNs156} {F : LogPlacedTensorCost P} (h : F.TensorLiouvilleNs16 O) (f : Q → P) : (F.tensorLiouvilleDef_10 f).TensorLiouvilleNs16 O :=
  fun S T _ => h S T _

def tensorLiouvilleDef_6 (c : ℝ) (hc : 0 ≤ c) : LogPlacedTensorCost P where
  val x := c * F.val x
  zero y := by rw [F.zero, mul_zero]
  mono S T y h h0 := mul_le_mul_of_nonneg_left (F.mono S T y h h0) hc
  mul S T y hS hT := by rw [F.mul S T y hS hT, mul_add]
  push h T y h0 := by rw [F.push h T y h0]
  add S T y hS hT h := by
    have := mul_le_mul_of_nonneg_left (F.add S T y hS hT h) hc
    rwa [mul_add, mul_max_of_nonneg _ _ hc] at this
  matrix_linear_prop_lem_2592 T y h := by rw [F.matrix_linear_prop_lem_2592 T y h, mul_zero]

@[simp] theorem tensor_liouville_le_lem_36 (c : ℝ) (hc : 0 ≤ c) (x : CoreArithmeticNs444 P) : (F.tensorLiouvilleDef_6 c hc).val x = c * F.val x := rfl
@[simp] theorem tensor_liouville_le_lem_88 (c : ℝ) (hc : 0 ≤ c) (y : V → P) : (F.tensorLiouvilleDef_6 c hc).g y = c * F.g y := mul_div_assoc ..
@[simp] theorem tensor_liouville_le_lem_176 (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.tensorLiouvilleDef_6 c hc).d p q = c * F.d p q := F.tensor_liouville_le_lem_88 ..
theorem TensorLiouvilleNs16.tensorLiouvilleDef_6 {O : TensorLiouvilleNs156} {F : LogPlacedTensorCost P} (h : F.TensorLiouvilleNs16 O) (c : ℝ) (hc : 0 ≤ c) : (F.tensorLiouvilleDef_6 c hc).TensorLiouvilleNs16 O :=
  fun S T y hS hT hS' hT' H => mul_le_mul_of_nonneg_left (h S T y hS hT hS' hT' H) hc

theorem tensor_liouville_eventually_of_tendsto_lem {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → LogPlacedTensorCost P) (f : CoreArithmeticNs444 P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : LogPlacedTensorCost P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).TensorLiouvilleNs16 O) → F.TensorLiouvilleNs16 O := by
  refine ⟨⟨f, fun y => ?_, fun S T y H hS => ?_, fun S T y hS hT => ?_, fun e T y hT => ?_,
    fun S T y hS hT hST => ?_, fun T y hy => ?_⟩, rfl, fun O hO V X Y _ _ _ _ S T y hS hT hS0 val_fld_2864 H => ?_⟩
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y H hS
  · exact tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y hS hT).symm)
  · exact tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push e T y hT).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _)) fun i => (G i).add S T y hS hT hST
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).matrix_linear_prop_lem_2592 T y hy).symm)
  · exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y hS hT hS0 val_fld_2864 H)

theorem tendsto_eventually_lem_12 {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → LogPlacedTensorCost P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : LogPlacedTensorCost P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).TensorLiouvilleNs16 O) → F.TensorLiouvilleNs16 O := by
  choose b hb using h
  have bdd : ∀ x : CoreArithmeticNs444 P, ∃ B, ∀ᶠ i in (𝒰 : Filter ι), (G i).val x ≤ B := fun x => by
    rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨0, .of_forall fun i => ((G i).tensor_liouville_eq_zero_lem_80 x.T x.y).le⟩
    refine ⟨(∑ v, |b (x.y v₀) (x.y v)|) * x.logCardSumDef, ?_⟩
    filter_upwards [eventually_all.2 fun v => hb (x.y v₀) (x.y v)] with i hi
    refine (G i).tensor_liouville_le_lem_90 x.core_arithmetic_le_lem_844 (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
    exact ((hi v).trans (le_abs_self _)).trans
      (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ v))
  have lim : ∀ x : CoreArithmeticNs444 P, ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := fun x => by
    obtain ⟨B, hB⟩ := bdd x
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := 0) (b := B)).ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (le_principal_iff.2 (hB.mono fun i hi => ⟨(G i).tensor_liouville_le_lem_6 x, hi⟩))
    exact ⟨a, ha⟩
  choose f hf using lim
  obtain ⟨F, rfl, hF⟩ := tensor_liouville_eventually_of_tendsto_lem G f hf
  exact ⟨F, hf, hF⟩

theorem tendsto_eq_lem_152 {ι : Type*} {l : Filter ι} {G : ι → LogPlacedTensorCost P} {F : LogPlacedTensorCost P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) := (h _).div_const _

open Classical in
noncomputable def expDef_16 (y : V → P) (G : ℝ) (T : TensorSpectrum.PlacedSiteTensor ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (core_arithmetic_eq_lem_4396 T.f y) / G)

private theorem exp_eq_lem_32 (y : V → P) (G : ℝ) {T : TensorSpectrum.PlacedSiteTensor ℚ V} (hT : T.f ≠ 0) :
    F.expDef_16 y G T = Real.exp (F.val (core_arithmetic_eq_lem_4396 T.f y) / G) := ite_eq_right hT

private theorem tensor_liouville_eq_zero_lem_86 (y : V → P) (G : ℝ) {A : Type} [Fintype A] :
    F.expDef_16 y G (TensorSpectrum.mkPlacedTensor (0 : (V → A) → ℚ)) = 0 := ite_eq_left rfl

theorem tensor_liouville_le_lem_16 [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : TensorSpectrum.IsMultiplicativeSpectrumPoint (F.expDef_16 y G) := by
  have nn : ∀ T, 0 ≤ F.expDef_16 y G T := fun T => by
    unfold expDef_16; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
  have le : ∀ T : TensorSpectrum.PlacedSiteTensor ℚ V, F.expDef_16 y G T ≤ Real.exp (F.val (core_arithmetic_eq_lem_4396 T.f y) / G) := fun T => by
    unfold expDef_16; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  refine ⟨⟨fun S T H => ?_, fun X _ S T => ?_, fun X _ => F.tensor_liouville_eq_zero_lem_86 y G⟩, ?_, fun S T => ?_⟩
  · by_cases hS : S.f = 0
    · rw [expDef_16, ite_eq_left hS]; exact nn T
    · rw [F.exp_eq_lem_32 y G hS, F.exp_eq_lem_32 y G (TensorRestricts.matrix_linear_ne_zero_lem_18 H hS)]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.tensor_liouville_le_lem_2 H y) h0.le)
  · by_cases hS : S = 0
    · rw [hS, zero_add, F.tensor_liouville_eq_zero_lem_86, zero_add]
    by_cases hT : T = 0
    · rw [hT, add_zero, F.tensor_liouville_eq_zero_lem_86, add_zero]
    rw [F.exp_eq_lem_32 y G (T := TensorSpectrum.mkPlacedTensor S) hS, F.exp_eq_lem_32 y G (T := TensorSpectrum.mkPlacedTensor T) hT]
    exact (le _).trans (F.exp_le_lem_486 S T y hG h0 hS hT)
  · rw [F.exp_eq_lem_32 y G (T := 1) CoreArithmeticNs62.one_ne_zero']
    exact (congrArg (fun a => Real.exp (a / G)) (F.tensor_liouville_eq_zero_lem_2 y)).trans (by simp)
  · by_cases h : S.f = 0 ∨ T.f = 0
    · have : (S * T).f = 0 := funext fun z => by
        show S.f _ * T.f _ = 0
        rcases h with h | h <;> simp [h]
      rw [expDef_16, ite_eq_left this]
      rcases h with h | h <;> simp [expDef_16, h]
    · obtain ⟨hS, hT⟩ := not_or.1 h
      rw [F.exp_eq_lem_32 y G hS, F.exp_eq_lem_32 y G hT, F.exp_eq_lem_32 y G (T := S * T) (core_arithmetic_ne_zero_lem_108 hS hT),
        ← Real.exp_add, ← add_div, ← F.mul _ _ y hS hT]
      rfl

theorem tensor_liouville_eq_lem_116 [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    TensorSpectrum.d (F.expDef_16 y G) u v = F.d (y u) (y v) / G := by
  have h : TensorSpectrum.threeSiteGhzOrWittVar ℚ Bool u v v = core_arithmetic_prop_lem_1934 {u, v} := funext fun z => by
    simp [TensorSpectrum.threeSiteGhzOrWittVar, TensorSpectrum.tensor_liouville_eq_lem_104, CoreArithmeticNs62.core_arithmetic_eq_lem_12438]
  rw [TensorSpectrum.d, TensorSpectrum.g, h, F.exp_eq_lem_32 y G (T := TensorSpectrum.mkPlacedTensor (core_arithmetic_prop_lem_1934 {u, v})) (core_arithmetic_ne_zero_lem_664 _), Real.log_exp,
    F.tensor_liouville_prop_lem_76, Fintype.card_bool, Nat.cast_ofNat, div_right_comm,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

theorem log_eq_lem_30 [Fintype P] [DecidableEq P] [Inhabited P] {φ : TensorSpectrum.PlacedSiteTensor ℚ P → ℝ} (h : TensorSpectrum.IsMultiplicativeSpectrumPoint φ) :
    ∃ F : LogPlacedTensorCost P, ∀ x : CoreArithmeticNs444 P, F.val x = Real.log (φ (TensorSpectrum.mkPlacedTensor (PlacedTensorLiouville.push x.y x.T))) := ⟨CoreArithmeticNs62.combinatoricsGraphDef_246 h, fun _ => rfl⟩

end LogPlacedTensorCost

end PlacedTensorLiouville
