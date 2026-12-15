module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTensorLiouvilleLe

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def CoreArithmeticNs2092 (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ CoreArithmeticNs1646 ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem CoreArithmeticNs1646.core_arithmetic_eq_lem_12240 (h : CoreArithmeticNs1646 S T) (c : ℚ) : CoreArithmeticNs1646 (c • S) (c • T) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun x => by rw [core_arithmetic_eq_zero_lem_576, Pi.smul_apply, Pi.smul_apply, hA]⟩

theorem CoreArithmeticNs1646.core_arithmetic_eq_lem_2318 [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : CoreArithmeticNs1646 ((c : ℚ) • S) S := by
  obtain ⟨u⟩ := ‹Nonempty V›
  refine CoreArithmeticNs1646.core_arithmetic_prop_lem_12 (fun v _ => if v = u then c else 1) (fun _ x => x) fun x => ?_
  simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem CoreArithmeticNs2092.matrix_linear_le_lem_14 (h : CoreArithmeticNs2092 H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact (Nat.one_le_cast.2 hq).trans hH

theorem CoreArithmeticNs1646.core_arithmetic_exists_lem_390 (h : CoreArithmeticNs1646 S T) (hH : 1 ≤ H) : CoreArithmeticNs2092 H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem TensorRestricts.core_arithmetic_exists_lem_170 [Nonempty V] (h : TensorRestricts S T) : ∃ H, CoreArithmeticNs2092 H S T := by
  obtain ⟨q, hq, h⟩ := h.card_lt_lem_4
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by simpa using h⟩

theorem CoreArithmeticNs2092.mono (h : CoreArithmeticNs2092 H S T) (hH : H ≤ H') : CoreArithmeticNs2092 H' S T :=
  let ⟨q, hq, h_ne_zero_hyp_4, h⟩ := h
  ⟨q, hq, h_ne_zero_hyp_4.trans hH, h⟩

protected theorem CoreArithmeticNs2092.trans (h : CoreArithmeticNs2092 H S T) (h' : CoreArithmeticNs2092 H' T U) : CoreArithmeticNs2092 (H * H') S U := by
  obtain ⟨q, hq, h_ne_zero_hyp_4, h⟩ := h
  obtain ⟨q', hq', h_step_hyp_25896, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h_ne_zero_hyp_4 h_step_hyp_25896 (by positivity) ((Nat.cast_nonneg q).trans h_ne_zero_hyp_4)
  · have := (h.core_arithmetic_eq_lem_12240 q').trans h'
    rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this

theorem CoreArithmeticNs2092.core_arithmetic_eq_lem_3610 (h : CoreArithmeticNs2092 H S T) (h' : CoreArithmeticNs1646 T U) : CoreArithmeticNs2092 H S U := by
  simpa using h.trans (h'.core_arithmetic_exists_lem_390 le_rfl)

theorem CoreArithmeticNs1646.core_arithmetic_eq_lem_5864 (h : CoreArithmeticNs1646 S T) (h' : CoreArithmeticNs2092 H T U) : CoreArithmeticNs2092 H S U := by
  simpa using (h.core_arithmetic_exists_lem_390 le_rfl).trans h'

protected theorem CoreArithmeticNs2092.tensorKronecker {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : CoreArithmeticNs2092 H S T) (h' : CoreArithmeticNs2092 H' S' T') : CoreArithmeticNs2092 (H * H') (tensorKronecker S S') (tensorKronecker T T') := by
  obtain ⟨q, hq, h_ne_zero_hyp_4, h⟩ := h
  obtain ⟨q', hq', h_step_hyp_25896, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h_ne_zero_hyp_4 h_step_hyp_25896 (by positivity) ((Nat.cast_nonneg q).trans h_ne_zero_hyp_4)
  · convert h.tensorKronecker h' using 1
    funext z
    simp only [tensorKronecker, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring

protected theorem CoreArithmeticNs2092.sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {H : ι → ℝ} (h : ∀ i, CoreArithmeticNs2092 (H i) (S i) (T i)) :
    CoreArithmeticNs2092 (∏ i, H i) (sum_eq_lem_390 S) (sum_eq_lem_390 T) := by
  choose q hq h_ne_zero_hyp_4 h using h
  refine ⟨∏ i, q i, prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => h_ne_zero_hyp_4 i
  · convert CoreArithmeticNs1646.sum_eq_lem_390 h using 1
    funext z
    simp [sum_eq_lem_390, prod_mul_distrib]

protected theorem CoreArithmeticNs2092.tensorPower (h : CoreArithmeticNs2092 H S T) (n : ℕ) : CoreArithmeticNs2092 (H ^ n) (tensorPower n S) (tensorPower n T) := by
  simpa [core_arithmetic_eq_lem_15606] using CoreArithmeticNs2092.sum_eq_lem_390 (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (H := fun _ => H) fun _ => h

theorem CoreArithmeticNs2092.core_arithmetic_prop_of_abs_lem_12 [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H) {m n : ℕ}
    (h : m ≤ n) : CoreArithmeticNs2092 (H ^ (n - m)) (tensorPower m T) (tensorPower n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨t, ht⟩ := hT y
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    exact hy (by simpa using ht)
  have h_step_hyp_11214 : (t.natAbs : ℝ) ≤ H := by simpa [ht] using hH y
  rw [Nat.add_sub_cancel_left]
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.2 matrix_linear_exists_lem_1318) k, ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (by positivity) h_step_hyp_11214 k
  · have h1 : CoreArithmeticNs1646 ((t : ℚ) ^ k • tensorPower m T) (tensorKronecker (tensorPower m T) (tensorPower k T)) :=
      CoreArithmeticNs1646.sub' (fun v x => (x, fun _ => y v)) fun x => by simp [tensorKronecker, tensorPower, ht, mul_comm]
    have h2 := ((CoreArithmeticNs1646.core_arithmetic_eq_lem_2318 (t.sign ^ k) _).trans h1).trans (core_arithmetic_eq_lem_15122 T m k).2
    have h3 : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
      rw [Int.cast_pow, ← mul_pow, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast, Nat.cast_pow]
    rwa [smul_smul, h3] at h2

theorem core_arithmetic_prop_lem_928 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (B : ∀ v, X v → A × Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    tensorLiouvilleDef_120 B (tensorKronecker (core_arithmetic_prop_lem_1934 (A := A) univ) T) x = ∑ a, tensorLiouvilleDef_120 (fun v x y => B v x (a, y)) T x := by
  obtain ⟨u⟩ := ‹Nonempty V›
  simp only [tensorLiouvilleDef_120]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : A × ∀ v, Y v => fun v => (p.1, p.2 v)) ?_ _ _ ?_ ?_
  · rintro ⟨a, y⟩ ⟨a', y'⟩ h
    have h' : ∀ v, a = a' ∧ y v = y' v := fun v => Prod.ext_iff.1 (congrFun h v)
    exact Prod.ext (h' u).1 (funext fun v => (h' v).2)
  · intro z hz
    have : ¬∀ v w, (z v).1 = (z w).1 := fun h =>
      hz ⟨((z u).1, fun v => (z v).2), funext fun v => Prod.ext (h u v) rfl⟩
    simp [tensorKronecker, core_arithmetic_prop_lem_1934, this]
  · intro p
    simp [tensorKronecker, core_arithmetic_prop_lem_1934]

theorem CoreArithmeticNs1646.sum_eq_zero_lem_4 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : CoreArithmeticNs1646 S (tensorKronecker (core_arithmetic_prop_lem_1934 (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, CoreArithmeticNs1646 (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => tensorLiouvilleDef_120 (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB, core_arithmetic_prop_lem_928, Finset.sum_apply]

end PlacedTensorLiouville
