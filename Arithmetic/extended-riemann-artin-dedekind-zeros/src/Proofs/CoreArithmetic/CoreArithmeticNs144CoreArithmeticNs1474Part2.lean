module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleExtPart2
import Foundations.TensorSpectrum.CoreArithmeticLePart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville.CoreArithmeticNs144

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def CoreArithmeticNs1474 (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  TensorRestricts S (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) T)

theorem CoreArithmeticNs1474.core_arithmetic_prop_of_card_lem_8 {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : TensorRestricts S (tensorKronecker (core_arithmetic_prop_lem_1934 (A := A) univ) T)) :
    CoreArithmeticNs1474 J S T := by
  let e := Fintype.equivFinOfCardEq hA
  exact h.trans (TensorRestricts.sub' (fun _ z => (e z.1, z.2)) fun _ => by simp [tensorKronecker, core_arithmetic_prop_lem_1934])

theorem CoreArithmeticNs1474.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h' : TensorRestricts S' S) (h : CoreArithmeticNs1474 J S T) : CoreArithmeticNs1474 J S' T := h'.trans h

theorem CoreArithmeticNs1474.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : CoreArithmeticNs1474 J S T) (h' : TensorRestricts T T') : CoreArithmeticNs1474 J S T' := h.trans ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker h')

protected theorem CoreArithmeticNs1474.tensorKronecker {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : CoreArithmeticNs1474 J S T) (h' : CoreArithmeticNs1474 J' S' T') :
    CoreArithmeticNs1474 (J * J') (tensorKronecker S S') (tensorKronecker T T') := by
  refine CoreArithmeticNs1474.core_arithmetic_prop_of_card_lem_8 (A := Fin J × Fin J') (by simp) <| (TensorRestricts.tensorKronecker h h').trans <|
    TensorRestricts.trans ?_ ((core_arithmetic_prop_lem_2644 univ).1.tensor_liouville_le_lem_2.tensorKronecker (TensorRestricts.core_arithmetic_eq_lem_114 (tensorKronecker T T')))
  exact TensorRestricts.sub' (fun v (z : (Fin J × Y v) × Fin J' × Y' v) => ((z.1.1, z.2.1), z.1.2, z.2.2))
    fun _ => by simp only [tensorKronecker]; ring

protected theorem CoreArithmeticNs1474.tensorPower {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : CoreArithmeticNs1474 J S T)
    (n : ℕ) : CoreArithmeticNs1474 (J ^ n) (tensorPower n S) (tensorPower n T) :=
  CoreArithmeticNs1474.core_arithmetic_prop_of_card_lem_8 (A := Fin n → Fin J) (by simp) <| (TensorRestricts.tensorPower h n).trans <|
    (core_arithmetic_prop_lem_794 _ _ n).1.tensor_liouville_le_lem_2.trans ((core_arithmetic_prop_lem_2816 univ n).1.tensor_liouville_le_lem_2.tensorKronecker (TensorRestricts.core_arithmetic_eq_lem_114 _))

theorem CoreArithmeticNs1474.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    CoreArithmeticNs1474 (Fintype.card (∀ v, X v)) S T := by
  classical
  refine CoreArithmeticNs1474.core_arithmetic_prop_of_card_lem_8 rfl <| (TensorRestricts.tensor_liouville_prop_lem_2 S id fun x _ => ⟨x, rfl⟩).trans <|
    TensorRestricts.trans ?_ ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker (TensorRestricts.prod_eq_lem (fun _ (_ : Unit) => 1) hT))
  exact TensorRestricts.sub' (fun _ a => (a, ())) fun _ => by simp [tensorKronecker]

theorem abs_eq_lem_184 (S : (∀ v, X v) → ℚ) : TensorRestricts S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hx | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => (IsEmpty.false x).elim⟩
  · exact TensorRestricts.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem core_arithmetic_ne_zero_lem_568 (S : (∀ v, X v) → ℚ) : TensorRestricts (push id S) S :=
  TensorRestricts.sub' (fun v z => z v) fun _ => rfl

theorem core_arithmetic_le_lem_3466 [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : LogPlacedTensorCost V, F.val (core_arithmetic_eq_lem_4396 S id) ≤ F.val (core_arithmetic_eq_lem_4396 T id)) {φ : TensorSpectrum.PlacedSiteTensor ℚ V → ℝ}
    (hφ : TensorSpectrum.IsMultiplicativeSpectrumPoint φ) : φ (TensorSpectrum.mkPlacedTensor (push id S)) ≤ φ (TensorSpectrum.mkPlacedTensor (push id T)) := by
  obtain ⟨F, hF⟩ := LogPlacedTensorCost.log_eq_lem_30 hφ
  have key := h F
  rw [hF, hF] at key
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_100 h0 id)
  have h1 := hφ.matrix_linear_le_lem_14 _ t ht
  rcases (hφ.tensor_liouville_le_lem_6 (TensorSpectrum.mkPlacedTensor (push id S))).eq_or_lt with h2 | h2
  · rw [← h2]; linarith
  · exact (Real.log_le_log_iff h2 (by linarith)).1 key

theorem core_arithmetic_le_lem_6356 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : LogPlacedTensorCost V, F.val (core_arithmetic_eq_lem_4396 S id) ≤ F.val (core_arithmetic_eq_lem_4396 T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ CoreArithmeticNs1474 J (tensorPower (m * k) S) (tensorPower (m * k) T) := by
  haveI : Inhabited V := Classical.inhabited_of_nonempty ‹_›
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_650 (core_arithmetic_ne_zero_lem_100 h0 id) k)
  obtain ⟨m, J, hm, matrix_eq_zero_lem_168, R, hR, hS⟩ := TensorSpectrum.det_sum_exists_lem (TensorSpectrum.tensorPower k (push id S))
    (TensorSpectrum.tensorPower k (push id T)) ht fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.tensor_liouville_le_lem_6 _) (core_arithmetic_le_lem_3466 h0 h hφ) k
  refine ⟨m, J, hm, matrix_eq_zero_lem_168, CoreArithmeticNs1474.left ((core_arithmetic_eq_lem_826 S m k).1.tensor_liouville_le_lem_2.trans (((abs_eq_lem_184 S).tensorPower k).tensorPower m))
    (CoreArithmeticNs1474.right ?_ ((((core_arithmetic_ne_zero_lem_568 T).tensorPower k).tensorPower m).trans (core_arithmetic_eq_lem_826 T m k).2.tensor_liouville_le_lem_2))⟩
  have := TensorRestricts.core_arithmetic_prop_lem_8 (T := tensorPower m (tensorPower k (push id T))) hR
  rwa [← hS] at this

theorem CoreArithmeticNs1474.disjointDef [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : CoreArithmeticNs1474 J (tensorPower N S) (tensorPower N T)) (l r : ℕ) :
    CoreArithmeticNs1474 (J ^ l * Fintype.card (∀ v, X v) ^ r) (tensorPower (l * N + r) S) (tensorPower (l * N + r) T) :=
  CoreArithmeticNs1474.left (core_arithmetic_eq_lem_15122 S _ r).1.tensor_liouville_le_lem_2 <| CoreArithmeticNs1474.right (.tensorKronecker (CoreArithmeticNs1474.left (core_arithmetic_eq_lem_826 S l N).1.tensor_liouville_le_lem_2 <|
    CoreArithmeticNs1474.right (h.tensorPower l) (core_arithmetic_eq_lem_826 T l N).2.tensor_liouville_le_lem_2) ((CoreArithmeticNs1474.card S h0).tensorPower r)) (core_arithmetic_eq_lem_15122 T _ r).2.tensor_liouville_le_lem_2

theorem exp_le_of_log_prime_lem {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (matrix_eq_zero_lem_168 : J ≤ 2 ^ m)
    (hn : l * (m * k) ≤ n) : ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ (Real.exp 1 ^ m) ^ l := by
        push_cast; gcongr; exact (Nat.cast_le.2 matrix_eq_zero_lem_168).trans (by push_cast; gcongr)
    _ = Real.exp (l * (m * 1)) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ ≤ Real.exp (η * n) := Real.exp_le_exp.2 (by
        nlinarith [mul_le_mul_of_nonneg_left hn' hη, mul_le_mul_of_nonneg_left hk
          (mul_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg m) : (0 : ℝ) ≤ l * m)])

theorem exp_le_lem_290 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : LogPlacedTensorCost V, F.val (core_arithmetic_eq_lem_4396 S id) ≤ F.val (core_arithmetic_eq_lem_4396 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ CoreArithmeticNs1474 J (tensorPower n S) (tensorPower n T) := by
  have hk : 1 ≤ η / 2 * ⌈2 / η⌉₊ := by
    have := (div_le_iff₀ hη).1 (Nat.le_ceil (2 / η))
    linarith
  obtain ⟨m, J, hm, matrix_eq_zero_lem_168, hc⟩ := core_arithmetic_le_lem_6356 h0 h ⌈2 / η⌉₊
  have hN : 0 < m * ⌈2 / η⌉₊ := Nat.mul_pos hm (Nat.ceil_pos.2 (by positivity))
  filter_upwards [(Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (half_pos hη))).eventually_ge_atTop
      (((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) : ℝ)] with n hn
  refine ⟨_, ?_, Nat.div_add_mod' n (m * ⌈2 / η⌉₊) ▸ hc.disjointDef h0 (n / _) (n % _)⟩
  have h2 : ((Fintype.card (∀ v, X v) ^ (n % (m * ⌈2 / η⌉₊)) : ℕ) : ℝ) ≤
      ((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) := Nat.cast_le.2 <|
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.mod_lt n hN).le)
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul (exp_le_of_log_prime_lem hk matrix_eq_zero_lem_168 (Nat.div_mul_le_self _ _)) (h2.trans hn) (Nat.cast_nonneg _)
    (Real.exp_pos _).le

end PlacedTensorLiouville.CoreArithmeticNs144
