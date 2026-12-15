module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleExt
import Foundations.TensorSpectrum.CoreArithmeticLe

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville.CoreArithmeticNs144

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def CoreArithmeticNs1474 (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  TensorRestricts S (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) T)

omit [∀ v, Fintype (X v)] in
theorem core_arithmetic_prop_of_card_lem_36 {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (h : Fintype.card A = J) :
    TensorRestricts (core_arithmetic_prop_lem_1934 (A := A) (univ : Finset V)) (core_arithmetic_prop_lem_1934 (A := Fin J) univ) :=
  TensorRestricts.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [core_arithmetic_prop_lem_1934]

theorem CoreArithmeticNs1474.core_arithmetic_prop_of_card_lem_8 {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : TensorRestricts S (tensorKronecker (core_arithmetic_prop_lem_1934 (A := A) univ) T)) : CoreArithmeticNs1474 J S T :=
  h.trans ((core_arithmetic_prop_of_card_lem_36 hA).tensorKronecker (TensorRestricts.core_arithmetic_eq_lem_114 T))

theorem CoreArithmeticNs1474.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h' : TensorRestricts S' S)
    (h : CoreArithmeticNs1474 J S T) : CoreArithmeticNs1474 J S' T := h'.trans h

theorem CoreArithmeticNs1474.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : CoreArithmeticNs1474 J S T)
    (h' : TensorRestricts T T') : CoreArithmeticNs1474 J S T' := h.trans ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker h')

protected theorem CoreArithmeticNs1474.tensorKronecker {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : CoreArithmeticNs1474 J S T) (h' : CoreArithmeticNs1474 J' S' T') : CoreArithmeticNs1474 (J * J') (tensorKronecker S S') (tensorKronecker T T') := by
  refine CoreArithmeticNs1474.core_arithmetic_prop_of_card_lem_8 (A := Fin J × Fin J') (by simp) ((TensorRestricts.tensorKronecker h h').trans ?_)
  refine TensorRestricts.trans (T := tensorKronecker (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) (core_arithmetic_prop_lem_1934 (A := Fin J') univ)) (tensorKronecker T T')) ?_
    ((core_arithmetic_prop_lem_2644 univ).1.tensor_liouville_le_lem_2.tensorKronecker (TensorRestricts.core_arithmetic_eq_lem_114 _))
  exact TensorRestricts.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [tensorKronecker]; ring

protected theorem CoreArithmeticNs1474.tensorPower {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : CoreArithmeticNs1474 J S T) (n : ℕ) :
    CoreArithmeticNs1474 (J ^ n) (tensorPower n S) (tensorPower n T) :=
  CoreArithmeticNs1474.core_arithmetic_prop_of_card_lem_8 (A := Fin n → Fin J) (by simp) <| (TensorRestricts.tensorPower h n).trans <| (core_arithmetic_prop_lem_794 _ _ n).1.tensor_liouville_le_lem_2.trans <|
    (core_arithmetic_prop_lem_2816 univ n).1.tensor_liouville_le_lem_2.tensorKronecker (TensorRestricts.core_arithmetic_eq_lem_114 _)

theorem CoreArithmeticNs1474.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    CoreArithmeticNs1474 (Fintype.card (∀ v, X v)) S T := by
  classical
  refine CoreArithmeticNs1474.core_arithmetic_prop_of_card_lem_8 (A := ∀ v, X v) rfl ((TensorRestricts.tensor_liouville_prop_lem_2 S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one : TensorRestricts (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := TensorRestricts.prod_eq_lem (fun _ _ => 1) hT
  refine TensorRestricts.trans (T := tensorKronecker (core_arithmetic_prop_lem_1934 (A := ∀ v, X v) univ) fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) ?_
    ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker one)
  exact TensorRestricts.sub' (fun _ a => (a, ())) fun x => by simp [tensorKronecker]

theorem abs_eq_lem_184 (S : (∀ v, X v) → ℚ) : TensorRestricts S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact TensorRestricts.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem core_arithmetic_ne_zero_lem_568 (S : (∀ v, X v) → ℚ) : TensorRestricts (push id S) S := TensorRestricts.sub' (fun v z => z v) fun _ => rfl

theorem core_arithmetic_le_lem_3466 [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : LogPlacedTensorCost V, F.val (core_arithmetic_eq_lem_4396 S id) ≤ F.val (core_arithmetic_eq_lem_4396 T id)) {φ : TensorSpectrum.PlacedSiteTensor ℚ V → ℝ} (hφ : TensorSpectrum.IsMultiplicativeSpectrumPoint φ) :
    φ (TensorSpectrum.mkPlacedTensor (push id S)) ≤ φ (TensorSpectrum.mkPlacedTensor (push id T)) := by
  obtain ⟨F, hF⟩ := LogPlacedTensorCost.log_eq_lem_30 hφ
  have diff_on_diff_exists_lem_8 := h F
  rw [hF, hF] at diff_on_diff_exists_lem_8
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_100 h0 (id : V → V))
  have hT := hφ.matrix_linear_le_lem_14 _ t ht
  rcases (hφ.tensor_liouville_le_lem_6 (TensorSpectrum.mkPlacedTensor (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 diff_on_diff_exists_lem_8

theorem core_arithmetic_le_lem_6356 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : LogPlacedTensorCost V, F.val (core_arithmetic_eq_lem_4396 S id) ≤ F.val (core_arithmetic_eq_lem_4396 T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ CoreArithmeticNs1474 J (tensorPower (m * k) S) (tensorPower (m * k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_650 (core_arithmetic_ne_zero_lem_100 h0 (id : V → V)) k)
  obtain ⟨m, J, hm, matrix_eq_zero_lem_168, R, hR, hsum⟩ := TensorSpectrum.det_sum_exists_lem (TensorSpectrum.tensorPower k (push id S)) (TensorSpectrum.tensorPower k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.tensor_liouville_le_lem_6 _) (core_arithmetic_le_lem_3466 h0 h hφ) k
  refine ⟨m, J, hm, matrix_eq_zero_lem_168, ?_⟩
  have polynomial_rings_iff_lem_290 : CoreArithmeticNs1474 J (tensorPower m (tensorPower k (push id S))) (tensorPower m (tensorPower k (push id T))) := by
    have := TensorRestricts.core_arithmetic_prop_lem_8 (S := R) (T := tensorPower m (tensorPower k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (polynomial_rings_iff_lem_290.left ((core_arithmetic_eq_lem_826 S m k).1.tensor_liouville_le_lem_2.trans (((abs_eq_lem_184 S).tensorPower k).tensorPower m))).right
    ((((core_arithmetic_ne_zero_lem_568 T).tensorPower k).tensorPower m).trans (core_arithmetic_eq_lem_826 T m k).2.tensor_liouville_le_lem_2)

theorem CoreArithmeticNs1474.disjointDef [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : CoreArithmeticNs1474 J (tensorPower N S) (tensorPower N T)) (l r : ℕ) :
    CoreArithmeticNs1474 (J ^ l * Fintype.card (∀ v, X v) ^ r) (tensorPower (l * N + r) S) (tensorPower (l * N + r) T) :=
  ((((h.tensorPower l).left (core_arithmetic_eq_lem_826 S l N).1.tensor_liouville_le_lem_2).right (core_arithmetic_eq_lem_826 T l N).2.tensor_liouville_le_lem_2).tensorKronecker ((CoreArithmeticNs1474.card S h0).tensorPower r)).left
    (core_arithmetic_eq_lem_15122 S _ r).1.tensor_liouville_le_lem_2 |>.right (core_arithmetic_eq_lem_15122 T _ r).2.tensor_liouville_le_lem_2

theorem exp_le_of_log_prime_lem {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (matrix_eq_zero_lem_168 : J ≤ 2 ^ m) (hn : l * (m * k) ≤ n) :
    ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by
    by_contra hη
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) ^ l := by exact_mod_cast Nat.pow_le_pow_left matrix_eq_zero_lem_168 l
    _ ≤ (Real.exp 1 ^ m) ^ l := by gcongr
    _ = Real.exp (l * m) := by rw [← pow_mul, ← Real.exp_nat_mul, mul_one, Nat.cast_mul, mul_comm]
    _ ≤ Real.exp (η * n) := by
      refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hn' hη))
      nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg m))]

theorem exp_le_lem_290 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : LogPlacedTensorCost V, F.val (core_arithmetic_eq_lem_4396 S id) ≤ F.val (core_arithmetic_eq_lem_4396 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ CoreArithmeticNs1474 J (tensorPower n S) (tensorPower n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (η / 2))
  rw [div_le_iff₀' (by positivity)] at hk
  have linear_recurrence_eq_lem_476 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨m, J, m0, matrix_eq_zero_lem_168, hcov⟩ := core_arithmetic_le_lem_6356 h0 h k
  set c := Fintype.card (∀ v, X v)
  have h_prod_mem_hyp_4 : ∀ᶠ n : ℕ in atTop, ((c + 1 : ℝ) ^ (m * k)) ≤ Real.exp (η / 2 * n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop _
  filter_upwards [h_prod_mem_hyp_4] with n hn
  have log_height_le_lem_26 : n / (m * k) * (m * k) + n % (m * k) = n := Nat.div_add_mod' n (m * k)
  refine ⟨_, ?_, log_height_le_lem_26 ▸ hcov.disjointDef h0 (n / (m * k)) (n % (m * k))⟩
  have h1 := exp_le_of_log_prime_lem (l := n / (m * k)) hk matrix_eq_zero_lem_168 (Nat.div_mul_le_self n (m * k))
  have h2 : ((c ^ (n % (m * k)) : ℕ) : ℝ) ≤ (c + 1 : ℝ) ^ (m * k) := by
    have := (Nat.pow_le_pow_left (Nat.le_succ c) (n % (m * k))).trans
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 linear_recurrence_eq_lem_476)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)

end PlacedTensorLiouville.CoreArithmeticNs144
