module

public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCoreArithmeticNs2092

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def TensorLiouvilleNs44 (θ acc J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (R : ι → (∀ v, X v) → ℚ) (c : ι → ℝ) (Z : (∀ v, X v) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, CoreArithmeticNs2092 H (R i) T ∧ ∀ x, |(R i x : ℝ)| ≤ H) ∧
    ∀ x, |θ * S x - ∑ i, c i * R i x - Z x| ≤ acc

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
  {H H' θ acc acc' J J' : ℝ}

theorem TensorLiouvilleNs44.mono (h : TensorLiouvilleNs44 θ acc J H S T) (ha : acc ≤ acc') (matrix_eq_zero_lem_168 : J ≤ J') (hH : H ≤ H') :
    TensorLiouvilleNs44 θ acc' J' H' S T := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  exact ⟨ι, _, R, c, W, hι.trans matrix_eq_zero_lem_168, fun i => ⟨(hR i).1.mono hH, fun x => ((hR i).2 x).trans hH⟩,
    fun x => (hx x).trans ha⟩

theorem TensorLiouvilleNs44.right (h : TensorLiouvilleNs44 θ acc J H S T) (h' : CoreArithmeticNs2092 H' T U) :
    TensorLiouvilleNs44 θ acc J (H * H') S U := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  exact ⟨ι, _, R, c, W, hι, fun i => ⟨(hR i).1.trans h', fun x => ((hR i).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR i).1.matrix_linear_le_lem_14) h'.matrix_linear_le_lem_14)⟩, hx⟩

theorem CoreArithmeticNs2092.card_abs_sum_le_lem_20 (h : CoreArithmeticNs2092 H S T) (hS : ∀ x, |(S x : ℝ)| ≤ H) (θ : ℝ) :
    TensorLiouvilleNs44 θ 0 1 H S T :=
  ⟨Unit, inferInstance, fun _ => S, fun _ => θ, 0, by simp, fun _ => ⟨h, hS⟩, fun x => by simp⟩

theorem TensorLiouvilleNs44.polynomial_rings_eq_lem_4 {κ : Type} [Fintype κ] {S' : κ → (∀ v, X v) → ℚ} {c : κ → ℝ}
    {W : (∀ v, X v) → ℤ} (h : ∀ x, |θ * S x - ∑ k, c k * S' k x - W x| ≤ acc)
    (h' : ∀ k, TensorLiouvilleNs44 (c k) acc' J H (S' k) T) :
    TensorLiouvilleNs44 θ (acc + Fintype.card κ * acc') (Fintype.card κ * J) H S T := by
  choose ι _ R d Z hι hR hx using h'
  refine ⟨Σ k, ι k, inferInstance, fun p => R p.1 p.2, fun p => d p.1 p.2,
    fun x => W x + ∑ k, Z k x, ?_, fun p => hR p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum]
    simpa using sum_le_sum fun k (_ : k ∈ univ) => hι k
  · convert (abs_add_le _ _).trans (add_le_add (h x) ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k (_ : k ∈ univ) => hx k x))) using 2
    · simp only [Fintype.sum_sigma, sum_sub_distrib]
      push_cast
      ring
    · simp

@[simp, norm_cast] theorem abs_prod_le_lem_20 (s : SignType) : ((s : ℚ) : ℝ) = s := by
  cases s <;> simp

theorem abs_sum_prod_le_lem_12 (s : V → SignType) : |∏ v, (s v : ℝ)| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by rcases s v with _ | _ | _ <;> simp

theorem prod_prop_of_sum_lem_24 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x) :
    (IsTensorLiouvillePropPred8 A T x : ℝ) = ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y := by
  simp [IsTensorLiouvillePropPred8, tensorLiouvilleDef_120]

theorem abs_sum_prod_le_lem_14 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) :
    CoreArithmeticNs1646 (IsTensorLiouvillePropPred8 A T) T :=
  ⟨fun v a b => A v a b, fun x => by simp only [IsTensorLiouvillePropPred8, SignType.intCast_cast]⟩

theorem abs_sum_prod_le_lem_10 (A : ∀ v, X v → Y v → SignType) (f : (∀ v, Y v) → ℝ) (x : ∀ v, X v) :
    |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ ∑ y, |f y| :=
  (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun y _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sum_prod_le_lem_12 _)

theorem abs_sum_le_lem_50 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    |(IsTensorLiouvillePropPred8 A T x : ℝ)| ≤ ∑ y, |(T y : ℝ)| := by
  rw [prod_prop_of_sum_lem_24]
  exact abs_sum_prod_le_lem_10 A _ x

theorem TensorLiouvilleNs62.card_abs_sum_le_lem_20 {J : ℕ} (h : TensorLiouvilleNs62 θ acc J S T) (hH : 1 ≤ H)
    (hT : ∑ y, |(T y : ℝ)| ≤ H) : TensorLiouvilleNs44 θ acc J H S T := by
  obtain ⟨A, e, W, hx⟩ := h
  exact ⟨Fin J, inferInstance, fun j => IsTensorLiouvillePropPred8 (A j) T, fun j => (2 ^ e j)⁻¹, W, by simp,
    fun j => ⟨(abs_sum_prod_le_lem_14 _ _).core_arithmetic_exists_lem_390 hH, fun x => (abs_sum_le_lem_50 _ _ x).trans hT⟩,
    fun x => by simpa only [div_eq_inv_mul] using hx x⟩

theorem TensorLiouvilleNs44.IsTensorLiouvillePropPred8 {N : ℝ} (h : TensorLiouvilleNs44 θ acc J H T U) (A : ∀ v, X v → Y v → SignType)
    (hN : 1 ≤ N) (hc : (Fintype.card (∀ v, Y v) : ℝ) ≤ N) (ha : 0 ≤ acc) :
    TensorLiouvilleNs44 θ (N * acc) J (N * H) (IsTensorLiouvillePropPred8 A T) U := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  have key : ∀ (f : (∀ v, Y v) → ℝ) (b : ℝ), 0 ≤ b → (∀ y, |f y| ≤ b) → ∀ x : ∀ v, X v,
      |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ N * b := fun f b hb hf x =>
    (abs_sum_prod_le_lem_10 A f x).trans <| (sum_le_sum fun y _ => hf y).trans <| by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hb
  have hH i : 0 ≤ H := zero_le_one.trans (hR i).1.matrix_linear_le_lem_14
  refine ⟨ι, _, fun i => PlacedTensorLiouville.IsTensorLiouvillePropPred8 A (R i), c,
    fun x => ∑ y, (∏ v, (A v (x v) (y v) : ℤ)) * W y, hι, fun i => ⟨((abs_sum_prod_le_lem_14 A _).core_arithmetic_eq_lem_5864
      (hR i).1).mono (le_mul_of_one_le_left (hH i) hN), fun x => ?_⟩, fun x => ?_⟩
  · rw [prod_prop_of_sum_lem_24]
    exact key _ _ (hH i) (hR i).2 x
  · convert key _ _ ha hx x using 2
    simp only [prod_prop_of_sum_lem_24, mul_sum]
    rw [sum_comm]
    push_cast [SignType.intCast_cast]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sub, mul_sub, mul_sum]
    ring_nf

theorem TensorLiouvilleNs44.core_arithmetic_prop_lem_12 {X' : V → Type} [∀ v, Fintype (X' v)] {S' : (∀ v, X' v) → ℚ}
    (h : TensorLiouvilleNs44 θ acc J H S' T) (a : ∀ v, X v → SignType) (g : ∀ v, X v → X' v)
    (hS : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * S' fun v => g v (x v)) : TensorLiouvilleNs44 θ acc J H S T := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  have hp (x : ∀ v, X v) : |∏ v, (a v (x v) : ℝ)| ≤ 1 := abs_sum_prod_le_lem_12 _
  refine ⟨ι, _, fun i x => (∏ v, (a v (x v) : ℚ)) * R i fun v => g v (x v), c,
    fun x => (∏ v, (a v (x v) : ℤ)) * W fun v => g v (x v), hι, fun i => ⟨(CoreArithmeticNs1646.core_arithmetic_prop_lem_12
      (fun v y => a v y) g fun x => by simp [SignType.intCast_cast]).core_arithmetic_eq_lem_5864 (hR i).1,
      fun x => ?_⟩, fun x => ?_⟩
  · push_cast [abs_prod_le_lem_20]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp x) |>.trans ((hR i).2 _)
  · convert mul_le_of_le_one_left (abs_nonneg _) (hp x) |>.trans (hx fun v => g v (x v)) using 1
    rw [hS, ← abs_mul]
    push_cast [SignType.intCast_cast, abs_prod_le_lem_20]
    simp only [mul_sub, mul_sum]
    ring_nf

end PlacedTensorLiouville
