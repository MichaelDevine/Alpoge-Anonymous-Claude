module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixLinearExpansion

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace CoreArithmeticNs84

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem abs_le_lem_1458 {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ) (z : ∀ v, Fin n → X v) :
    |(tensorPower n x z : ℝ)| ≤ M ^ n := by
  rw [tensorPower, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem exp_abs_sum_le_lem (x : (∀ v, X v) → ℚ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z : ℝ)|, sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  have := single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)
  linarith [Real.add_one_le_exp (∑ z, |(x z : ℝ)|)]

omit [DecidableEq V] in
theorem exp_card_le_of_log_lem {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v) : ℝ) ≤ Real.exp B := by
  refine le_trans ?_ (Real.exp_le_exp.2 hX)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun v _ => Real.le_exp_log _

theorem exp_card_le_of_log_lem_2 {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, mul_comm _ (l : ℝ), Real.exp_nat_mul, two_mul, Real.exp_add]
  gcongr
  exacts [exp_card_le_of_log_lem hX, exp_card_le_of_log_lem hY]

omit [DecidableEq V] in
theorem log_card_sum_le_lem_52 {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hN l.cast_nonneg

end CoreArithmeticNs84

namespace LogPlacedTensorCost.MatrixLinearExpansionNs

variable {F : LogPlacedTensorCost P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem core_arithmetic_prop_lem_794 {l : ℕ} (H : F.MatrixLinearExpansionNs (tensorPower l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b) {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.MatrixLinearExpansionNs (tensorPower l (PlacedTensorLiouville.tensorKronecker x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (core_arithmetic_eq_lem_4396 b y)) := by
  rw [← F.pow]
  exact (H.tensorKronecker (hb.tensorPower l) (CoreArithmeticNs84.abs_le_lem_1458 hβ l)).core_arithmetic_prop_lem_12 (fun _ w => (fun i => (w i).1, fun i => (w i).2))
    fun _ => prod_mul_distrib

theorem IsWittSubspaceLtPred2 {m r l ϱ : ℕ} (H : F.MatrixLinearExpansionNs (tensorPower m x) y θ δ h s) (hx : Integral x) {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) : F.MatrixLinearExpansionNs (tensorPower l (tensorPower ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (core_arithmetic_eq_lem_4396 x y)) := by
  let e : Fin m ⊕ Fin r ≃ Fin l × Fin ϱ := Fintype.equivOfCardEq (by simpa using hm)
  rw [← F.pow]
  refine (H.tensorKronecker (hx.tensorPower r) (CoreArithmeticNs84.abs_le_lem_1458 hM r)).core_arithmetic_prop_lem_12
    (fun _ w => (fun i => w (e (.inl i)).1 (e (.inl i)).2, fun i => w (e (.inr i)).1 (e (.inr i)).2)) fun z => ?_
  simp only [tensorPower, PlacedTensorLiouville.tensorKronecker]
  rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]

theorem log_card_prop_lem_2 {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : TensorLiouvilleNs62 θ acc J S x)
    (H : ∀ θ', F.MatrixLinearExpansionNs x y θ' δ h s) : F.MatrixLinearExpansionNs S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, hA⟩ := hS
  simpa only [Fintype.card_fin] using core_arithmetic_prop_lem_8 (fun j => (H (2 ^ k j)⁻¹).IsTensorLiouvillePropPred8 (A j)) (H 0).tensor_liouville_le_lem_6 (Z₀ := Z)
    fun z => by simpa only [div_eq_inv_mul] using hA z

end LogPlacedTensorCost.MatrixLinearExpansionNs

end PlacedTensorLiouville
