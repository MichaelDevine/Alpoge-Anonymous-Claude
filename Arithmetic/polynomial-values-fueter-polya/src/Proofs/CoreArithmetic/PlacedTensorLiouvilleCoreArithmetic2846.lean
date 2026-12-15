module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSpec
import Proofs.CoreArithmetic.CoreArithmeticNs144CoreArithmeticNs1474
import Proofs.TensorLiouville.CoreArithmeticNs144FiniteIntegrableIntegralEq

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem TensorRestricts.core_arithmetic_prop_lem_2846 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : LogPlacedTensorCost V, F.val (core_arithmetic_eq_lem_4396 S id) ≤ F.val (core_arithmetic_eq_lem_4396 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      TensorRestricts (tensorPower n S) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) (tensorPower n T)) :=
  CoreArithmeticNs144.exp_le_lem_290 h0 h hη

namespace LogPlacedTensorCost
variable {P : Type} (F : LogPlacedTensorCost P)

theorem sum_le_lem_132 {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.tensorLiouvilleDef_10 Sum.inl = F ∧
      ∀ x : CoreArithmeticNs444 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.tensorLiouvilleDef_10 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  exacts [CoreArithmeticNs144.tensor_liouville_le_of_sum_lem F σ hw1, CoreArithmeticNs144.tensor_liouville_le_of_sum_lem_8 F σ hw hw1]

theorem core_arithmetic_eq_lem_300 (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧ F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (core_arithmetic_eq_lem_4396 T m) ≤ (1 - r) * F.val (core_arithmetic_eq_lem_4396 T y) + r * F.val (core_arithmetic_eq_lem_4396 T y') := by
  obtain ⟨G, hG, hle⟩ := F.sum_le_lem_132 (Z := V) (fun b : Bool => cond b r (1 - r))
    (fun b => by cases b <;> simp [hr.1, hr.2]) (by simp) fun b => cond b y' y
  have tensorLiouvilleDef_128 : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hG, tensor_liouville_eq_lem_166]
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := div_le_div_of_nonneg_right (hle (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Bool) univ) ![a, b])) (Real.log_nonneg one_le_two)
    rw [Fintype.sum_bool, add_div, mul_div_assoc, mul_div_assoc] at this
    rw [← F.tensor_liouville_eq_lem_166, ← F.tensor_liouville_eq_lem_166]
    exact this
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h₁ : G.d (.inl (y v)) (.inr v) ≤ r * F.d (y v) (y' v) := by simpa [F.tensor_liouville_eq_zero_lem_36] using hd (.inl (y v)) (.inr v)
    have h₂ : G.d (.inr v) (.inl (y' v)) ≤ (1 - r) * F.d (y v) (y' v) := by
      simpa [F.tensor_liouville_eq_zero_lem_36] using hd (.inr v) (.inl (y' v))
    have det_eq_lem_342 := G.tensor_liouville_le_lem_212 (.inl (y v)) (.inr v) (.inl (y' v))
    rw [tensorLiouvilleDef_128] at det_eq_lem_342
    have cn := G.combinatoricsGraphDef_36 (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr (by rw [tensorLiouvilleDef_128]; linarith)
      (by rw [tensorLiouvilleDef_128]; linarith) (.inl (m v))
    rw [tensorLiouvilleDef_128, tensorLiouvilleDef_128, tensorLiouvilleDef_128, (h v).1, F.log_card_ne_zero_lem (y' v), (h v).2] at cn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have matrix_linear_mem_of_ideal_lem_42 := G.log_card_sum_le_lem_14 T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  have zmodDef_48 := hle (core_arithmetic_eq_lem_4396 T Sum.inr)
  rw [Fintype.sum_bool] at zmodDef_48
  simp only [Function.comp, hz, mul_zero, sum_const_zero, add_zero] at matrix_linear_mem_of_ideal_lem_42
  calc F.val (core_arithmetic_eq_lem_4396 T m) = G.val (core_arithmetic_eq_lem_4396 T (Sum.inl ∘ m)) := by rw [← hG]; rfl
    _ ≤ G.val (core_arithmetic_eq_lem_4396 T Sum.inr) := matrix_linear_mem_of_ideal_lem_42
    _ ≤ r * F.val (core_arithmetic_eq_lem_4396 T y') + (1 - r) * F.val (core_arithmetic_eq_lem_4396 T y) := zmodDef_48
    _ = _ := add_comm ..

end LogPlacedTensorCost

end PlacedTensorLiouville
