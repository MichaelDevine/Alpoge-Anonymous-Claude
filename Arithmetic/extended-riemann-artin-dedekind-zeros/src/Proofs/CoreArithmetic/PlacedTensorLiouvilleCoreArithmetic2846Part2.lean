module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSpecPart2
import Proofs.CoreArithmetic.CoreArithmeticNs144CoreArithmeticNs1474Part2
import Proofs.TensorLiouville.CoreArithmeticNs144FiniteIntegrableIntegralEqPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem TensorRestricts.core_arithmetic_prop_lem_2846 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : LogPlacedTensorCost V, F.val (core_arithmetic_eq_lem_4396 S id) ≤ F.val (core_arithmetic_eq_lem_4396 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      TensorRestricts (tensorPower n S) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin J) univ) (tensorPower n T)) := by
  exact CoreArithmeticNs144.exp_le_lem_290 h0 h hη

namespace LogPlacedTensorCost
variable {P : Type} (F : LogPlacedTensorCost P)

theorem sum_le_lem_132 {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (σ : Ω → Z → P) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.tensorLiouvilleDef_10 Sum.inl = F ∧
      ∀ x : CoreArithmeticNs444 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.tensorLiouvilleDef_10 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with _ | _
  · exact CoreArithmeticNs144.tensor_liouville_le_of_sum_lem F σ hw1
  · exact CoreArithmeticNs144.tensor_liouville_le_of_sum_lem_8 F σ hw hw1

theorem core_arithmetic_eq_lem_300 (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧
      F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (core_arithmetic_eq_lem_4396 T m) ≤ (1 - r) * F.val (core_arithmetic_eq_lem_4396 T y) + r * F.val (core_arithmetic_eq_lem_4396 T y') := by
  obtain ⟨G, val_fld_2938, hG⟩ := F.sum_le_lem_132 (Z := V) (fun b => cond b r (1 - r))
    (Bool.forall_bool.mpr ⟨sub_nonneg.mpr hr.2, hr.1⟩) (by simp) fun b => cond b y' y
  have hi : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← val_fld_2938]; simp
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := hG (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset (Fin 2))) ![a, b])
    simp only [Fintype.sum_bool, cond_true, cond_false] at this
    rw [← tensor_liouville_eq_lem_166, ← tensor_liouville_eq_lem_166]
    simp only [d, g, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right this (Real.log_nonneg one_le_two)
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h1 := hd (.inl (y v)) (.inr v)
    have h2 := hd (.inr v) (.inl (y' v))
    have h3 := G.tensor_liouville_le_lem_212 (.inl (y v)) (.inr v) (.inl (y' v))
    simp only [Sum.elim_inl, Sum.elim_inr, id, F.tensor_liouville_eq_zero_lem_36, mul_zero, add_zero, zero_add, hi]
      at h1 h2 h3
    have c := G.combinatoricsGraphDef_36 (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr
      (by rw [hi]; linarith) (by rw [hi]; linarith) (.inl (m v))
    rw [hi, hi, hi, F.log_card_ne_zero_lem (y' v), (h v).1, (h v).2] at c
    have c0 : G.d (.inr v) (.inl (m v)) ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm c0 (sq_nonneg _))
  have hm := G.log_card_sum_le_lem_14 T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  simp only [Function.comp_apply, hz, mul_zero, sum_const_zero, add_zero] at hm
  have hb := hG (core_arithmetic_eq_lem_4396 T Sum.inr)
  simp only [Fintype.sum_bool, cond_true, cond_false, tensor_liouville_eq_lem_760, Sum.elim_comp_inr] at hb
  have e : F.val (core_arithmetic_eq_lem_4396 T m) = G.val (core_arithmetic_eq_lem_4396 T (Sum.inl ∘ m)) := by rw [← val_fld_2938]; rfl
  linarith

end LogPlacedTensorCost

end PlacedTensorLiouville
