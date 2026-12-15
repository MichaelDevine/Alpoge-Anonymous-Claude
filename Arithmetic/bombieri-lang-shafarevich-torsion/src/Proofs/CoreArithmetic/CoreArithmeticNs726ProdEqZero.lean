module

public import Proofs.CoreArithmetic.CoreArithmeticNs726CoreArithmeticNe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
variable {B Z W V Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]

def IsProdEqZeroPred (θ : B → Z → ℚ) : Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1

theorem prod_eq_lem_442 (T : ConvexMeasureNs1988 B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ) (m : ℕ) :
    tensorPower m (T.abelian_heights_le_lem u θ) = (T.tensorPower m).abelian_heights_le_lem (fun b z i => u b (z i)) fun b z => ∏ i, θ b (z i) := by
  funext x
  simp only [tensorPower, ConvexMeasureNs1988.abelian_heights_le_lem, ConvexMeasureNs1988.tensorPower, Fintype.prod_sum, prod_mul_distrib]
  rw [← (Equiv.piComm fun (_ : B) (_ : Fin m) => Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  rfl

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem core_arithmetic_eq_lem_3662 (T : ConvexMeasureNs1988 B Z W V X) (m ν : ℕ) (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.tensorPower (m * ν)).abelian_heights_le_lem (fun b z => (split m ν W).symm (u b (split m ν Z z))) (fun b z => θ b (split m ν Z z)) x =
      ((T.tensorPower ν).tensorPower m).abelian_heights_le_lem u θ fun v => split m ν (X v) (x v) := by
  simp only [ConvexMeasureNs1988.abelian_heights_le_lem, ConvexMeasureNs1988.tensorPower]
  rw [← (Equiv.piCongrRight fun _ : B => split m ν Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [split, Function.uncurry]

private theorem prod_eq_of_sum_lem_46 {J : Type} [Fintype J] [DecidableEq J] (T : ConvexMeasureNs1988 B Z W V X) (u : B → Z → W)
    (key : Z → J) (c : B → J → ℚ) : T.abelian_heights_le_lem u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.abelian_heights_le_lem u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ConvexMeasureNs1988.abelian_heights_le_lem, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => key (z b))]
  · simp
  · intro γ _ hγ
    rw [Fintype.prod_boole, ite_eq_right fun h => hγ (funext h).symm, zero_mul, mul_zero]
  · simp

private def cardAbsProdDef [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem prod_eq_lem_106 [DecidableEq Z] {m : ℕ} (f : Z → ℚ) (z : Fin m → Z) :
    ∏ i, f (z i) = ∏ a, f a ^ (cardAbsProdDef z a : ℕ) := by
  rw [← prod_fiberwise univ z]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, prod_const]
  rfl

private theorem core_arithmetic_le_of_log_lem_38 {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have diff_on_diff_exists_lem_8 : Tendsto (fun m : ℕ => Real.log (m + 1) / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun m : ℕ => b + c * (Real.log (m + 1) / m)) atTop (𝓝 b) := by
    simpa using (diff_on_diff_exists_lem_8.const_mul c).const_add b
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hm']
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : LogPlacedTensorCost Q) {T : ConvexMeasureNs1988 B Z W V X} (y : V → Q)

private theorem core_arithmetic_le_lem_5414 {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, IsProdEqZeroPred θ → (T.tensorPower m).abelian_heights_le_lem u θ ≠ 0 →
    F.val (core_arithmetic_eq_lem_4396 ((T.tensorPower m).abelian_heights_le_lem u θ) y) ≤ m * s) (u : B → Z → W) (θ : B → Z → ℚ) (h0 : T.abelian_heights_le_lem u θ ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (T.abelian_heights_le_lem u θ) y) ≤ s := by
  classical
  refine core_arithmetic_le_of_log_lem_38 (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have hsum := prod_eq_lem_442 T u θ m
  simp only [prod_eq_lem_106] at hsum
  rw [prod_eq_of_sum_lem_46 (T.tensorPower m) _ cardAbsProdDef fun b τ => ∏ a, θ b a ^ (τ a : ℕ)] at hsum
  have hle := F.log_card_sum_le_lem_2 _ y (s := m * s) (fun γ hγ => by
    rw [F.smul (left_ne_zero_of_smul hγ)]
    exact h m hm _ _ (fun b z => by split_ifs <;> simp) (right_ne_zero_of_smul hγ))
    (hsum ▸ PlacedTensorLiouville.core_arithmetic_ne_zero_lem_650 h0 m)
  rw [← hsum, F.pow] at hle
  simpa [mul_assoc] using hle

theorem core_arithmetic_le_lem_2966 {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, IsProdEqZeroPred θ → (T.tensorPower ν).abelian_heights_le_lem u θ ≠ 0 →
    F.val (core_arithmetic_eq_lem_4396 ((T.tensorPower ν).abelian_heights_le_lem u θ) y) ≤ ν * s) (ν : ℕ) (u : B → (Fin ν → Z) → Fin ν → W)
    (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.tensorPower ν).abelian_heights_le_lem u θ ≠ 0) : F.val (core_arithmetic_eq_lem_4396 ((T.tensorPower ν).abelian_heights_le_lem u θ) y) ≤ ν * s := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simpa using log_card_sum_le_lem_40 F ((T.tensorPower 0).abelian_heights_le_lem u θ) y
  refine core_arithmetic_le_lem_5414 F y (fun m hm u' θ' hθ h_deriv_hyp_28 => ?_) u θ h0
  have hequiv := CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun v => split m ν (X v)) (core_arithmetic_eq_lem_3662 T m ν u' θ')
  rw [← F.congr hequiv, ← mul_assoc, ← Nat.cast_mul]
  exact h _ (Nat.mul_pos hm hν) _ _ (fun b z => hθ b _) (hequiv.2.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 h_deriv_hyp_28)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
