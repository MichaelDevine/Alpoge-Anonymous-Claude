module

public import Proofs.CoreArithmetic.CoreArithmeticNs726CoreArithmeticNePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
variable {B Z W V Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]

def IsProdEqZeroPred (θ : B → Z → ℚ) : Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1

theorem prod_eq_lem_442 (T : ConvexMeasureNs1988 B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ) (m : ℕ) :
    tensorPower m (T.abelian_heights_le_lem u θ) = (T.tensorPower m).abelian_heights_le_lem (fun b z i => u b (z i)) fun b z => ∏ i, θ b (z i) := by
  funext x
  simp only [PlacedTensorLiouville.tensorPower, ConvexMeasureNs1988.abelian_heights_le_lem, ConvexMeasureNs1988.tensorPower, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Z) _ _ fun p => ?_
  simp only [Equiv.piComm_apply, Function.swap]
  rw [Finset.prod_comm]

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem core_arithmetic_eq_lem_3662 (T : ConvexMeasureNs1988 B Z W V X) (m ν : ℕ)
    (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.tensorPower (m * ν)).abelian_heights_le_lem (fun b z => (split m ν W).symm (u b (split m ν Z z)))
        (fun b z => θ b (split m ν Z z)) x =
      ((T.tensorPower ν).tensorPower m).abelian_heights_le_lem u θ fun v => split m ν (X v) (x v) := by
  simp only [ConvexMeasureNs1988.abelian_heights_le_lem, ConvexMeasureNs1988.tensorPower]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => split m ν Z) _ _ fun z => ?_
  simp only [Equiv.piCongrRight_apply]
  congr 1
  rw [← Fintype.prod_prod_type']
  refine Eq.symm (Fintype.prod_equiv finProdFinEquiv _ _ fun p => ?_)
  exact congrArg (fun w => T _ w _) (funext fun b => congrArg
    (fun q : Fin m × Fin ν => u b (split m ν Z (z b)) q.1 q.2)
    (finProdFinEquiv.symm_apply_apply p).symm)

private theorem prod_eq_of_sum_lem_46 {J : Type} [Fintype J] [DecidableEq J] (T : ConvexMeasureNs1988 B Z W V X)
    (u : B → Z → W) (key : Z → J) (c : B → J → ℚ) : T.abelian_heights_le_lem u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.abelian_heights_le_lem u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [ConvexMeasureNs1988.abelian_heights_le_lem, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single fun b => key (z b)]
  · simp
  · intro γ _ hγ
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hγ
    exact mul_eq_zero_of_right _
      (mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (ite_eq_right hb.symm)) _)
  · simp

private def cardAbsProdDef [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem core_arithmetic_le_of_log_lem_38 {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => c * (Real.log (m + 1) / m)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul c
  refine sub_nonpos.1 (ge_of_tendsto h1 ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.2 hm)]
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : LogPlacedTensorCost Q) {T : ConvexMeasureNs1988 B Z W V X}
  (y : V → Q)

private theorem core_arithmetic_le_lem_5414 {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, IsProdEqZeroPred θ →
    (T.tensorPower m).abelian_heights_le_lem u θ ≠ 0 → F.val (core_arithmetic_eq_lem_4396 ((T.tensorPower m).abelian_heights_le_lem u θ) y) ≤ m * s) (u : B → Z → W)
    (θ : B → Z → ℚ) (h0 : T.abelian_heights_le_lem u θ ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (T.abelian_heights_le_lem u θ) y) ≤ s := by
  classical
  refine core_arithmetic_le_of_log_lem_38 (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have h1 := PlacedTensorLiouville.core_arithmetic_ne_zero_lem_650 h0 m
  rw [← F.pow]
  rw [prod_eq_lem_442, funext₂ fun b (z : Fin m → Z) =>
      ((prod_fiberwise univ z fun i => θ b (z i)).symm.trans (prod_congr rfl fun a _ =>
        (prod_congr rfl fun i hi => congrArg (θ b) (mem_filter.1 hi).2).trans (prod_const _)) :
        _ = ∏ a, θ b a ^ (cardAbsProdDef z a : ℕ)),
    prod_eq_of_sum_lem_46 _ _ cardAbsProdDef fun b k => ∏ a, θ b a ^ (k a : ℕ)] at h1 ⊢
  refine (F.log_card_sum_le_lem_2 _ y (s := m * s) (fun γ hγ => ?_) h1).trans ?_
  · rw [F.smul (smul_ne_zero_iff.1 hγ).1]
    exact h m hm _ _ (fun _ _ => (ite_eq_or_eq _ _ _).symm) (smul_ne_zero_iff.1 hγ).2
  · push_cast [Fintype.card_fun, Fintype.card_fin, Real.log_pow]
    linarith

theorem core_arithmetic_le_lem_2966 {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, IsProdEqZeroPred θ →
    (T.tensorPower ν).abelian_heights_le_lem u θ ≠ 0 → F.val (core_arithmetic_eq_lem_4396 ((T.tensorPower ν).abelian_heights_le_lem u θ) y) ≤ ν * s) (ν : ℕ)
    (u : B → (Fin ν → Z) → Fin ν → W) (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.tensorPower ν).abelian_heights_le_lem u θ ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 ((T.tensorPower ν).abelian_heights_le_lem u θ) y) ≤ ν * s := by
  obtain rfl | hν := ν.eq_zero_or_pos
  · simpa using log_card_sum_le_lem_40 F ((T.tensorPower 0).abelian_heights_le_lem u θ) y
  refine core_arithmetic_le_lem_5414 F y (fun m hm u' θ' hz coeff_ne_zero_of_val_lem => ?_) u θ h0
  have IsConvexMeasureExistsPred82 := CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun v => split m ν (X v)) (core_arithmetic_eq_lem_3662 T m ν u' θ')
  rw [← F.congr IsConvexMeasureExistsPred82 y]
  exact (h _ (Nat.mul_pos hm hν) _ _ (fun b z => hz b _) (IsConvexMeasureExistsPred82.2.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 coeff_ne_zero_of_val_lem)).trans_eq
    (by push_cast; ring)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
