module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart9
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart5
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleAbs
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2188
import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclidSqrtAbs

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem log_card_sum_le_lem_76 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : LogPlacedTensorCost P) (T : (V → A) → ℚ)
    (y y' : V → P) : F.val (core_arithmetic_eq_lem_4396 T y') ≤ F.val (core_arithmetic_eq_lem_4396 T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  rw [mul_sum]
  exact F.log_card_sum_le_lem_14 T y y' (fun _ => univ) fun _ _ _ => mem_univ _

private theorem log_card_le_lem_304 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : LogPlacedTensorCost P) (T : (V → A) → ℚ)
    (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (core_arithmetic_eq_lem_4396 T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := log_card_sum_le_lem_76 F T (fun _ => z) y
  rw [F.matrix_linear_prop_lem_2592 T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem log_card_eq_lem (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem log_card_prod_le_lem {P : Type} (F : LogPlacedTensorCost P) (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) {k : ℕ} (τ : Fin 3 → ℕ)
    (M : Finset (Fin k)) (z : P) (y : CoreArithmeticNs2748 → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : CoreArithmeticNs2748 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * IsCombinatoricsGraphLtPred14 L k τ M x) ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (fun x : CoreArithmeticNs2748 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * IsCombinatoricsGraphLtPred14 L k τ M x) y) ≤
      #M * F.val (core_arithmetic_eq_lem_4396 (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hL : ∀ _ : M, L 0 ≠ 0 := fun i h => prod_ne_zero_iff.1 (left_ne_zero_of_mul hx₀) i i.2 (by rw [h]; rfl)
  let R : (CoreArithmeticNs2748 → {i // i ∉ M} → Q) → ℚ := fun u => IsCombinatoricsGraphLtPred14 L k τ M fun l i => if h : i ∈ M then x₀ l i else u l ⟨i, h⟩
  have hres : TensorRestricts (fun x : CoreArithmeticNs2748 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * IsCombinatoricsGraphLtPred14 L k τ M x)
      (tensorKronecker (sum_eq_lem_390 (X := fun (_ : M) (_ : CoreArithmeticNs2748) => Q) fun _ => L 0) R) :=
    TensorRestricts.sub' (fun _ a => (fun i => a i, fun i => a i)) fun x => by
      rw [← prod_coe_sort M, core_arithmetic_eq_lem_13856 L τ M (z' := fun l i => if i ∈ M then x₀ l i else x l i)
        fun l i hi => (ite_eq_right hi).symm]
      rfl
  refine (F.tensor_liouville_le_lem_2 hres y).trans ((F.tensor_liouville_le_lem_8 _ _ y).trans (add_le_add (le_of_eq ?_) ?_))
  · rw [F.sum_eq_lem_390 _ hL, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  · refine (log_card_le_lem_304 F R z y ht).trans_eq ?_
    have hk : #M ≤ k := by simpa using card_le_univ M
    rw [log_card_eq_lem, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Nat.cast_sub hk]
    simp only [CoreArithmeticNs2748, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring

theorem log_card_sum_le_lem_22 {P : Type} (F : LogPlacedTensorCost P) (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) {μ : ℕ}
    (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : CoreArithmeticNs2748 → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (core_arithmetic_eq_lem_4396 (IsSumProdMemPred2 L k τ) y) ≤ μ * (F.val (core_arithmetic_eq_lem_4396 (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hC := Real.log_natCast_nonneg (k.choose μ)
  have matrix_linear_exists_lem_1318 : 0 ≤ t := (F.tensor_liouville_eq_zero_lem_14 ..).trans (ht default)
  have hg : F.g y ≤ 4 * t := (F.sum_le_lem_1246 y z).trans (by simpa using sum_le_card_nsmul univ _ t fun l _ => ht l)
  have hsum : IsSumProdMemPred2 L k τ = ∑ M : powersetCard μ (univ : Finset (Fin k)),
      fun x : CoreArithmeticNs2748 → Fin k → Q => (∏ i ∈ M.1, L 0 fun l => x l i) * IsCombinatoricsGraphLtPred14 L k τ M x := funext fun x => by
    rw [sum_prod_mem_lem_180 L τ hμ, Finset.sum_apply, ← sum_coe_sort]
  by_cases h0 : IsSumProdMemPred2 L k τ = 0
  · have hd : 0 ≤ ∑ l, F.d (w l) (y l) := sum_nonneg fun _ _ => F.tensor_liouville_eq_zero_lem_14 ..
    have core_arithmetic_eq_lem_15176 := F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 (L 0) w)
    have hk' : (0 : ℝ) ≤ k - μ := sub_nonneg.2 (by exact_mod_cast hk)
    rw [h0, F.zero]
    positivity
  rw [hsum] at h0 ⊢
  refine (F.log_card_sum_le_lem_2 _ y (fun M hM => ?_) h0).trans (add_le_add le_rfl ?_)
  · have h := log_card_prod_le_lem F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (log_card_sum_le_lem_76 F (L 0) w y) μ.cast_nonneg) le_rfl)
  · rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hg hC

private theorem core_arithmetic_prop_of_sum_lem_52 {P : Type} (G : ConvexMeasureNs1390 P) {g k : ℕ} (hg : 0 < g) (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ)
    (τ : CoreArithmeticNs2632 g k) (μ : ConvexMeasureIncNs g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0) (z : ConvexMeasureIncNs g → P) (Φ : ConvexMeasureIndexNs2 g → P)
    (c : ConvexMeasureIncNs g → CoreArithmeticNs2748 → P) (y : TensorLiouvilleTellNs g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (core_arithmetic_eq_lem_4396 (L 0) (c s)) ≤ σ)
    (sum_eq_zero_of_matrix_lem_4 : ∀ s l, G.d (z s) (Φ (coreArithmeticDef_1676 s l)) ≤ 1 / g)
    (h_sum_hyp : ∑ s, ∑ l, G.d (G.polynomial_rings_eq_lem_2166 (z s) (c s l) (1 / g)) (Φ (coreArithmeticDef_1676 s l)) ≤ ε * g)
    (IsTensorLiouvillePropPred10 : ∀ e, G.d (Φ (coreArithmeticDef_58 e)) (y e) ≤ ε) :
    G.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_of_matrix_lem L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hk : ∀ s, μ s ≤ k := fun s => (hμ s).trans (τ s 0).is_le
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr : 1 / (g : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg1⟩
  have hw : ∀ s, G.val (core_arithmetic_eq_lem_4396 (L 0) fun l => G.polynomial_rings_eq_lem_2166 (z s) (c s l) (1 / g)) ≤ 1 / g * σ := fun s => by
    have h := G.core_arithmetic_eq_lem_300 (L 0) (fun _ => z s) (c s) _ hr fun l => G.prop_fld_1826 (z s) (c s l) _ hr
    rw [G.matrix_linear_prop_lem_2592 (L 0) (fun _ => z s) fun _ _ => rfl, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hσ s) hr.1)
  have h_step_hyp_41090 : ∀ s, G.val (core_arithmetic_eq_lem_4396 (IsSumProdMemPred2 L k fun c => τ s c) (Φ ∘ coreArithmeticDef_1676 s)) ≤
      (μ s * σ + (k - μ s) * (4 * Real.log (Fintype.card Q)) + 4 * Real.log (k.choose (μ s))) / g +
        k * Real.log (Fintype.card Q) * ∑ l, G.d (G.polynomial_rings_eq_lem_2166 (z s) (c s l) (1 / g)) (Φ (coreArithmeticDef_1676 s l)) := fun s => by
    have h := log_card_sum_le_lem_22 G.toLogPlacedTensorCost L k (fun c => τ s c) (hμ s) (hk s) (z s) (Φ ∘ coreArithmeticDef_1676 s)
      (fun l => G.polynomial_rings_eq_lem_2166 (z s) (c s l) (1 / g)) (sum_eq_zero_of_matrix_lem_4 s)
    have h1 := mul_le_mul_of_nonneg_left (hw s) (μ s).cast_nonneg
    have h2 := mul_le_mul_of_nonneg_right (show (μ s : ℝ) ≤ k by exact_mod_cast hk s)
      (mul_nonneg hQ (sum_nonneg (s := univ) fun l _ => G.tensor_liouville_eq_zero_lem_14 (G.polynomial_rings_eq_lem_2166 (z s) (c s l) (1 / g)) (Φ (coreArithmeticDef_1676 s l))))
    simp only [Function.comp] at h ⊢
    rw [div_eq_mul_one_div]
    linarith
  have h_eq_hyp_3886 := (sum_le_lem_1516 G.toLogPlacedTensorCost _ Φ).trans (sum_le_sum fun s _ => h_step_hyp_41090 s)
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, mul_comm _ (k : ℝ)] at h_eq_hyp_3886
  have h_mem_hyp_1056 : ∑ e, G.d (Φ (coreArithmeticDef_58 e)) (y e) ≤ 4 * g * ε := by
    refine (sum_le_card_nsmul univ _ ε fun e _ => IsTensorLiouvillePropPred10 e).trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have matrix_linear_mem_of_ideal_lem_42 := log_card_sum_le_lem_76 G.toLogPlacedTensorCost (core_arithmetic_prop_of_matrix_lem L τ) (Φ ∘ coreArithmeticDef_58) y
  rw [log_card_eq_lem, Fintype.card_fin] at matrix_linear_mem_of_ideal_lem_42
  have h_log_le_hyp_818 : 0 ≤ k * Real.log (Fintype.card Q) := by positivity
  have h1 := mul_le_mul_of_nonneg_left h_sum_hyp h_log_le_hyp_818
  have h2 := mul_le_mul_of_nonneg_left h_mem_hyp_1056 h_log_le_hyp_818
  unfold core_arithmetic_prop_of_matrix_lem at matrix_linear_mem_of_ideal_lem_42 ⊢
  simp only [Function.comp] at matrix_linear_mem_of_ideal_lem_42 h_eq_hyp_3886
  linarith

theorem log_card_sum_le_lem_80 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (τ : CoreArithmeticNs2632 (2 * m * h) k)
      (μ : ConvexMeasureIncNs (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) (σ : ℝ), IsCoreArithmeticNePred F.d →
      (∀ α, F.val (core_arithmetic_eq_lem_4396 (L 0) (target α)) ≤ σ) →
      F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_of_matrix_lem L τ) fun e => coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)) + h * k * q * Real.log (Fintype.card Q) * coreArithmeticDef_1420 F.d ≤
        ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [sum_prop_of_abs_lem_4 (show 0 < ε / 5 by positivity), eventually_gt_atTop 0] with m ⟨κ, hκ, h_sum_hyp⟩ hm
  obtain ⟨γ, hγ, h_step_hyp_35534⟩ :=
    tensor_liouville_prop_of_abs_lem_6 coreArithmeticDef_968 2 κ two_pos hκ (IsMatrixCoeffMatrixEqZeroPred m) (TensorLiouvilleNs6.tensor_liouville_eq_lem_850 hm) TensorLiouvilleNs6.abs_le_lem_1898
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hq : 32 * m ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  generalize ⌈32 * m / γ⌉₊ = q at hq ⊢
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  by_cases hdiag : coreArithmeticDef_1420 F.d < 8 * √2 - γ
  ·
    have h_eq_hyp_604 := log_card_le_lem_304 F (core_arithmetic_prop_of_matrix_lem L τ) (TensorLiouvilleNs6.polynomial_rings_prop_lem_22 m) (fun e => coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e))
      fun _ => TensorLiouvilleNs6.tensor_liouville_eq_zero_lem_18 hm hd _
    rw [log_card_eq_lem] at h_eq_hyp_604
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h_eq_hyp_604
    have h_le_hyp_11494 : 0 ≤ σ := (F.tensor_liouville_le_lem_6 _).trans (hσ fun _ => ⟨0, by omega⟩)
    have hk : ∑ s, (μ s : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 := by
      refine (sum_le_card_nsmul univ _ (k : ℝ) fun s _ => ?_).trans_eq ?_
      · exact_mod_cast (hμ s).trans (τ s 0).is_le
      · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    have hC : 0 ≤ ∑ s, Real.log (k.choose (μ s)) := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    have hk' := sub_nonneg.2 hk
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 := mul_le_mul_of_nonneg_left hdiag.le (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ h * k * Real.log (Fintype.card Q) by positivity)
    have h3 : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := by positivity
    push_cast at h_eq_hyp_604
    linarith
  · obtain ⟨P, G, ι, rfl⟩ := F.IsAbsExistsPred14
    simp only [coreArithmeticDef_1420, LogPlacedTensorCost.tensor_liouville_eq_lem_166, not_lt] at hdiag
    obtain ⟨Φ, hlip, h_step_hyp_47996⟩ := h_step_hyp_35534 G ι (fun p p' hp => by simpa using hd p p' hp) (by linarith)
    obtain ⟨h₁, h₂⟩ := h_sum_hyp h hh G ι Φ hlip h_step_hyp_47996
    have zmodDef_48 := core_arithmetic_prop_of_sum_lem_52 G hg L τ μ hμ (fun s => Φ (coreArithmeticDef_2716 s)) (fun e => Φ (coreArithmeticDef_466 e))
      (fun s l => ι (target (abelianHeightsDef_4 s) l)) (fun e => ι (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e))) (fun s => hσ (abelianHeightsDef_4 s))
      (fun s l => (hlip _ _ (TensorLiouvilleNs6.abs_le_lem_710 s) (TensorLiouvilleNs6.abs_le_lem_2288 _)).trans_eq (TensorLiouvilleNs6.abs_eq_lem_1406 s l)) h₁ h₂
    have h1 := mul_le_mul_of_nonneg_left (TensorLiouvilleNs6.tensor_liouville_le_lem_60 hm _ hd)
      (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    refine (add_le_add zmodDef_48 h1).trans_eq ?_
    ring

end CoreArithmeticNs552

end PlacedTensorLiouville
