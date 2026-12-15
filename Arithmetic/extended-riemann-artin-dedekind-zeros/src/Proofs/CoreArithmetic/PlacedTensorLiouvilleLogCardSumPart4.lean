module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart22
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart15
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleAbsPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2188Part2
import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclidSqrtAbsPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem log_card_sum_le_lem_76 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : LogPlacedTensorCost P)
    (T : (V → A) → ℚ) (y y' : V → P) :
    F.val (core_arithmetic_eq_lem_4396 T y') ≤ F.val (core_arithmetic_eq_lem_4396 T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  have h := F.log_card_sum_le_lem_14 T y y' (fun _ => univ) fun _ _ _ => mem_univ _
  simpa [← mul_sum] using h

private theorem log_card_le_lem_304 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : LogPlacedTensorCost P)
    (T : (V → A) → ℚ) (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (core_arithmetic_eq_lem_4396 T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := log_card_sum_le_lem_76 F T (fun _ => z) y
  rw [F.matrix_linear_prop_lem_2592 T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem log_card_eq_lem (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem log_card_prod_le_lem {P : Type} (F : LogPlacedTensorCost P) (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) {k : ℕ}
    (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : P) (y : CoreArithmeticNs2748 → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : CoreArithmeticNs2748 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * IsCombinatoricsGraphLtPred14 L k τ M x) ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (fun x : CoreArithmeticNs2748 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * IsCombinatoricsGraphLtPred14 L k τ M x) y) ≤
      #M * F.val (core_arithmetic_eq_lem_4396 (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  let R : (CoreArithmeticNs2748 → ↥Mᶜ → Q) → ℚ := fun u =>
    IsCombinatoricsGraphLtPred14 L k τ M fun l i => if hi : i ∈ M then x₀ l i else u l ⟨i, mem_compl.2 hi⟩
  have hR := log_card_le_lem_304 F R z y ht
  simp only [log_card_eq_lem, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool] at hR
  push_cast [Nat.cast_sub (by simpa using M.card_le_univ : #M ≤ k)] at hR
  calc _ ≤ F.val (core_arithmetic_eq_lem_4396 (tensorKronecker (sum_eq_lem_390 fun _ : ↥M => L 0) R) y) :=
        F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun _ x => (fun i : ↥M => x i, fun i : ↥Mᶜ => x i)) fun x => by
          simp only [tensorKronecker, sum_eq_lem_390, R]
          congr 1
          · exact (prod_coe_sort M fun i => L 0 fun l => x l i).symm
          · exact core_arithmetic_eq_lem_13856 L τ M fun l i hi => by rw [dite_eq_right hi]) y
    _ ≤ _ := F.tensor_liouville_le_lem_8 _ _ y
    _ ≤ _ := by
      rw [F.sum_eq_lem_390 _ (fun i hz => hx₀ (by
        show _ * _ = 0; rw [prod_eq_zero i.prop (by rw [hz]; rfl), zero_mul])) y, sum_const,
        card_univ, Fintype.card_coe, nsmul_eq_mul]
      linarith

theorem log_card_sum_le_lem_22 {P : Type} (F : LogPlacedTensorCost P) (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ)
    {μ : ℕ} (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : CoreArithmeticNs2748 → P) {t : ℝ}
    (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (core_arithmetic_eq_lem_4396 (IsSumProdMemPred2 L k τ) y) ≤
      μ * (F.val (core_arithmetic_eq_lem_4396 (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have matrix_linear_exists_lem_1318 : 0 ≤ t := (F.tensor_liouville_eq_zero_lem_14 _ _).trans (ht (0, true))
  have hc := Real.log_natCast_nonneg (k.choose μ)
  have hsum : F.g y ≤ 4 * t := (F.sum_le_lem_1246 y z).trans <| by
    simpa using sum_le_card_nsmul univ _ t fun l _ => ht l
  by_cases h0 : IsSumProdMemPred2 L k τ = 0
  · rw [h0, F.zero]
    have := mul_nonneg (Nat.cast_nonneg μ) (add_nonneg (F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 (L 0) w))
      (mul_nonneg hQ (sum_nonneg fun l (_ : l ∈ univ) => F.tensor_liouville_eq_zero_lem_14 (w l) (y l))))
    have := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hk)) (mul_nonneg matrix_linear_exists_lem_1318 hQ)
    nlinarith
  rw [(funext (sum_prod_mem_lem_180 L τ hμ)).trans (sum_fn _ _).symm,
    ← sum_coe_sort (powersetCard μ univ)] at h0 ⊢
  refine (F.log_card_sum_le_lem_2 _ y (s := μ * (F.val (core_arithmetic_eq_lem_4396 (L 0) w) + Real.log (Fintype.card Q) *
    ∑ l, F.d (w l) (y l)) + (k - μ) * (4 * t * Real.log (Fintype.card Q)))
    (fun M hM => ?_) h0).trans ?_
  · have h1 := log_card_prod_le_lem F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h1
    have := mul_le_mul_of_nonneg_left (log_card_sum_le_lem_76 F (L 0) w y) (Nat.cast_nonneg μ)
    linarith
  · simp only [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    have := mul_le_mul_of_nonneg_right hsum hc
    linarith

private theorem core_arithmetic_prop_of_sum_lem_52 {P : Type} (G : ConvexMeasureNs1390 P) {g k : ℕ} (hg : 0 < g)
    (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (τ : CoreArithmeticNs2632 g k) (μ : ConvexMeasureIncNs g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0)
    (z : ConvexMeasureIncNs g → P) (Φ : ConvexMeasureIndexNs2 g → P)
    (c : ConvexMeasureIncNs g → CoreArithmeticNs2748 → P) (y : TensorLiouvilleTellNs g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (core_arithmetic_eq_lem_4396 (L 0) (c s)) ≤ σ)
    (sum_eq_zero_of_matrix_lem_4 : ∀ s l, G.d (z s) (Φ (coreArithmeticDef_1676 s l)) ≤ 1 / g)
    (h_sum_hyp : ∑ s, ∑ l, G.d (G.polynomial_rings_eq_lem_2166 (z s) (c s l) (1 / g)) (Φ (coreArithmeticDef_1676 s l)) ≤ ε * g)
    (IsTensorLiouvillePropPred10 : ∀ e, G.d (Φ (coreArithmeticDef_58 e)) (y e) ≤ ε) :
    G.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_of_matrix_lem L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hr : (1 / g : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hg').2 (by exact_mod_cast hg)⟩
  have h_step_hyp_41090 : ∀ s, G.val (core_arithmetic_eq_lem_4396 (IsSumProdMemPred2 L k fun c => (τ s c : ℕ)) (Φ ∘ coreArithmeticDef_1676 s)) ≤
      μ s * σ * (1 / g) + k * Real.log (Fintype.card Q) *
        ∑ l, G.d (G.polynomial_rings_eq_lem_2166 (z s) (c s l) (1 / g)) (Φ (coreArithmeticDef_1676 s l)) +
      (k - μ s) * (4 * (1 / g) * Real.log (Fintype.card Q)) +
        4 * (1 / g) * Real.log (k.choose (μ s)) := by
    intro s
    have hk : μ s ≤ k := (hμ s).trans (τ s 0).is_le
    have h := log_card_sum_le_lem_22 G.toLogPlacedTensorCost L k (fun c => τ s c) (hμ s) hk (z s) (Φ ∘ coreArithmeticDef_1676 s)
      (fun l => G.polynomial_rings_eq_lem_2166 (z s) (c s l) (1 / g)) fun l => sum_eq_zero_of_matrix_lem_4 s l
    have core_arithmetic_eq_lem_15176 := G.toLogPlacedTensorCost.core_arithmetic_eq_lem_300 (L 0) (fun _ => z s) (c s) (fun l => G.polynomial_rings_eq_lem_2166 (z s) (c s l) (1 / g)) hr
      fun l => G.prop_fld_1826 _ _ _ hr
    rw [G.matrix_linear_prop_lem_2592 (L 0) (fun _ => z s) fun _ _ => rfl] at core_arithmetic_eq_lem_15176
    have e1 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 (Nat.cast_nonneg (μ s))
    have e2 := mul_le_mul_of_nonneg_left (hσ s) (by positivity : (0 : ℝ) ≤ μ s * (1 / g))
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk : (μ s : ℝ) ≤ k)
      (mul_nonneg hQ (sum_nonneg fun l _ => G.tensor_liouville_eq_zero_lem_14 _ _ :
        0 ≤ ∑ l, G.d (G.polynomial_rings_eq_lem_2166 (z s) (c s l) (1 / g)) (Φ (coreArithmeticDef_1676 s l))))
    simp only [Function.comp_apply] at h
    linarith
  have hΦ := log_card_sum_le_lem_76 G.toLogPlacedTensorCost (core_arithmetic_prop_of_matrix_lem L τ) (Φ ∘ coreArithmeticDef_58) y
  rw [log_card_eq_lem, Fintype.card_fin] at hΦ
  have h_mem_hyp_1056 := sum_le_card_nsmul univ (fun e => G.d ((Φ ∘ coreArithmeticDef_58) e) (y e)) ε fun e _ => IsTensorLiouvillePropPred10 e
  have h_step_hyp_60452 : G.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_of_matrix_lem L τ) (Φ ∘ coreArithmeticDef_58)) ≤
      ∑ s, G.val (core_arithmetic_eq_lem_4396 (IsSumProdMemPred2 L k fun c => (τ s c : ℕ)) (Φ ∘ coreArithmeticDef_1676 s)) := sum_le_lem_1516 _ _ _
  have hsum := sum_le_sum fun s (_ : s ∈ univ) => h_step_hyp_41090 s
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul] at hsum h_mem_hyp_1056
  push_cast at hsum h_mem_hyp_1056
  have hk := mul_le_mul_of_nonneg_left h_mem_hyp_1056 (mul_nonneg (Nat.cast_nonneg k) hQ)
  have hs := mul_le_mul_of_nonneg_left h_sum_hyp (mul_nonneg (Nat.cast_nonneg k) hQ)
  rw [div_eq_mul_one_div _ (g : ℝ)]
  linarith

theorem log_card_sum_le_lem_80 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (τ : CoreArithmeticNs2632 (2 * m * h) k)
      (μ : ConvexMeasureIncNs (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) (σ : ℝ), IsCoreArithmeticNePred F.d →
      (∀ α, F.val (core_arithmetic_eq_lem_4396 (L 0) (target α)) ≤ σ) →
      F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_of_matrix_lem L τ) fun e => coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)) +
          h * k * q * Real.log (Fintype.card Q) * coreArithmeticDef_1420 F.d ≤
        ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [sum_prop_of_abs_lem_4 (ε := ε / 5) (by positivity), eventually_gt_atTop 0] with m hs hm
  obtain ⟨κ, hκ, hs⟩ := hs
  obtain ⟨γ, hγ, hr⟩ := tensor_liouville_prop_of_abs_lem_6 (coreArithmeticDef_968 (m := m)) 2 κ two_pos hκ (IsMatrixCoeffMatrixEqZeroPred m)
    (TensorLiouvilleNs6.tensor_liouville_eq_lem_850 hm) TensorLiouvilleNs6.abs_le_lem_1898
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  have hq : 32 * (m : ℝ) ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  have h_le_hyp_11494 : 0 ≤ σ := (F.tensor_liouville_le_lem_6 _).trans (hσ fun _ => ⟨0, by omega⟩)
  have h_le_hyp_13728 : ∀ s, (μ s : ℝ) ≤ k := fun s => by exact_mod_cast (hμ s).trans (τ s 0).is_le
  have h_le_hyp_10258 : (0 : ℝ) ≤ h * k * ⌈32 * m / γ⌉₊ * Real.log (Fintype.card Q) :=
    mul_nonneg (by positivity) hQ
  by_cases hlt : coreArithmeticDef_1420 F.d < 8 * √2 - γ
  · have core_arithmetic_eq_lem_15176 := log_card_le_lem_304 F (core_arithmetic_prop_of_matrix_lem L τ) (TensorLiouvilleNs6.polynomial_rings_prop_lem_22 m) (fun e => coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)) (t := 4)
      fun e => TensorLiouvilleNs6.tensor_liouville_eq_zero_lem_18 hm hd _
    have h1 := sum_le_card_nsmul univ (fun s => (μ s : ℝ)) k fun s _ => h_le_hyp_13728 s
    simp only [Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, card_univ, nsmul_eq_mul] at core_arithmetic_eq_lem_15176 h1
    refine le_add_of_nonneg_of_le (div_nonneg ?_ (Nat.cast_nonneg _)) ?_
    · have := sum_nonneg fun s (_ : s ∈ univ) => Real.log_natCast_nonneg (k.choose (μ s))
      have := mul_nonneg (sum_nonneg fun s _ => Nat.cast_nonneg (μ s) : 0 ≤ ∑ s, (μ s : ℝ)) h_le_hyp_11494
      push_cast at *
      nlinarith
    have := mul_le_mul_of_nonneg_left hlt.le h_le_hyp_10258
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg (by positivity) hQ :
      (0 : ℝ) ≤ h * k * Real.log (Fintype.card Q))
    have : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := mul_nonneg (by positivity) hQ
    push_cast at *
    linarith
  · obtain ⟨P', G, i, rfl⟩ := F.IsAbsExistsPred14
    obtain ⟨Φ, hlip, h_step_hyp_47996⟩ := hr G i (fun p q hpq => by simpa using hd p q hpq)
      (by simp only [not_lt, coreArithmeticDef_1420, LogPlacedTensorCost.tensor_liouville_eq_lem_166] at hlt; linarith)
    obtain ⟨hst, IsTensorLiouvillePropPred10⟩ := hs h hh G i Φ hlip h_step_hyp_47996
    exact (add_le_add (core_arithmetic_prop_of_sum_lem_52 G hg L τ μ hμ (fun s => Φ (coreArithmeticDef_2716 s)) (fun j => Φ (coreArithmeticDef_466 j))
      (fun s l => i (target (abelianHeightsDef_4 s) l)) (fun e => i (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e))) (fun s => hσ (abelianHeightsDef_4 s))
      (fun s l => (hlip _ _ (TensorLiouvilleNs6.abs_le_lem_710 s) (TensorLiouvilleNs6.abs_le_lem_2288 _)).trans
        (TensorLiouvilleNs6.abs_eq_lem_1406 s l).le) hst IsTensorLiouvillePropPred10)
      (mul_le_mul_of_nonneg_left (TensorLiouvilleNs6.tensor_liouville_le_lem_60 hm _ hd) h_le_hyp_10258)).trans_eq (by ring)

end CoreArithmeticNs552

end PlacedTensorLiouville
