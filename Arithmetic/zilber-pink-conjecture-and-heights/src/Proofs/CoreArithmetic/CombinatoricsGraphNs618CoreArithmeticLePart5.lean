module

public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixDet34
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNe
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic112
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Mono
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart26
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

private theorem core_arithmetic_le_lem_3450 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (h_lt_hyp_1566 : (k : ℝ) < T ^ 60 + 1) : (k : ℝ) ≤ T ^ 61 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_le_hyp_5506 : T ^ 61 = T ^ 60 * T := by ring
  have h_le_hyp_4054 : 1 ≤ T ^ 60 := one_le_pow₀ val_fld_5822
  nlinarith

private theorem core_arithmetic_le_lem_1728 {T q ρ : ℝ} (hT : 0 < T) (hq : 0 ≤ q) (hρ : ρ ≤ q * (1 - 1 / T)) : ρ ≤ q := by
  have h0 : 0 ≤ 1 / T := by positivity
  nlinarith

private theorem core_arithmetic_le_lem_4564 {n L Y T : ℝ} (hn : 0 ≤ n) (hL : L ≤ Y) (hY : n * Y ≤ T) : n * L ≤ T :=
  le_trans (mul_le_mul_of_nonneg_left hL hn) hY

private theorem core_arithmetic_le_lem_6168 {β T : ℝ} (hβ : 1 ≤ β) (hT : 100 ≤ T) : 1 < β * T := by
  nlinarith

private theorem core_arithmetic_le_lem_3608 {T : ℝ} (hT : 100 ≤ T) : T ^ 61 + 2 + T ≤ T ^ 62 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have a1 : T ≤ T ^ 61 := le_self_pow₀ val_fld_5822 (by norm_num)
  have a2 : T ^ 62 = T ^ 61 * T := by ring
  have a3 : 1 ≤ T ^ 61 := one_le_pow₀ val_fld_5822
  nlinarith

private theorem core_arithmetic_le_lem_3820 {T β hi : ℝ} {k : ℕ} (hT : 100 ≤ T) (hβ : 0 < β) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ (k : ℝ)) : 2 * hi / k ≤ β / T ^ 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_le_hyp_5810 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  rw [div_le_div_iff₀ h_le_hyp_5810 (by positivity)]
  have h4 : 2 * T ^ 4 ≤ T ^ 60 := by
    have a1 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have a2 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by norm_num))
    nlinarith [pow_pos val_fld_2864 4]
  have h5 : 2 * hi * T ^ 2 ≤ 2 * (β * T ^ 2) * T ^ 2 := by
    have := pow_pos val_fld_2864 2
    nlinarith
  have core_arithmetic_eq_lem_23628 : 2 * (β * T ^ 2) * T ^ 2 = β * (2 * T ^ 4) := by ring
  have h7 : β * (2 * T ^ 4) ≤ β * k := mul_le_mul_of_nonneg_left (h4.trans hk) hβ.le
  linarith

private theorem core_arithmetic_le_lem_5698 {T β MatrixLinearNs298 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_le_hyp_13260 : 0 ≤ MatrixLinearNs298) (h_measurable_hyp_14 : MatrixLinearNs298 ≤ β * T ^ 2) :
    ((⌈2 * MatrixLinearNs298 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  push_cast
  have h1 : (⌈2 * MatrixLinearNs298 * T ^ 4⌉₊ : ℝ) < 2 * MatrixLinearNs298 * T ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 2 * MatrixLinearNs298 * T ^ 4 ≤ 2 * (β * T ^ 2) * T ^ 4 := by
    have := pow_pos val_fld_2864 4
    nlinarith
  have h3 : (5 : ℝ) ≤ β * T ^ 6 := by
    have : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ val_fld_5822 (by norm_num))
    nlinarith
  have h4 : 2 * (β * T ^ 2) * T ^ 4 = 2 * (β * T ^ 6) := by ring
  linarith

private theorem core_arithmetic_le_lem_4860 {T β : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) : 100 ≤ β * T ^ 2 := by
  have h : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  nlinarith

private theorem core_arithmetic_le_lem_1552 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : T ^ 60 ≤ (k : ℝ)) : 3 ≤ k := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h3 : (3 : ℝ) ≤ k := le_trans (le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by norm_num))) hk
  exact_mod_cast h3

theorem core_arithmetic_prop_of_prime_card_lem (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) {artinGaloisDef_1328 : ℕ} (prop_fld_2202 : 1 ≤ artinGaloisDef_1328)
    (h_card_lt_hyp : ConvexMeasureNs326 (2000 * (artinGaloisDef_1328 + 100)) sc g) (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T)
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, ConvexMeasureNs1910 sc.n (a α)) (h_mem_hyp_1824 : ∀ α, g.CoreArithmeticNs2604 (a α))
    (polynomial_rings_lt_lem_106 : ∀ α m μ, a α m μ ≤ 1) {MatrixLinearNs298 lo hi : ℝ} (h_le_hyp_1876 : g.β ≤ MatrixLinearNs298) (h_measurable_hyp_14 : MatrixLinearNs298 ≤ g.β * sc.T ^ 2)
    (h_le_hyp_10894 : g.β ≤ lo) (h_exp_hyp_76 : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_eq_hyp_4880 : hi / lo ≤ q₀ * (1 - 1 / sc.T))
    (hint : ∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ)
    (val_fld_2332 : ∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      g.β / sc.T ^ 2 ≤ MatrixLinearNs298 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
      MatrixLinearNs298 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ)
    {N : ℕ} [NeZero N] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
    (X : towerBound → ZMod N) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734)
    (h_mem_hyp_3464 : (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp sc.T) (h_exp_card_le_hyp_4 : (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp sc.T)
    (h_le_hyp_470 : MatrixLinearNs1134 (fun ω => (X ω, T₀ ω, T₁ ω)))
    {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (AlgebraicNumbers β)] (U : ∀ β, towerBound → ZMod (AlgebraicNumbers β))
    (hU : ∀ β, MatrixLinearNs1134 (U β)) (hU₀ : ∀ a, IsConvexMeasureEqPred184 (U (.inl a)) T₀) (hU₁ : ∀ b, IsConvexMeasureEqPred184 (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ (2000 * (artinGaloisDef_1328 + 100)) ≤ AlgebraicNumbers β ∧ (AlgebraicNumbers β : ℝ) ≤ Real.exp sc.T)
    (h_exists_hyp_6 : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω β => E β ω) ∧
      ∀ β, card_abs_prod_le_lem (fun ω => E β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (U β)) ω) ≤ sc.τ / 4)
    (h_eq_hyp_3440 : (AlgebraicNumbers (.inr j) : ℝ) * sc.T ^ (2000 * (artinGaloisDef_1328 + 100)) ≤ N) (hN : (N : ℝ) ≤ Real.exp sc.T)
    {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (c : Fin k → ℤ) (hc : Function.Injective c)
    (h_step_hyp_41694 : ∀ v, 1 ≤ c v ∧ c v ≤ k + 2) (ul : ZMod (q₀ : ℕ) → ℤ)
    (hul : ∀ v, ((ul v : ℤ) : ZMod (q₀ : ℕ)) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + (q₀ : ℕ))
    (h_finrank_le_hyp : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ sc.T ^ 2) (h_log_hyp_402 : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ sc.T ^ 2)
    {h_step_hyp_3844 : ℝ} (h_log_lt_hyp_24 : h_step_hyp_3844 = (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ)
    (prop_fld_2334 : sc.ω.ConvexMeasureNs2124 h_step_hyp_3844 fun P => Function.Injective fun v => (c v : ZMod (P : ℕ)))
    (D : ConvexMeasureNs2026.Data2 w.A.M k) (h_eq_hyp_986 : ∀ v, D.g v = convexMeasureDef_306 (c v)) (h_le_hyp_866 : ∀ v, D.R v = ⌈2 * MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4)
    (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ artinGaloisDef_1328)
    (val_fld_5684 : ∀ v, sc.ω.ConvexMeasureNs2124 h_step_hyp_3844 fun P => ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      CombinatoricsGraphNs150 (sc.τ / 4) E (fun α => α.elim (core_arithmetic_iff_lem_206 X) fun β => core_arithmetic_iff_lem_206 (U β)) →
      dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P sc.n (MatrixLinearNs298.toNNReal • a)
        (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹)
    {core_arithmetic_eq_lem_23704 : ℕ} (h_step_hyp_9328 : core_arithmetic_eq_lem_23704 = ⌈g.β / sc.T ^ 10⌉₊) (v : ZMod (q₀ : ℕ)) :
    CoreArithmeticNs28 q₀ D.matrixLinearDef_38 v core_arithmetic_eq_lem_23704 ≤ g.β ^ 2 * sc.T ^ 40 := by
  classical
  have h_eq_hyp_5988 := h_card_lt_hyp
  obtain ⟨⟨he, -⟩, -, matrix_linear_eq_lem_5150, h_step_hyp_55652, h_step_hyp_41102, h_mem_hyp_2684, h_step_hyp_61194, h_step_hyp_14172, -⟩ := h_card_lt_hyp
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith only [hT]
  have h_le_hyp_6366 : 100000 ≤ 2000 * (artinGaloisDef_1328 + 100) := by omega
  have h_le_hyp_10210 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_step_hyp_55652
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have h_le_hyp_13260 : 0 < MatrixLinearNs298 := lt_of_lt_of_le h_ne_zero_hyp_1696 h_le_hyp_1876
  have h_le_hyp_15048 : 0 < lo := lt_of_lt_of_le h_ne_zero_hyp_1696 h_le_hyp_10894
  have h_le_hyp_13732 : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have h_lt_hyp_1566 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have h_le_hyp_1204 : (k : ℝ) ≤ sc.T ^ 61 := core_arithmetic_le_lem_3450 hT h_lt_hyp_1566
  have prop_fld_1940 : 3 ≤ k := core_arithmetic_le_lem_1552 hT h_le_hyp_13732
  have h_lt_hyp_660 : 0 < k := by omega
  have h_lt_hyp_1290 : (0 : ℝ) < ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.pos
  have h_lt_hyp_894 : 0 ≤ hi / lo := div_nonneg (by linarith) h_le_hyp_15048.le
  have h_le_hyp_4874 : hi / lo ≤ sc.T := (core_arithmetic_le_lem_1728 val_fld_2864 h_lt_hyp_1290.le h_eq_hyp_4880).trans hq₀
  have h_lt_hyp_1352 : (0 : ℝ) < AlgebraicNumbers (.inr j) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_hyp_30354 := CoreArithmeticNs3166.core_arithmetic_le_lem_1210 (T := sc.T) (e := sc.e) (τ := sc.τ) (AlgebraicNumbers := AlgebraicNumbers (.inr j)) (CoreArithmeticNs3504 := N) (k := k)
    (q := ((q₀ : ℕ) : ℝ)) hT h_le_hyp_6366 sc.polynomial_rings_lt_lem_40 he sc.prop_fld_2020 (by positivity) h_le_hyp_1204 h_lt_hyp_1290.le hq₀ h_lt_hyp_1352 h_eq_hyp_3440
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_le_hyp_5384 : 0 ≤ ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * AlgebraicNumbers (.inr j) / N := by positivity
  have h_le_hyp_8702 : 0 ≤ sc.τ / 4 := by have := sc.core_arithmetic_lt_lem_244; positivity
  have prop_fld_1744 : sc.τ / 4 ≤ (sc.T ^ 900)⁻¹ := by linarith only [h_step_hyp_30354, h_le_hyp_5384]
  have h_le_hyp_10686 : ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * AlgebraicNumbers (.inr j) / N ≤ (sc.T ^ 900)⁻¹ := by linarith only [h_step_hyp_30354, h_le_hyp_8702]
  obtain ⟨h_step_hyp_30420, card_fld⟩ := CoreArithmeticNs3166.core_arithmetic_le_lem_6080 (card := Fintype.card (Option (σ₀ ⊕ σ₁))) (k := k) hT h_le_hyp_10210 h_le_hyp_1204
    hcard (by positivity) le_rfl
  have h_le_hyp_4316 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := fun P hP => (sc.computable_exists_lem_38 P hP).1
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have h_step_hyp_8564 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
    have diff_on_diff_exists_lem_8 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith only [h_step_hyp_8564]) (sc.computable_exists_lem_38 P hP).2
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    exact core_arithmetic_le_lem_4564 core_arithmetic_le_lem_1142 diff_on_diff_exists_lem_8 sc.log_le_fld_60
  have h_le_hyp_5008 : 1 < g.β * sc.T := core_arithmetic_le_lem_6168 h_le_hyp_2972 hT
  have hK' : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 h_ne_zero_hyp_1696.le
    have h2 : (g.β * sc.T) ^ 1 < (g.β * sc.T) ^ (2000 * (artinGaloisDef_1328 + 100)) := pow_lt_pow_right₀ h_le_hyp_5008 (by omega)
    rw [pow_one] at h2
    linarith only [h1, h2, h_step_hyp_41102]
  have h_le_hyp_14180 : sc.T ^ 62 ≤ (g.β * sc.T) ^ (2000 * (artinGaloisDef_1328 + 100)) := by
    have h1 : sc.T ^ 62 ≤ sc.T ^ (2000 * (artinGaloisDef_1328 + 100)) := pow_le_pow_right₀ val_fld_5822 (by omega)
    have h2 : sc.T ^ (2000 * (artinGaloisDef_1328 + 100)) ≤ (g.β * sc.T) ^ (2000 * (artinGaloisDef_1328 + 100)) :=
      pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972) _
    linarith only [h1, h2]
  have h_norm_le_hyp_172 : ∀ P ∈ sc.ω.S, k + 2 + (q₀ : ℕ) < (P : ℕ) := by
    intro P hP
    have hsum : ((k + 2 + (q₀ : ℕ) : ℕ) : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by
      rw [← h_step_hyp_61194]
      push_cast
      have h_le_hyp_9790 : sc.T ^ 61 + 2 + sc.T ≤ sc.T ^ 62 := core_arithmetic_le_lem_3608 hT
      linarith only [h_le_hyp_1204, hq₀, h_le_hyp_9790, h_le_hyp_14180, h_step_hyp_41102]
    have h1 := (h_step_hyp_14172 P hP).1
    have h2 : k + 2 + (q₀ : ℕ) ≤ ⌊sc.lo⌋₊ := by exact_mod_cast hsum
    omega
  set V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ := fun α => α.elim (core_arithmetic_iff_lem_206 X) fun β => core_arithmetic_iff_lem_206 (U β) with h_step_hyp_56340
  have h_det_hyp_82 : MatrixLinearNs1134 X := (convex_measure_iff_lem_102.mp h_le_hyp_470).1
  have h_step_hyp_24612 : Indep X (mvpoly_poly_eq_lem_28 T₀ T₁) := (convex_measure_iff_lem_102.mp h_le_hyp_470).2.2
  have h_step_hyp_29060 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact Loc.comp h_det_hyp_82.1 (fun z : ZMod N => ((z.val : ℕ) : ℤ))
    | some β => exact Loc.comp (hU β).1 (fun z : ZMod (AlgebraicNumbers β) => ((z.val : ℕ) : ℤ))
  have h_step_hyp_53970 : ∀ a, IsConvexMeasureEqPred184 (V (some (.inl a))) T₀ := by
    intro a ω ω' h
    show (((U (.inl a) ω).val : ℕ) : ℤ) = (((U (.inl a) ω').val : ℕ) : ℤ)
    rw [hU₀ a ω ω' h]
  have hV₁ : ∀ b, IsConvexMeasureEqPred184 (V (some (.inr b))) T₁ := by
    intro b ω ω' h
    show (((U (.inr b) ω).val : ℕ) : ℤ) = (((U (.inr b) ω').val : ℕ) : ℤ)
    rw [hU₁ b ω ω' h]
  have h_eq_hyp_636 : ∀ v : ZMod (q₀ : ℕ), card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      core_arithmetic_iff_lem_206 X ω + ul v * V (some (.inr j)) ω) ≤ (sc.T ^ 900)⁻¹ := by
    intro v
    have hind : Indep X (fun ω => ul v * V (some (.inr j)) ω) :=
      h_step_hyp_24612.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X) (fun ω ω' h => by
        have h1 : T₁ ω = T₁ ω' := congrArg Prod.snd h
        show ul v * (((U (.inr j) ω).val : ℕ) : ℤ) = ul v * (((U (.inr j) ω').val : ℕ) : ℤ)
        rw [hU₁ j ω ω' h1])
    have hm : ∀ ω, |((ul v * V (some (.inr j)) ω : ℤ) : ℝ)| ≤
        ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * AlgebraicNumbers (.inr j) := by
      intro ω
      have hu1 := (hul v).2.1
      have hu2 := (hul v).2.2
      have zmodDef_48 : (((U (.inr j) ω).val : ℕ) : ℝ) ≤ AlgebraicNumbers (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have combinatorics_graph_mem_of_abs_lem_2 : (0 : ℝ) ≤ (ul v : ℝ) := by
        have : (0 : ℤ) ≤ ul v := by omega
        exact_mod_cast this
      have h_le_hyp_15278 : (ul v : ℝ) ≤ (k : ℝ) + 2 + ((q₀ : ℕ) : ℝ) := by exact_mod_cast hu2
      show |((ul v * (((U (.inr j) ω).val : ℕ) : ℤ) : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_nonneg combinatorics_graph_mem_of_abs_lem_2, abs_of_nonneg (by positivity)]
      exact mul_le_mul h_le_hyp_15278 zmodDef_48 (by positivity) (by positivity)
    exact (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_ne_lem_50 h_det_hyp_82 hind hm).trans h_le_hyp_10686
  have h_ne_hyp_394 : ∀ v w', c w' ≠ ul v := by
    intro v w' h
    have := (h_step_hyp_41694 w').2
    have := (hul v).2.1
    omega
  have hε0 : 0 ≤ h_step_hyp_3844 := by
    rw [h_log_lt_hyp_24]
    have := sc.ω.val_fld_550
    positivity
  have hv' : ∀ v, sc.ω.ConvexMeasureNs2124 h_step_hyp_3844 fun P' => ∀ w', (c w' : ZMod (P' : ℕ)) ≠ (ul v : ZMod (P' : ℕ)) := by
    intro v
    unfold ConvexMeasureNs10.ConvexMeasureNs2124
    refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) hε0
    intro P hP
    simp only [Finset.mem_filter] at hP
    exfalso
    apply hP.2
    intro w' heq
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
    obtain ⟨h_step_hyp_62540, h1b⟩ := h_step_hyp_41694 w'
    have h2 := (hul v).2.1
    have h3 := (hul v).2.2
    have hpos : 0 < ul v - c w' := by omega
    have hle := Int.le_of_dvd hpos heq
    have h_step_hyp_61312 := h_norm_le_hyp_172 P hP.1
    omega
  obtain ⟨h_le_hyp_6578, h_step_hyp_12980, h_fin_place_log_eq_hyp_22⟩ := core_arithmetic_ne_zero_of_exp_lem (g := g) (n := sc.n) ha h_mem_hyp_1824 polynomial_rings_lt_lem_106 h_le_hyp_13260.le h_le_hyp_2972 hK'
  have h_step_hyp_18756 : ∀ α m μ, ((MatrixLinearNs298.toNNReal • a) α m μ : ℝ) ≤ g.β * sc.T ^ 2 := fun α m μ => (h_step_hyp_12980 α m μ).trans h_measurable_hyp_14
  have core_arithmetic_eq_lem_1694 : 2 * hi / k ≤ g.β / sc.T ^ 2 := core_arithmetic_le_lem_3820 hT h_ne_zero_hyp_1696 hhi h_le_hyp_13732
  obtain ⟨hint', h_step_hyp_27264, -⟩ := core_arithmetic_le_lem_4982 (n := sc.n) (i := none) (j := (some (Sum.inr j) : Option (σ₀ ⊕ σ₁))) (β := g.β) (T := sc.T)
    (MatrixLinearNs540 := g.β * sc.T ^ 2) (k := k) h_le_hyp_13260 hhi h_lt_hyp_660 core_arithmetic_eq_lem_1694 hint val_fld_2332
  have hR₀ : ((⌈2 * MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * g.β * sc.T ^ 6 := core_arithmetic_le_lem_5698 hT h_le_hyp_2972 h_le_hyp_13260.le h_measurable_hyp_14
  have h_sum_hyp_258 := CoreArithmeticNs3166.core_arithmetic_le_lem_6804 (c' := artinGaloisDef_1328) (c := 2000 * (artinGaloisDef_1328 + 100)) (R₀ := ⌈2 * MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4) (k := k)
    hT (by omega) prop_fld_2202 h_step_hyp_55652 sc.polynomial_rings_lt_lem_40 he sc.polynomial_rings_le_lem_1844 sc.prop_fld_1558 h_mem_hyp_2684 h_le_hyp_13260.le h_measurable_hyp_14 h_le_hyp_1204 hR₀
  have hε : ((k : ℝ) + 2) * h_step_hyp_3844 ≤ 1 / 2 := by rw [h_log_lt_hyp_24]; exact h_sum_hyp_258.2.2.2
  have hR : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    intro v
    rw [h_le_hyp_866 v]
    exact le_add_of_nonneg_left (by positivity)
  have prop_fld_186 : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤
      (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have prop_fld_806 : 100 ≤ g.β * sc.T ^ 2 := core_arithmetic_le_lem_4860 hT h_le_hyp_2972
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 := by
    have h1 : (sc.T ^ 190)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ val_fld_5822
    exact mul_le_mul_of_nonneg_left (h1.trans h2) h_ne_zero_hyp_1696.le
  have prop_fld_166 := convex_measure_eq_of_abs_zmod_lem (c := 2000 * (artinGaloisDef_1328 + 100)) (by omega) h_eq_hyp_5988 j h_le_hyp_470 hU₀ hU₁ hQb h_exists_hyp_6 h_eq_hyp_3440
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have h_le_hyp_10488 : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; exact val_fld_5822
  have h_eq_hyp_1326 := matrix_linear_prop_of_log_card_lem_8 (w := w) (j := j) (b := MatrixLinearNs298.toNNReal • a) (V := V) (c := c) (D := D)
    (ω := sc.ω) (n := sc.n) (T := sc.T) (MatrixLinearNs540 := g.β * sc.T ^ 2) (lo := lo) (hi := hi) (h_le_hyp_13120 := sc.lo)
    (τ := sc.τ / 4) (h_step_hyp_28944 := (sc.T ^ 900)⁻¹) (ε := h_step_hyp_3844) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R := (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ)) (B := (g.β * sc.T) ^ artinGaloisDef_1328)
    (hT := hT) (hn := hn) (hcard := hcard) (hb := h_le_hyp_6578) (prop_fld_806 := prop_fld_806) (val_fld_3706 := h_step_hyp_18756) (he₁ := he₁)
    (prop_fld_186 := prop_fld_186) (hsupp := h_fin_place_log_eq_hyp_22) (prop_fld_2134 := h_le_hyp_4316) (hint := hint') (hk := prop_fld_1940) (val_fld_2332 := h_step_hyp_27264)
    (hlo := h_le_hyp_2972.trans h_le_hyp_10894) (hlh := h_exp_hyp_76) (hhi := hhi) (hV := h_step_hyp_29060) (prop_fld_166 := prop_fld_166) (hτ := h_le_hyp_8702)
    (prop_fld_1744 := prop_fld_1744) (card_fld := card_fld) (hc := hc) (diff_on_diff_exists_lem_8 := h_finrank_le_hyp) (prop_fld_2334 := prop_fld_2334) (hg := h_eq_hyp_986) (hR := hR)
    (hfin := hfin) (hD := hD) (val_fld_5684 := val_fld_5684) (hε := hε) (hΛ := h_sum_hyp_258.2.1) (X := X) (T₀ := T₀) (T₁ := T₁)
    (h_le_hyp_470 := h_le_hyp_470) (hN := hN) (h_mem_hyp_3464 := h_mem_hyp_3464) (h_exp_card_le_hyp_4 := h_exp_card_le_hyp_4) (h_le_hyp_10942 := rfl) (h_step_hyp_53970 := h_step_hyp_53970) (hV₁ := hV₁) (P := q₀)
    (ul := ul) (hul := fun v => (hul v).1) (h_log_hyp_474 := h_log_hyp_402) (h_ne_hyp_394 := h_ne_hyp_394) (hv' := hv') (h_eq_hyp_636 := h_eq_hyp_636)
    (θ := 1 / sc.T) (hθ := hθ) (h_le_hyp_10488 := h_le_hyp_10488) (h_eq_hyp_4880 := h_eq_hyp_4880)
    (q := max core_arithmetic_eq_lem_23704 (2 * IsLogCardNeZeroPred (g.β * sc.T ^ 2) sc.T)) (hq := le_max_right _ _) (v := v)
  have h_eq_hyp_2228 := mono_eq_of_zmod_lem_2 q₀ D.matrixLinearDef_38 v (le_max_left core_arithmetic_eq_lem_23704 (2 * IsLogCardNeZeroPred (g.β * sc.T ^ 2) sc.T))
  refine le_trans h_eq_hyp_2228 (le_trans h_eq_hyp_1326 ?_)
  rcases le_or_gt 0 (coreArithmeticDef_1628 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁))) k) with h0 | h0
  · exact core_arithmetic_le_lem_3936 hT h_lt_hyp_894 h_le_hyp_4874 h0 h_step_hyp_30420
  · have h1 : 0 ≤ (1 + 1 / (1 / sc.T)) := by positivity
    have h2 : 0 ≤ 5 * (1 + hi / lo) := by positivity
    have h3 : (1 + 1 / (1 / sc.T)) * (5 * (1 + hi / lo) * coreArithmeticDef_1628 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
        (g.β * (sc.T ^ 190)⁻¹) (Fintype.card (Option (σ₀ ⊕ σ₁))) k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 (mul_nonpos_of_nonneg_of_nonpos h2 h0.le)
    have h4 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith only [h3, h4]

end AnalyticZeroFree
