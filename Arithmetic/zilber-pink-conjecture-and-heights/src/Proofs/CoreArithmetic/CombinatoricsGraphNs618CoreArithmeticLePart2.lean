module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618MatrixLinearExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodLe38
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe440
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogInjAbs
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic112
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ArtinGaloisLe
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixDet34
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Mono
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNe
public import Proofs.WittSubspace.PlacedTensorLiouvilleMvpolyPolyEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
namespace CoreArithmeticNs3166
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

theorem core_arithmetic_le_lem_1254 {t G e M Λ A K R : ℝ} {c' m : ℕ} (ht : 100 ≤ t) (hG : t ≤ G) (he : 0 < e)
    (matrix_linear_eq_zero_lem_1192 : e ≤ 1 / t) (hM : t ≤ M) (h_ne_zero_hyp_1368 : 0 ≤ A) (hA : A ≤ M ^ 2) (hK0 : 0 ≤ K) (hK : K ≤ M ^ 61) (h_step_hyp_14068 : 0 ≤ R)
    (hR : R ≤ 7 * M ^ 6) (hm : 10 * c' + 670 ≤ m) (h_le_hyp_7142 : (G / e) ^ 20 ≤ Λ) (h_step_hyp_6306 : M ^ (2 * m) ≤ Λ) :
    ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10 ≤ Λ := by
  have hM1 : 1 ≤ M := by linarith
  have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
  have hP : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => pow_le_pow_right₀ hM1 h
  have h_ne_zero_hyp_806 : 0 ≤ M ^ (c' + 6) := by positivity
  have h_le_hyp_4606 : 1 ≤ M ^ (c' + 6) := one_le_pow₀ hM1
  have hb1 : M ^ 2 ≤ M ^ (c' + 6) := hP (by omega)
  have hb2 : M ^ 6 ≤ M ^ (c' + 6) := hP (by omega)
  have h_mem_hyp_4052 : M ^ c' ≤ M ^ (c' + 6) := hP (by omega)
  have polynomial_rings_eq_lem_2624 : t ^ 2 + 100 ≤ 2 * M ^ 2 := by nlinarith
  have hS : (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 ≤ 13 * G * M ^ (c' + 6) := by
    have h1 : A * G ≤ G * M ^ (c' + 6) := by
      have := mul_le_mul_of_nonneg_left (hA.trans hb1) h_ne_zero_hyp_1506
      linarith [mul_comm A G]
    have h2 : R ≤ 7 * G * M ^ (c' + 6) := by nlinarith
    have h3 : M ^ c' ≤ G * M ^ (c' + 6) := by nlinarith
    have h4 : t ^ 2 + 100 ≤ 2 * G * M ^ (c' + 6) := by nlinarith
    nlinarith
  have hK2 : K + 2 ≤ 3 * M ^ 61 := by
    have : 1 ≤ M ^ 61 := one_le_pow₀ hM1
    linarith
  have h_le_hyp_7200 : 0 ≤ (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 := by positivity
  have hX : (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) ≤ 39 * G * M ^ (c' + 67) := by
    calc (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)
        ≤ (3 * M ^ 61) * (13 * G * M ^ (c' + 6)) := mul_le_mul hK2 hS h_le_hyp_7200 (by positivity)
      _ = 39 * G * M ^ (c' + 67) := by ring
  have h_step_hyp_61424 : 0 ≤ (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) := by positivity
  have hte : t ≤ 1 / e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left matrix_linear_eq_zero_lem_1192 (by linarith : (0 : ℝ) ≤ t)
    rw [mul_one_div_cancel (by linarith)] at this
    linarith
  have h_eq_hyp_7130 : (39 : ℝ) * G ≤ G / e := by
    rw [div_eq_mul_one_div]
    nlinarith
  have hQ : (39 * G * M ^ (c' + 67)) ^ 10 ≤ (G / e) ^ 10 * M ^ m := by
    calc (39 * G * M ^ (c' + 67)) ^ 10 = (39 * G) ^ 10 * M ^ (10 * c' + 670) := by ring
      _ ≤ (G / e) ^ 10 * M ^ m :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h_eq_hyp_7130 10) (hP hm) (by positivity) (by positivity)
  have h_le_hyp_6862 : 0 ≤ Λ := le_trans (by positivity) h_le_hyp_7142
  have h_le_hyp_14308 : (G / e) ^ 10 * M ^ m ≤ Λ := by
    have hsq : ((G / e) ^ 10 * M ^ m) ^ 2 ≤ Λ ^ 2 := by
      calc ((G / e) ^ 10 * M ^ m) ^ 2 = (G / e) ^ 20 * M ^ (2 * m) := by ring
        _ ≤ Λ * Λ := mul_le_mul h_le_hyp_7142 h_step_hyp_6306 (by positivity) h_le_hyp_6862
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero h_le_hyp_6862 hsq
  calc ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10
      ≤ (39 * G * M ^ (c' + 67)) ^ 10 := pow_le_pow_left₀ h_step_hyp_61424 hX 10
    _ ≤ Λ := hQ.trans h_le_hyp_14308

theorem core_arithmetic_le_lem_1350 {t K Λ : ℝ} (ht : 100 ≤ t) (hK0 : 0 ≤ K) (hK : K ≤ t ^ 61) (hΛ : t ^ 187 ≤ Λ) :
    1 / 10 + (K + 1) * ((t ^ 190)⁻¹ + 4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have h_le_hyp_5506 : 1 ≤ t ^ 61 := one_le_pow₀ core_arithmetic_eq_lem_1284
  have hK1 : K + 1 ≤ 2 * t ^ 61 := by linarith
  have h_le_hyp_11962 : 10000 ≤ t ^ 129 := by
    have : t ^ 2 ≤ t ^ 129 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
    nlinarith
  have h_step_hyp_51558 : t ^ 190 = t ^ 61 * t ^ 129 := by ring
  have h_lt_hyp_1156 : 0 < t ^ 190 := by positivity
  have hA : (K + 1) * (t ^ 190)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h_lt_hyp_1156, h_step_hyp_51558]
    nlinarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_le_hyp_10142 : 0 ≤ t ^ 185 := by positivity
  have h_step_hyp_50884 : t ^ 187 = t ^ 185 * t ^ 2 := by ring
  have h_step_hyp_36490 : (K + 1) ^ 3 ≤ (2 * t ^ 61) ^ 3 := pow_le_pow_left₀ (by linarith) hK1 3
  have hB : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have heq : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) = 4 * (K + 1) ^ 3 * (t ^ 2 + 1) / Λ := by ring
    rw [heq, div_le_iff₀ h_le_hyp_6862]
    have polynomial_rings_eq_lem_2624 : t ^ 2 + 1 ≤ 2 * t ^ 2 := by nlinarith
    have h_dvd_hyp_98 : (2 * t ^ 61) ^ 3 = 8 * t ^ 183 := by ring
    have hX : 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 64 * t ^ 185 := by
      calc 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 4 * (8 * t ^ 183) * (2 * t ^ 2) := by
            apply mul_le_mul (by nlinarith) polynomial_rings_eq_lem_2624 (by positivity) (by positivity)
        _ = 64 * t ^ 185 := by ring
    have h_ne_hyp_304 : 10000 ≤ t ^ 2 := by nlinarith
    nlinarith
  nlinarith

theorem core_arithmetic_le_lem_4956 {t C τ e : ℝ} (ht : 100 ≤ t) (val_fld_5594 : 0 ≤ C) (hC : C ≤ t) (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ (e / t) ^ 4)
    (he : 0 < e) (matrix_linear_eq_zero_lem_1192 : e ≤ 1 / t) : 8 * C * (τ / 4) ≤ 1 / 2 := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  set s := e / t with hs
  have hs0 : 0 ≤ s := by positivity
  have primeSpectrumIdealPrimeDef : t * s = e := by rw [hs]; field_simp
  have hinv : 1 / t ≤ 1 / 100 := by
    rw [div_le_div_iff₀ matrix_linear_exists_lem_1318 (by norm_num)]; linarith
  have hts' : t * s ≤ 1 / 100 := by linarith
  have hs1 : s ≤ 1 := by
    have : s ≤ t * s := by nlinarith
    linarith
  have h_le_hyp_13608 : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  have h_eq_hyp_8508 : C * τ ≤ t * s ^ 4 := mul_le_mul hC hτ h_le_hyp_8702 matrix_linear_exists_lem_1318.le
  have : t * s ^ 4 = (t * s) * s ^ 3 := by ring
  have h2 : t * s ^ 4 ≤ 1 / 100 := by
    rw [this]
    calc t * s * s ^ 3 ≤ (1 / 100) * 1 := mul_le_mul hts' h_le_hyp_13608 (by positivity) (by norm_num)
      _ = 1 / 100 := by ring
  nlinarith

theorem core_arithmetic_prop_of_zmod_lem_32 (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) {c' k : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, ConvexMeasureNs1910 sc.n (a α)) {MatrixLinearNs298 lo hi : ℝ} {N : ℕ} [NeZero N] {X : towerBound → ZMod N}
    {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (AlgebraicNumbers β)] {U : ∀ β, towerBound → ZMod (AlgebraicNumbers β)}
    (hT : 100 ≤ sc.T) (h_step_hyp_23530 : sc.T ^ (100 * c' + 10000) ≤ g.β)
    (h_eq_hyp_5424 : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ) (h_le_hyp_1876 : g.β ≤ MatrixLinearNs298) (h_le_hyp_2400 : MatrixLinearNs298 ≤ g.β * sc.T ^ 2)
    (h_le_hyp_12334 : hi ≤ g.β * sc.T ^ 2) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (h_le_hyp_1204 : (k : ℝ) ≤ sc.T ^ 61) (prop_fld_1940 : 3 ≤ k) {b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (h_step_hyp_54758 : b = MatrixLinearNs298.toNNReal • a) (hb : ∀ α, ConvexMeasureNs1910 sc.n (b α))
    (h_step_hyp_18756 : ∀ α m μ, (b α m μ : ℝ) ≤ g.β * sc.T ^ 2) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (prop_fld_2134 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ)) (h_le_hyp_8126 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T)
    (h_step_hyp_42820 : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_step_hyp_12858 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    {V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ} (h_le_hyp_10942 : V none = core_arithmetic_iff_lem_206 X) (hVU : ∀ β, V (some β) = core_arithmetic_iff_lem_206 (U β))
    (h_step_hyp_29060 : ∀ α, Loc (V α))
    (prop_fld_166 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ sc.n), CombinatoricsGraphNs150 (sc.τ / 4) E V)
    {cN : Fin k → ℤ} (h_inj_hyp_346 : Function.Injective cN) (h_finrank_le_hyp : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2)
    (D : ConvexMeasureNs2026.Data2 w.A.M k) {R₀ : ℕ} (h_step_hyp_13840 : R₀ = ⌈2 * MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4) (h_eq_hyp_986 : ∀ v, D.g v = convexMeasureDef_306 (cN v))
    (h_le_hyp_866 : ∀ v, D.R v = R₀) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ c')
    (val_fld_5684 : ∀ v, sc.ω.ConvexMeasureNs2124 (sc.T ^ 190)⁻¹ fun P => ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      CombinatoricsGraphNs150 (sc.τ / 4) E V → dist (w.A.primeDef_126 P (D.z v))
        (w.ideal_mem_of_mvpoly_poly_lem P sc.n b (zmodZmodDef_24 E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹)
    (u₁ : ℤ) (V₁ : towerBound → ℤ) (y : w.A.M.F) (hu₁ : Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T) (h_ne_hyp_132 : ∀ v, cN v ≠ u₁)
    (prop_fld_2334 : sc.ω.ConvexMeasureNs2124 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁))
    (hV₁ : Loc V₁) (h_step_hyp_46200 : card_abs_prod_le_lem (fun ω => V₁ ω ≠ core_arithmetic_iff_lem_206 X ω + u₁ * core_arithmetic_iff_lem_206 (U (.inr j)) ω) ≤ sc.τ / 4)
    (hy : w.ArtinGaloisNs2986 sc a (fun α => α.elim V₁ fun β => core_arithmetic_iff_lem_206 (U β)) y) :
    dist ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u₁ : ℚ), 1)).matrix_linear_eq_lem_3254) (MatrixLinearNs298.toNNReal • y) ≤
      3 * (g.β * (sc.T ^ 190)⁻¹ + MatrixLinearNs298 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_23530
  have h_le_hyp_13260 : 0 ≤ MatrixLinearNs298 := by linarith
  have h_step_hyp_1058 : (1 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith
  obtain ⟨hy0, hyA, h_step_hyp_10622⟩ := zmod_prop_lem_12 w sc hst hy h_le_hyp_13260
  have h_le_hyp_6862 : 0 < sc.ω.Λ := sc.ω.val_fld_550
  have hε0 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by positivity
  have prop_fld_734 : 0 ≤ (sc.T ^ 190)⁻¹ := by positivity
  have hG : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith
  have h_subset_hyp_140 : 0 ≤ MatrixLinearNs298 * sc.G := mul_nonneg h_le_hyp_13260 h_ne_zero_hyp_1506
  have hM : sc.T ≤ g.β * sc.T := by nlinarith
  have h_ne_zero_hyp_806 : 0 ≤ (g.β * sc.T) ^ c' := by positivity
  have h_le_hyp_8702 : 0 ≤ sc.τ := sc.core_arithmetic_lt_lem_244.le
  have h_le_hyp_9626 : sc.T ^ 187 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_eq_hyp_5424
    calc sc.T ^ 187 ≤ sc.T ^ (100 * c' + 10000) := pow_le_pow_right₀ val_fld_5822 (by omega)
      _ ≤ (g.β * sc.T) ^ (100 * c' + 10000) := pow_le_pow_left₀ (by linarith) hM _
  have hR₀ : (R₀ : ℝ) ≤ 7 * (g.β * sc.T) ^ 6 := by
    have hc : ((⌈2 * MatrixLinearNs298 * sc.T ^ 4⌉₊ : ℕ) : ℝ) < 2 * MatrixLinearNs298 * sc.T ^ 4 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have core_arithmetic_eq_lem_23628 : MatrixLinearNs298 * sc.T ^ 4 ≤ (g.β * sc.T) ^ 6 := by
      have h_le_hyp_15356 : g.β ≤ g.β ^ 6 := le_self_pow₀ h_le_hyp_2972 (by norm_num)
      calc MatrixLinearNs298 * sc.T ^ 4 ≤ (g.β * sc.T ^ 2) * sc.T ^ 4 := mul_le_mul_of_nonneg_right h_le_hyp_2400 (by positivity)
        _ = g.β * sc.T ^ 6 := by ring
        _ ≤ g.β ^ 6 * sc.T ^ 6 := mul_le_mul_of_nonneg_right h_le_hyp_15356 (by positivity)
        _ = (g.β * sc.T) ^ 6 := by ring
    have h1 : (1 : ℝ) ≤ (g.β * sc.T) ^ 6 := one_le_pow₀ (by linarith)
    rw [h_step_hyp_13840]
    push_cast
    linarith
  have h_step_hyp_9042 : (((k : ℝ) + 2) * ((MatrixLinearNs298 * sc.G + R₀ + (g.β * sc.T) ^ c') + (MatrixLinearNs298 * sc.G + (g.β * sc.T) ^ c') +
      sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ := by
    refine core_arithmetic_le_lem_1254 (t := sc.T) (M := g.β * sc.T) (m := 50 * c' + 5000) hT hG sc.polynomial_rings_lt_lem_40 sc.tot_deg_le_lem_36 hM h_le_hyp_13260
      ?_ (Nat.cast_nonneg _) ?_ (Nat.cast_nonneg _) hR₀ (by omega) sc.prop_fld_1558 ?_
    · calc MatrixLinearNs298 ≤ g.β * sc.T ^ 2 := h_le_hyp_2400
        _ ≤ g.β ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by norm_num)) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    · exact h_le_hyp_1204.trans (pow_le_pow_left₀ (by linarith) hM _)
    · rw [show 2 * (50 * c' + 5000) = 100 * c' + 10000 by ring]
      exact h_eq_hyp_5424
  have h_diff_on_diff_hyp_40 : (fun α => Option.elim α V₁ fun β => V (some β)) = fun α => α.elim V₁ fun β => core_arithmetic_iff_lem_206 (U β) := by
    funext α
    cases α with
    | none => rfl
    | some β => exact hVU β
  have hx : sc.ω.ConvexMeasureNs2124 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      CombinatoricsGraphNs150 sc.τ E' (fun α => Option.elim α V₁ fun β => V (some β)) →
        dist (w.A.primeDef_126 P (MatrixLinearNs298.toNNReal • y)) (w.ideal_mem_of_mvpoly_poly_lem P sc.n b E') ≤ MatrixLinearNs298 * sc.e := by
    rw [h_diff_on_diff_hyp_40, h_step_hyp_54758]
    exact h_step_hyp_10622
  have h_step_hyp_33392 : card_abs_prod_le_lem (fun ω => V₁ ω ≠ V none ω + u₁ * V (some (.inr j)) ω) ≤ sc.τ / 4 := by
    rw [h_le_hyp_10942, hVU]
    exact h_step_hyp_46200
  have val_fld_6406 : (1 : ℝ) ≤ sc.T ^ 2 := le_trans val_fld_5822 h_step_hyp_26376
  have h_step_hyp_10716 : 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ ≤
      (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := le_add_of_nonneg_left prop_fld_734
  have h_le_hyp_90 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right hε0
  have h_supp_mem_hyp_58 : ∀ v, (D.R v : ℝ) ≤ MatrixLinearNs298 * sc.G + R₀ + (g.β * sc.T) ^ c' := fun v => by
    rw [h_le_hyp_866 v]; linarith only [h_subset_hyp_140, h_ne_zero_hyp_806]
  have h_step_hyp_43102 : ∀ v, w.d.D (D.z v) ≤ MatrixLinearNs298 * sc.G + (g.β * sc.T) ^ c' := fun v => by
    linarith only [hD v, h_subset_hyp_140]
  have hτ' : 2 * (sc.τ / 4) + sc.τ / 4 ≤ sc.τ := by linarith only [h_le_hyp_8702]
  have h_le_hyp_10768 : 0 ≤ sc.τ / 4 := by linarith only [h_le_hyp_8702]
  have h_step_hyp_11562 : MatrixLinearNs298 * sc.G ≤ MatrixLinearNs298 * sc.G + R₀ + (g.β * sc.T) ^ c' := by
    have : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
    linarith only [h_ne_zero_hyp_806, this]
  have hAB : MatrixLinearNs298 * sc.G ≤ MatrixLinearNs298 * sc.G + (g.β * sc.T) ^ c' := le_add_of_nonneg_right h_ne_zero_hyp_806
  have h_step_hyp_39316 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ g.β * sc.T ^ 2 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ :=
    fun m μ hd => ⟨((h_step_hyp_12858 m μ hd).1.2).trans h_le_hyp_12334, (h_step_hyp_12858 m μ hd).2⟩
  have hn2 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T ^ 2 := fun P hP => (h_le_hyp_8126 P hP).trans h_step_hyp_26376
  have h_eq_hyp_7228 := ConvexMeasureNs10.ConvexMeasureNs2124.mono _ prop_fld_2334 h_step_hyp_10716 fun P _ hP => hP
  have h_step_hyp_11432 := fun v => ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (val_fld_5684 v) h_le_hyp_90 fun P _ hP => hP
  have h_mem_hyp_748 := CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hyA h_step_hyp_11562 hAB le_rfl
  have h_step_hyp_34028 := core_arithmetic_le_lem_1350 hT (Nat.cast_nonneg _) h_le_hyp_1204 h_le_hyp_9626
  have h_eq_hyp_2368 := core_arithmetic_le_lem_4956 hT (Nat.cast_nonneg _) hcard h_le_hyp_8702 sc.prop_fld_2020 sc.polynomial_rings_lt_lem_40 sc.tot_deg_le_lem_36
  exact matrix_linear_prop_of_log_card_lem_10 w val_fld_6406 hn2 j (hcard.trans h_step_hyp_26376) b hb h_step_hyp_1058 h_step_hyp_18756 hsupp prop_fld_2134 h_step_hyp_42820 prop_fld_1940 h_step_hyp_39316 V h_step_hyp_29060 prop_fld_166 cN h_inj_hyp_346
    u₁ h_ne_hyp_132 h_finrank_le_hyp (hu₁.trans h_step_hyp_26376) h_eq_hyp_7228 D h_eq_hyp_986 h_supp_mem_hyp_58 hfin h_step_hyp_43102 h_step_hyp_11432 hV₁ h_step_hyp_33392 hτ' hy0 h_mem_hyp_748 hx h_step_hyp_34028 h_le_hyp_10768 h_eq_hyp_2368 h_step_hyp_9042

theorem core_arithmetic_le_lem_5766 {T β MatrixLinearNs298 e hi : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β)
    (h_le_hyp_13260 : 0 ≤ MatrixLinearNs298) (h_le_hyp_2400 : MatrixLinearNs298 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ k) :
    0 ≤ β * T ^ 2 ∧ 0 ≤ MatrixLinearNs298 * e ∧ MatrixLinearNs298 * e ≤ β / T ^ 10 ∧ 0 ≤ β * (T ^ 190)⁻¹ ∧ β * (T ^ 190)⁻¹ ≤ β / T ^ 10 ∧
      ((⌈2 * MatrixLinearNs298 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 ∧ 2 * hi / k ≤ β / T ^ 2 ∧ 1 ≤ β / T ^ 10 ∧
      T ^ 200 ≤ β := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_le_hyp_5018 : T ^ 200 ≤ β := le_trans (pow_le_pow_right₀ val_fld_5822 hc) hβ
  have h1 : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have h_step_hyp_14216 : T ^ 12 ≤ T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  refine ⟨by positivity, mul_nonneg h_le_hyp_13260 he0.le, ?_, by positivity, ?_, ?_, ?_, ?_, h_le_hyp_5018⟩
  · calc MatrixLinearNs298 * e ≤ (β * T ^ 2) * (T ^ 12)⁻¹ :=
          mul_le_mul h_le_hyp_2400 (he.trans (inv_anti₀ (by positivity) h_step_hyp_14216)) he0.le (by positivity)
      _ = β / T ^ 10 := by field_simp
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))) h_ne_zero_hyp_1696.le
  · have hc1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * MatrixLinearNs298 * T ^ 4)
    have h4 : MatrixLinearNs298 * T ^ 4 ≤ β * T ^ 6 := by
      calc MatrixLinearNs298 * T ^ 4 ≤ β * T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right h_le_hyp_2400 (by positivity)
        _ = β * T ^ 6 := by ring
    have core_arithmetic_eq_lem_23628 : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ val_fld_5822 (by norm_num))
    have h5 : 5 ≤ β * T ^ 6 := by nlinarith
    push_cast
    linarith
  · have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    rw [div_le_div_iff₀ core_arithmetic_exists_lem_758 (by positivity)]
    have h_le_hyp_344 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by norm_num))
    have h_le_hyp_4054 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have val_fld_1524 : 0 ≤ T ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_344 (mul_nonneg h_ne_zero_hyp_1696.le val_fld_1524), mul_le_mul_of_nonneg_left hk h_ne_zero_hyp_1696.le]
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) hβ

end CoreArithmeticNs3166
end AnalyticZeroFree
