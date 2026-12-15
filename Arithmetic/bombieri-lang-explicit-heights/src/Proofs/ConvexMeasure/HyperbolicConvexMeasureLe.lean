import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs2238FinrankIntegralLe
import Proofs.ConvexMeasure.ConvexMeasureNs1784NormLt104
import Proofs.ConvexMeasure.ConvexMeasureNs1334ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs658Cont34
import Proofs.ConvexMeasure.ConvexMeasureNs1922ConvexMeasureEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic

open Arithmetic2.Hyperbolic.ConvexMeasureNs2238 Arithmetic2.Hyperbolic.ConvexMeasureNs1784 Arithmetic2.Hyperbolic.ConvexMeasureNs1334 Arithmetic2.Hyperbolic.ConvexMeasureNs658 Arithmetic2.Hyperbolic.ConvexMeasureNs1922


private theorem convex_measure_le_of_tendsto_lem_2 {u : ℕ → ℝ} {L c : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (h : ∃ᶠ k in atTop, u k ≤ c) : L ≤ c := by
  by_contra hc
  replace hc := not_le.1 hc
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := (h.and_eventually (hu.eventually (lt_mem_nhds hc))).exists
  linarith

private theorem convex_measure_eq_lem_6632 {n : ℕ} {f g : Space2 n → ℝ} {z : Space2 n} (h : f =ᶠ[𝓝 z] g) :
    sumDef_464 f z = sumDef_464 g z := by
  unfold sumDef_464 derivDef_60
  rw [h.fderiv.fderiv_eq]

private theorem convex_measure_le_lem_914 {a c : ENNReal} (h : a ≤ c) (d : ENNReal) : d * a ≤ d * c := by
  gcongr

private theorem core_arithmetic_prop_lem_600 {n : ℕ} {f : Space2 n → ℝ} {x : Space2 n} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ 2 f x :=
  h.of_le (by norm_num)

private theorem convex_measure_le_lem_1310 {n : ℕ} {f : Space2 n → ℝ} {x : Space2 n} (h : ∀ v, 0 ≤ derivDef_60 f x v) :
    0 ≤ sumDef_464 f x :=
  Finset.sum_nonneg fun _ _ => h _

private theorem convex_measure_mem_lem_184 {n : ℕ} {x y : Space2 n} {a c : ℝ} (h : dist x y < a) (hac : a ≤ c) :
    x ∈ ball y c := lt_of_lt_of_le h hac

theorem convex_measure_eq_lem_1042 : ArtinGaloisNs1178 := by
  intro hL hG hS n y₀ r b w ρ hr hw hb hρ
  obtain ⟨hconv, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := (hS n).2 (ball y₀ r) w ρ isOpen_ball hw hρ
  obtain ⟨C₂, h_step_hyp_18978, hC₂⟩ :=
    abs_integral_ne_lem y₀ (r₁ := 4 * r / 5) (r₂ := 9 * r / 10) (by positivity) (by linarith)
  obtain ⟨C₃, h_lt_hyp_1176⟩ := integral_le_lem_38 hL hG hρ
  obtain ⟨C₄, h_step_hyp_14872, h_le_hyp_8496⟩ := integral_ne_lem hρ
  have hcb : ∀ (x : Space2 n) (c t : ℝ), dist x y₀ < c → c + t ≤ r → closedBall x t ⊆ ball y₀ r := by
    intro x c t hx hct z hz
    rw [mem_ball]
    rw [mem_closedBall] at hz
    linarith [dist_triangle z x y₀]
  set K : ENNReal := ENNReal.ofReal (3 ^ (2 * n)) * (ENNReal.ofReal b * C₂) with hK
  have h_ne_hyp_184 : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_step_hyp_18978)
  set B : Set (Space2 n) := ball y₀ (r / 2) with hB
  have h_lt_hyp_1470 : 0 < volume B := isOpen_ball.measure_pos _ (nonempty_ball.2 (by positivity))
  have h_ne_hyp_104 : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have h_lt_hyp_2186 : 0 < (volume B).toReal := ENNReal.toReal_pos h_lt_hyp_1470.ne' h_ne_hyp_104
  set Λ : ℝ := (K.toReal + 1) / (volume B).toReal with hΛ
  have h_lt_hyp_2188 : 0 < Λ := by positivity
  have h_lt_hyp_1876 : K < ENNReal.ofReal Λ * volume B := by
    have h1 : ENNReal.ofReal Λ * volume B = ENNReal.ofReal (K.toReal + 1) := by
      rw [← ENNReal.ofReal_toReal h_ne_hyp_104, ← ENNReal.ofReal_mul h_lt_hyp_2188.le, hΛ, div_mul_cancel₀ _ h_lt_hyp_2186.ne']
    rw [h1]
    calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal h_ne_hyp_184).symm
      _ < ENNReal.ofReal (K.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  set Λ₂ : ℝ := (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ).toReal with h_step_hyp_48482
  have h_step_hyp_24512 : C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top h_step_hyp_14872 ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  set Λ' : ℝ := max (C₃ * Λ) Λ₂ with h_eq_hyp_8132
  set ε : ℕ → ℝ := fun k => r / (200 * ((k : ℝ) + 1)) with hε
  have h_lt_hyp_2054 : ∀ k, 0 < ε k := fun k => by positivity
  have h_le_hyp_10118 : ∀ k, ε k ≤ r / 200 := fun k => by
    simp only [hε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h_tendsto_hyp_2 : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => h_lt_hyp_2054 k⟩
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  set v : ℕ → Space2 n → ℝ := fun k => integralDef_14 ρ (ε k) w with core_arithmetic_eq_lem_15176
  have h_step_hyp_11634 : ∀ k, ∀ x : Space2 n, dist x y₀ < 9 * r / 10 →
      ContDiffAt ℝ ∞ (v k) x ∧ w x ≤ v k x ∧ ∀ u, 0 ≤ derivDef_60 (v k) x u := fun k x hx =>
    polynomial_rings_eq_of_mvpoly_poly_lem_560 (ε k) (h_lt_hyp_2054 k) x (hcb x _ _ hx (by linarith [h_le_hyp_10118 k]))
  set f : ℕ → Space2 n → ENNReal :=
    fun k => (ball y₀ (4 * r / 5)).indicator fun z => ENNReal.ofReal (sumDef_464 (v k) z) with hf
  set schemes_curves_prop_lem_1272 : ℕ → Set (Space2 n) := fun k => {y | y ∈ B ∧ ∃ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
    ENNReal.ofReal Λ * volume (ball y τ) < ∫⁻ z in ball y τ, f k z} with h_step_hyp_38282
  have h_step_hyp_23802 : ∀ k, ENNReal.ofReal Λ * volume (schemes_curves_prop_lem_1272 k) ≤ K := by
    intro k
    refine (integral_le_lem_100 (f k) (schemes_curves_prop_lem_1272 k) _ _ fun y hy => hy.2).trans
      (convex_measure_le_lem_914 ?_ _)
    rw [lintegral_indicator measurableSet_ball]
    refine hC₂ b (v k) (fun x hx => core_arithmetic_prop_lem_600 (h_step_hyp_11634 k x hx).1) (fun x hx => ?_)
      (fun x hx => convex_measure_le_lem_1310 (h_step_hyp_11634 k x hx).2.2)
    refine abs_le_lem_1292 hρ (h_lt_hyp_2054 k) fun z hz => hb z ?_
    exact ball_subset_closedBall.trans (hcb x _ _ (mem_ball.1 hx) (by linarith [h_le_hyp_10118 k])) hz
  refine ⟨Λ', ?_⟩
  set G : Set (Space2 n) := {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    integralDef_14 ρ s w y ≤ w y + Λ' * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), sumDef_464 (integralDef_14 ρ s w) z ≤ Λ'}
    with h_step_hyp_17858
  have key : ∀ y ∈ B, y ∉ G → ∀ᶠ k in atTop, y ∈ schemes_curves_prop_lem_1272 k := by
    intro y hy h_mem_hyp_4320
    have hyr : dist y y₀ < r / 2 := hy
    by_contra matrix_linear_eq_of_mvpoly_poly_lem_12
    rw [Filter.not_eventually] at matrix_linear_eq_of_mvpoly_poly_lem_12
    apply h_mem_hyp_4320
    refine ⟨hy, fun s hs => ?_⟩
    obtain ⟨hs0, hs1⟩ := hs
    have h_frequently_hyp : ∃ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
        ∫⁻ z in ball y τ, ENNReal.ofReal (sumDef_464 (v k) z) ≤ ENNReal.ofReal Λ * volume (ball y τ) := by
      refine matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun k hk τ hτ => ?_
      have hsub : ball y τ ⊆ ball y₀ (4 * r / 5) :=
        ball_subset_ball' (by linarith [hτ.2, hyr.le])
      rw [← setLIntegral_congr_fun measurableSet_ball
        (fun z hz => indicator_of_mem (hsub hz) (fun z => ENNReal.ofReal (sumDef_464 (v k) z)))]
      by_contra hlt
      replace hlt := not_le.1 hlt
      exact hk ⟨hy, τ, hτ, hlt⟩
    constructor
    · have hlim : Tendsto (fun k => integralDef_14 ρ s (v k) y - v k y) atTop
          (𝓝 (integralDef_14 ρ s w y - w y)) := by
        have h1 : (fun k => integralDef_14 ρ s (v k) y) = fun k => integralDef_14 ρ (ε k) (integralDef_14 ρ s w) y :=
          funext fun k => convex_measure_eq_of_abs_lem_22 hρ isOpen_ball hw.1.1 hb hs0 (h_lt_hyp_2054 k)
            (hcb y _ _ hyr (by linarith [h_le_hyp_10118 k]))
        have h2 : Tendsto (fun k => integralDef_14 ρ s (v k) y) atTop (𝓝 (integralDef_14 ρ s w y)) := by
          rw [h1]
          refine (tendsto_eq_of_cont_lem_4 hρ (δ := r / 10) (by positivity) ?_).comp h_tendsto_hyp_2
          intro x hx
          have hx' : dist x y₀ < 6 * r / 10 := by linarith [dist_triangle x y y₀, mem_ball.1 hx]
          exact (polynomial_rings_eq_of_mvpoly_poly_lem_560 s hs0 x (hcb x _ _ hx' (by linarith))).1.continuousAt.continuousWithinAt
        exact h2.sub ((hconv y (ball_subset_ball (by linarith) hy)).comp h_tendsto_hyp_2)
      have hle := convex_measure_le_of_tendsto_lem_2 hlim (h_frequently_hyp.mono fun k hk => h_lt_hyp_1176 (v k) y s Λ hs0 h_lt_hyp_2188.le
        (fun z hz => core_arithmetic_prop_lem_600 (h_step_hyp_11634 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).1)
        (fun z hz => (h_step_hyp_11634 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).2.2)
        (fun τ hτ => hk τ ⟨hτ.1, by linarith [hτ.2]⟩))
      have h2 : C₃ * s ^ 2 * Λ ≤ Λ' * s ^ 2 := by
        have := le_max_left (C₃ * Λ) Λ₂
        nlinarith [sq_nonneg s]
      linarith
    · intro z hz
      have hzy : dist z y < 10 * s := hz
      have h_frequently_hyp_4 : ∃ᶠ k in atTop, sumDef_464 (integralDef_14 ρ s (v k)) z ≤ Λ₂ := by
        refine h_frequently_hyp.mono fun k hk => ?_
        have hV0 : volume (ball z s) ≠ 0 := (isOpen_ball.measure_pos _ (nonempty_ball.2 hs0)).ne'
        have h_step_hyp_13262 : volume (ball z s) ≠ ⊤ := measure_ball_lt_top.ne
        have h1 := h_le_hyp_8496 (v k) z s hs0
          (fun x hx => core_arithmetic_prop_lem_600 (h_step_hyp_11634 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).1)
          (fun x hx => convex_measure_le_lem_1310 (h_step_hyp_11634 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).2.2)
        have h2 : ∫⁻ x in ball z s, ENNReal.ofReal (sumDef_464 (v k) x) ≤
            ENNReal.ofReal Λ * volume (ball y (11 * s)) :=
          (lintegral_mono_set (ball_subset_ball' (by linarith))).trans
            (hk (11 * s) ⟨by positivity, by linarith⟩)
        have h3 : volume (ball y (11 * s)) = ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s) := by
          rw [convex_measure_eq_lem_4828 y (by norm_num) hs0, Measure.addHaar_ball_center volume y,
            Measure.addHaar_ball_center volume z]
        rw [h3] at h2
        have h4 : ENNReal.ofReal (sumDef_464 (integralDef_14 ρ s (v k)) z) * volume (ball z s) ≤
            (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ) * volume (ball z s) := by
          calc _ ≤ _ := h1
            _ ≤ C₄ * (ENNReal.ofReal Λ * (ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s))) :=
              convex_measure_le_lem_914 h2 _
            _ = _ := by ring
        exact (ENNReal.ofReal_le_iff_le_toReal h_step_hyp_24512).1 ((ENNReal.mul_le_mul_iff_left hV0 h_step_hyp_13262).1 h4)
      have hlim : Tendsto (fun k => sumDef_464 (integralDef_14 ρ s (v k)) z) atTop
          (𝓝 (sumDef_464 (integralDef_14 ρ s w) z)) := by
        have heq : ∀ k, sumDef_464 (integralDef_14 ρ s (v k)) z =
            integralDef_14 ρ (ε k) (sumDef_464 (integralDef_14 ρ s w)) z := by
          intro k
          rw [convex_measure_eq_lem_6632 (g := integralDef_14 ρ (ε k) (integralDef_14 ρ s w)) ?_,
            convex_measure_eq_lem_3844 hρ (h_lt_hyp_2054 k) (fun x hx => core_arithmetic_prop_lem_600 (polynomial_rings_eq_of_mvpoly_poly_lem_560 s hs0 x
              (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx, h_le_hyp_10118 k])
                (by linarith))).1)]
          filter_upwards [ball_mem_nhds z (show 0 < r / 100 by positivity)] with x hx
          exact convex_measure_eq_of_abs_lem_22 hρ isOpen_ball hw.1.1 hb hs0 (h_lt_hyp_2054 k)
            (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])
              (by linarith [h_le_hyp_10118 k]))
        simp_rw [heq]
        refine (tendsto_eq_of_cont_lem_4 hρ (δ := r / 100) (by positivity)
          (cont_prop_lem_62 isOpen_ball fun x hx => core_arithmetic_prop_lem_600 (polynomial_rings_eq_of_mvpoly_poly_lem_560 s hs0 x ?_).1)).comp h_tendsto_hyp_2
        exact hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx]) (by linarith)
      exact (convex_measure_le_of_tendsto_lem_2 hlim h_frequently_hyp_4).trans (le_max_right _ _)
  set A : ℕ → Set (Space2 n) := fun N => ⋂ k, ⋂ (_ : N ≤ k), schemes_curves_prop_lem_1272 k with hA
  have h_mono_hyp_2 : Monotone A := by
    intro N M hNM y hy
    simp only [hA, mem_iInter] at hy ⊢
    exact fun k hk => hy k (hNM.trans hk)
  have hcover : B ⊆ G ∪ ⋃ N, A N := by
    intro y hy
    by_cases h_mem_hyp_4320 : y ∈ G
    · exact Or.inl h_mem_hyp_4320
    right
    obtain ⟨N, hN⟩ := eventually_atTop.1 (key y hy h_mem_hyp_4320)
    exact mem_iUnion.2 ⟨N, by simp only [hA, mem_iInter]; exact fun k hk => hN k hk⟩
  have hUnion : ENNReal.ofReal Λ * volume (⋃ N, A N) ≤ K := by
    rw [h_mono_hyp_2.measure_iUnion, ENNReal.mul_iSup]
    refine iSup_le fun N => (convex_measure_le_lem_914 (measure_mono fun y hy => ?_) _).trans (h_step_hyp_23802 N)
    simp only [hA, mem_iInter] at hy
    exact hy N le_rfl
  intro h_ne_zero_hyp_1506
  have h_eq_hyp_8844 : volume B ≤ volume (⋃ N, A N) :=
    calc volume B ≤ volume (G ∪ ⋃ N, A N) := measure_mono hcover
      _ ≤ volume G + volume (⋃ N, A N) := measure_union_le _ _
      _ = volume (⋃ N, A N) := by rw [h_ne_zero_hyp_1506, zero_add]
  exact lt_irrefl _ (h_lt_hyp_1876.trans_le ((convex_measure_le_lem_914 h_eq_hyp_8844 _).trans hUnion))


end Arithmetic2.Hyperbolic
