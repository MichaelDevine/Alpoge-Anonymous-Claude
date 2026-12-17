import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegralFinrankEq2
import Proofs.Measure.MeasurableMeasureIntegrableLt
import Proofs.Measure.MeasureIntegrableIntegralEqZero3
import Proofs.Measure.MeasureIntegrableIntegral42
import Proofs.Measure.MeasurableMeasureIntegrable27

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459

open aux_sym_5167.AuxNs5459.MeasureIntegralNs44 aux_sym_5167.AuxNs5459.MeasurableMeasureNs105 aux_sym_5167.AuxNs5459.MeasureIntegrableNs28 aux_sym_5167.AuxNs5459.MeasureIntegrableNs12 aux_sym_5167.AuxNs5459.MeasurableMeasureNs112


private theorem le_of_tendsto_frequently_lem {u : ℕ → ℝ} {L c : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (h : ∃ᶠ k in atTop, u k ≤ c) : L ≤ c := by
  by_contra hc
  replace hc := not_le.1 hc
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := (h.and_eventually (hu.eventually (lt_mem_nhds hc))).exists
  linarith

private theorem eq_of_nhds_lem_10 {n : ℕ} {f g : AuxStruct22 n → ℝ} {z : AuxStruct22 n} (h : f =ᶠ[𝓝 z] g) :
    sumDef_164 f z = sumDef_164 g z := by
  unfold sumDef_164 aux_sym_3547
  rw [h.fderiv.fderiv_eq]

private theorem le_of_ennreal_lem_2 {a c : ENNReal} (h : a ≤ c) (d : ENNReal) : d * a ≤ d * c := by
  gcongr

private theorem aux_lem_4991 {n : ℕ} {f : AuxStruct22 n → ℝ} {x : AuxStruct22 n} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ 2 f x :=
  h.of_le (by norm_num)

private theorem aux_le_lem_3257 {n : ℕ} {f : AuxStruct22 n → ℝ} {x : AuxStruct22 n} (h : ∀ v, 0 ≤ aux_sym_3547 f x v) :
    0 ≤ sumDef_164 f x :=
  Finset.sum_nonneg fun _ _ => h _

private theorem dist_mem_lem {n : ℕ} {x y : AuxStruct22 n} {a c : ℝ} (h : dist x y < a) (hac : a ≤ c) :
    x ∈ ball y c := lt_of_lt_of_le h hac

theorem aux_lem_4330 : AuxNs2675 := by
  intro hL hG hS n y₀ r b w ρ hr hw hb hρ
  obtain ⟨hconv, aux_sym_4595⟩ := (hS n).2 (ball y₀ r) w ρ isOpen_ball hw hρ
  obtain ⟨C₂, h_step_16780, hC₂⟩ :=
    integral_dist_le_lem_2 y₀ (r₁ := 4 * r / 5) (r₂ := 9 * r / 10) (by positivity) (by linarith)
  obtain ⟨C₃, h_step_28926⟩ := measure_integral_le_lem_3 hL hG hρ
  obtain ⟨C₄, h_step_13115, h_step_30400⟩ := measure_integral_le_lem_2 hρ
  have hcb : ∀ (x : AuxStruct22 n) (c t : ℝ), dist x y₀ < c → c + t ≤ r → closedBall x t ⊆ ball y₀ r := by
    intro x c t hx hct z hz
    rw [mem_ball]
    rw [mem_closedBall] at hz
    linarith [dist_triangle z x y₀]
  set K : ENNReal := ENNReal.ofReal (3 ^ (2 * n)) * (ENNReal.ofReal b * C₂) with hK
  have h_step_21838 : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_step_16780)
  set B : Set (AuxStruct22 n) := ball y₀ (r / 2) with hB
  have h_step_35682 : 0 < volume B := isOpen_ball.measure_pos _ (nonempty_ball.2 (by positivity))
  have h_step_12852 : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have h_step_53562 : 0 < (volume B).toReal := ENNReal.toReal_pos h_step_35682.ne' h_step_12852
  set Λ : ℝ := (K.toReal + 1) / (volume B).toReal with hΛ
  have h_step_53572 : 0 < Λ := by positivity
  have h_step_45279 : K < ENNReal.ofReal Λ * volume B := by
    have h1 : ENNReal.ofReal Λ * volume B = ENNReal.ofReal (K.toReal + 1) := by
      rw [← ENNReal.ofReal_toReal h_step_12852, ← ENNReal.ofReal_mul h_step_53572.le, hΛ, div_mul_cancel₀ _ h_step_53562.ne']
    rw [h1]
    calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal h_step_21838).symm
      _ < ENNReal.ofReal (K.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  set Λ₂ : ℝ := (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ).toReal with h_step_42910
  have h_step_21703 : C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top h_step_13115 ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  set Λ' : ℝ := max (C₃ * Λ) Λ₂ with h_step_46660
  set ε : ℕ → ℝ := fun k => r / (200 * ((k : ℝ) + 1)) with hε
  have h_step_49640 : ∀ k, 0 < ε k := fun k => by positivity
  have h_step_35997 : ∀ k, ε k ≤ r / 200 := fun k => by
    simp only [hε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h_step_215 : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => h_step_49640 k⟩
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  set v : ℕ → AuxStruct22 n → ℝ := fun k => aux_sym_3757 ρ (ε k) w with aux_sym_6589
  have h_step_10227 : ∀ k, ∀ x : AuxStruct22 n, dist x y₀ < 9 * r / 10 →
      ContDiffAt ℝ ∞ (v k) x ∧ w x ≤ v k x ∧ ∀ u, 0 ≤ aux_sym_3547 (v k) x u := fun k x hx =>
    aux_sym_4595 (ε k) (h_step_49640 k) x (hcb x _ _ hx (by linarith [h_step_35997 k]))
  set f : ℕ → AuxStruct22 n → ENNReal :=
    fun k => (ball y₀ (4 * r / 5)).indicator fun z => ENNReal.ofReal (sumDef_164 (v k) z) with hf
  set aux_sym_8494 : ℕ → Set (AuxStruct22 n) := fun k => {y | y ∈ B ∧ ∃ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
    ENNReal.ofReal Λ * volume (ball y τ) < ∫⁻ z in ball y τ, f k z} with h_step_33807
  have h_step_21078 : ∀ k, ENNReal.ofReal Λ * volume (aux_sym_8494 k) ≤ K := by
    intro k
    refine (measure_integral_le_of_dist_lem (f k) (aux_sym_8494 k) _ _ fun y hy => hy.2).trans
      (le_of_ennreal_lem_2 ?_ _)
    rw [lintegral_indicator measurableSet_ball]
    refine hC₂ b (v k) (fun x hx => aux_lem_4991 (h_step_10227 k x hx).1) (fun x hx => ?_)
      (fun x hx => aux_le_lem_3257 (h_step_10227 k x hx).2.2)
    refine le_of_dist_lem_22 hρ (h_step_49640 k) fun z hz => hb z ?_
    exact ball_subset_closedBall.trans (hcb x _ _ (mem_ball.1 hx) (by linarith [h_step_35997 k])) hz
  refine ⟨Λ', ?_⟩
  set G : Set (AuxStruct22 n) := {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    aux_sym_3757 ρ s w y ≤ w y + Λ' * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), sumDef_164 (aux_sym_3757 ρ s w) z ≤ Λ'}
    with h_step_15761
  have key : ∀ y ∈ B, y ∉ G → ∀ᶠ k in atTop, y ∈ aux_sym_8494 k := by
    intro y hy h_step_55440
    have hyr : dist y y₀ < r / 2 := hy
    by_contra aux_sym_398
    rw [Filter.not_eventually] at aux_sym_398
    apply h_step_55440
    refine ⟨hy, fun s hs => ?_⟩
    obtain ⟨hs0, hs1⟩ := hs
    have h_step_25427 : ∃ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
        ∫⁻ z in ball y τ, ENNReal.ofReal (sumDef_164 (v k) z) ≤ ENNReal.ofReal Λ * volume (ball y τ) := by
      refine aux_sym_398.mono fun k hk τ hτ => ?_
      have hsub : ball y τ ⊆ ball y₀ (4 * r / 5) :=
        ball_subset_ball' (by linarith [hτ.2, hyr.le])
      rw [← setLIntegral_congr_fun measurableSet_ball
        (fun z hz => indicator_of_mem (hsub hz) (fun z => ENNReal.ofReal (sumDef_164 (v k) z)))]
      by_contra hlt
      replace hlt := not_le.1 hlt
      exact hk ⟨hy, τ, hτ, hlt⟩
    constructor
    · have hlim : Tendsto (fun k => aux_sym_3757 ρ s (v k) y - v k y) atTop
          (𝓝 (aux_sym_3757 ρ s w y - w y)) := by
        have h1 : (fun k => aux_sym_3757 ρ s (v k) y) = fun k => aux_sym_3757 ρ (ε k) (aux_sym_3757 ρ s w) y :=
          funext fun k => eq_of_dist_lem_16 hρ isOpen_ball hw.1.1 hb hs0 (h_step_49640 k)
            (hcb y _ _ hyr (by linarith [h_step_35997 k]))
        have h2 : Tendsto (fun k => aux_sym_3757 ρ s (v k) y) atTop (𝓝 (aux_sym_3757 ρ s w y)) := by
          rw [h1]
          refine (tendsto_nhds_of_continuous_lem hρ (δ := r / 10) (by positivity) ?_).comp h_step_215
          intro x hx
          have hx' : dist x y₀ < 6 * r / 10 := by linarith [dist_triangle x y y₀, mem_ball.1 hx]
          exact (aux_sym_4595 s hs0 x (hcb x _ _ hx' (by linarith))).1.continuousAt.continuousWithinAt
        exact h2.sub ((hconv y (ball_subset_ball (by linarith) hy)).comp h_step_215)
      have hle := le_of_tendsto_frequently_lem hlim (h_step_25427.mono fun k hk => h_step_28926 (v k) y s Λ hs0 h_step_53572.le
        (fun z hz => aux_lem_4991 (h_step_10227 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).1)
        (fun z hz => (h_step_10227 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).2.2)
        (fun τ hτ => hk τ ⟨hτ.1, by linarith [hτ.2]⟩))
      have h2 : C₃ * s ^ 2 * Λ ≤ Λ' * s ^ 2 := by
        have := le_max_left (C₃ * Λ) Λ₂
        nlinarith [sq_nonneg s]
      linarith
    · intro z hz
      have hzy : dist z y < 10 * s := hz
      have h_step_48441 : ∃ᶠ k in atTop, sumDef_164 (aux_sym_3757 ρ s (v k)) z ≤ Λ₂ := by
        refine h_step_25427.mono fun k hk => ?_
        have hV0 : volume (ball z s) ≠ 0 := (isOpen_ball.measure_pos _ (nonempty_ball.2 hs0)).ne'
        have h_step_11698 : volume (ball z s) ≠ ⊤ := measure_ball_lt_top.ne
        have h1 := h_step_30400 (v k) z s hs0
          (fun x hx => aux_lem_4991 (h_step_10227 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).1)
          (fun x hx => aux_le_lem_3257 (h_step_10227 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).2.2)
        have h2 : ∫⁻ x in ball z s, ENNReal.ofReal (sumDef_164 (v k) x) ≤
            ENNReal.ofReal Λ * volume (ball y (11 * s)) :=
          (lintegral_mono_set (ball_subset_ball' (by linarith))).trans
            (hk (11 * s) ⟨by positivity, by linarith⟩)
        have h3 : volume (ball y (11 * s)) = ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s) := by
          rw [measure_dist_eq_lem_3 y (by norm_num) hs0, Measure.addHaar_ball_center volume y,
            Measure.addHaar_ball_center volume z]
        rw [h3] at h2
        have h4 : ENNReal.ofReal (sumDef_164 (aux_sym_3757 ρ s (v k)) z) * volume (ball z s) ≤
            (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ) * volume (ball z s) := by
          calc _ ≤ _ := h1
            _ ≤ C₄ * (ENNReal.ofReal Λ * (ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s))) :=
              le_of_ennreal_lem_2 h2 _
            _ = _ := by ring
        exact (ENNReal.ofReal_le_iff_le_toReal h_step_21703).1 ((ENNReal.mul_le_mul_iff_left hV0 h_step_11698).1 h4)
      have hlim : Tendsto (fun k => sumDef_164 (aux_sym_3757 ρ s (v k)) z) atTop
          (𝓝 (sumDef_164 (aux_sym_3757 ρ s w) z)) := by
        have heq : ∀ k, sumDef_164 (aux_sym_3757 ρ s (v k)) z =
            aux_sym_3757 ρ (ε k) (sumDef_164 (aux_sym_3757 ρ s w)) z := by
          intro k
          rw [eq_of_nhds_lem_10 (g := aux_sym_3757 ρ (ε k) (aux_sym_3757 ρ s w)) ?_,
            eq_of_dist_lem_8 hρ (h_step_49640 k) (fun x hx => aux_lem_4991 (aux_sym_4595 s hs0 x
              (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx, h_step_35997 k])
                (by linarith))).1)]
          filter_upwards [ball_mem_nhds z (show 0 < r / 100 by positivity)] with x hx
          exact eq_of_dist_lem_16 hρ isOpen_ball hw.1.1 hb hs0 (h_step_49640 k)
            (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])
              (by linarith [h_step_35997 k]))
        simp_rw [heq]
        refine (tendsto_nhds_of_continuous_lem hρ (δ := r / 100) (by positivity)
          (continuous_lem_156 isOpen_ball fun x hx => aux_lem_4991 (aux_sym_4595 s hs0 x ?_).1)).comp h_step_215
        exact hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx]) (by linarith)
      exact (le_of_tendsto_frequently_lem hlim h_step_48441).trans (le_max_right _ _)
  set A : ℕ → Set (AuxStruct22 n) := fun N => ⋂ k, ⋂ (_ : N ≤ k), aux_sym_8494 k with hA
  have h_step_9851 : Monotone A := by
    intro N M hNM y hy
    simp only [hA, mem_iInter] at hy ⊢
    exact fun k hk => hy k (hNM.trans hk)
  have hcover : B ⊆ G ∪ ⋃ N, A N := by
    intro y hy
    by_cases h_step_55440 : y ∈ G
    · exact Or.inl h_step_55440
    right
    obtain ⟨N, hN⟩ := eventually_atTop.1 (key y hy h_step_55440)
    exact mem_iUnion.2 ⟨N, by simp only [hA, mem_iInter]; exact fun k hk => hN k hk⟩
  have hUnion : ENNReal.ofReal Λ * volume (⋃ N, A N) ≤ K := by
    rw [h_step_9851.measure_iUnion, ENNReal.mul_iSup]
    refine iSup_le fun N => (le_of_ennreal_lem_2 (measure_mono fun y hy => ?_) _).trans (h_step_21078 N)
    simp only [hA, mem_iInter] at hy
    exact hy N le_rfl
  intro h_step_41509
  have h_step_50523 : volume B ≤ volume (⋃ N, A N) :=
    calc volume B ≤ volume (G ∪ ⋃ N, A N) := measure_mono hcover
      _ ≤ volume G + volume (⋃ N, A N) := measure_union_le _ _
      _ = volume (⋃ N, A N) := by rw [h_step_41509, zero_add]
  exact lt_irrefl _ (h_step_45279.trans_le ((le_of_ennreal_lem_2 h_step_50523 _).trans hUnion))


end aux_sym_5167.AuxNs5459
