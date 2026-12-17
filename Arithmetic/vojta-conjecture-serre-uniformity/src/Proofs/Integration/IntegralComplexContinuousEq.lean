module

public import Proofs.Convex.ConvexEuclideanContinuousEq

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5795

theorem integral_eq_lem_83 (p : AuxNs119) (a b : ℝ) :
    ∫ θ in a..b, aux_sym_3581 θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  unfold aux_sym_3581
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul, integral_const_mul, integral_cos,
    integral_sin]

theorem integral_eq_zero_lem_9 (p : AuxNs119) : ∫ θ in (0 : ℝ)..2 * π, aux_sym_3581 θ p = 0 := by
  simp [integral_eq_lem_83]

theorem integral_eq_lem_58 (p : AuxNs119) : ∫ θ in (0 : ℝ)..π, aux_sym_3581 θ p = 2 * p 1 := by
  rw [integral_eq_lem_83]; simp; ring

theorem integral_eq_lem_97 (p : AuxNs119) : ∫ θ in π..2 * π, aux_sym_3581 θ p = -(2 * p 1) := by
  rw [integral_eq_lem_83]; simp; ring

theorem norm_eq_lem_17 (d : AuxNs119) : ∃ φ : ℝ, ∀ θ, aux_sym_3581 θ d = ‖d‖ * sin (θ - φ) := by
  let z : ℂ := ⟨d 1, -d 0⟩
  have hz : ‖z‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, norm_eq_lem_122]
    congr 1
    simp only [z]; ring
  refine ⟨z.arg, fun θ => ?_⟩
  have h1 : ‖d‖ * cos z.arg = d 1 := hz ▸ Complex.norm_mul_cos_arg z
  have h2 : ‖d‖ * sin z.arg = -d 0 := hz ▸ Complex.norm_mul_sin_arg z
  rw [sin_sub, aux_sym_3581]
  linear_combination -sin θ * h1 + cos θ * h2

theorem integral_norm_eq_lem_3 (d : AuxNs119) (a : ℝ) : ∫ θ in a..a + π, |aux_sym_3581 θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := norm_eq_lem_17 d
  have hper : Function.Periodic (fun θ => |aux_sym_3581 θ d|) π := fun θ => by
    simp only [aux_eq_lem_9875, abs_neg]
  rw [hper.intervalIntegral_add_eq a φ]
  have h_step_54194 : ∫ θ in φ..φ + π, |aux_sym_3581 θ d| = ∫ θ in φ..φ + π, ‖d‖ * sin (θ - φ) := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    simp only [hφ]
    exact abs_of_nonneg (mul_nonneg (norm_nonneg d)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [h_step_54194, integral_const_mul, integral_comp_sub_right (fun x => sin x) φ, integral_sin]
  simp; ring

theorem integral_dist_lem_3 (p q : AuxNs119) (a : ℝ) :
    ∫ θ in a..a + π, max (aux_sym_3581 θ p) (aux_sym_3581 θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have hmax : ∀ θ, max (aux_sym_3581 θ p) (aux_sym_3581 θ q) = (aux_sym_3581 θ (p + q) + |aux_sym_3581 θ (p - q)|) / 2 := fun θ => by
    rw [aux_eq_lem_13105, aux_eq_lem_8386]
    rcases le_total (aux_sym_3581 θ p) (aux_sym_3581 θ q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmax]
  rw [intervalIntegral.integral_div, integral_add ((continuous_lem_50 _).intervalIntegrable _ _)
    ((continuous_lem_50 _).abs.intervalIntegrable _ _), integral_norm_eq_lem_3, integral_eq_lem_83, dist_eq_norm,
    sin_add_pi, cos_add_pi, PiLp.add_apply, PiLp.add_apply]
  ring

theorem integral_dist_eq_lem_9 (p q : AuxNs119) :
    ∫ θ in (0 : ℝ)..2 * π, max (aux_sym_3581 θ p) (aux_sym_3581 θ q) = 2 * dist p q := by
  have hc : Continuous fun θ => max (aux_sym_3581 θ p) (aux_sym_3581 θ q) :=
    (continuous_lem_50 p).max (continuous_lem_50 q)
  have h1 := integral_dist_lem_3 p q 0
  have h2 := integral_dist_lem_3 p q π
  rw [zero_add] at h1
  rw [two_mul π, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable _ _), h1, h2]
  simp; ring

theorem integral_eq_lem_100 {K : Set AuxNs119} (hK : IsBounded K) (a : ℝ) :
    2 * aux_sym_8658 K = (∫ θ in a..a + π, aux_decl_429 K θ) + ∫ θ in a + π..a + π + π, aux_decl_429 K θ := by
  have hc := continuous_lem_33 hK
  have h := (aux_lem_3022 K).intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), aux_sym_8658, h, add_assoc,
    ← two_mul π]
  ring

theorem integral_eq_lem_96 {K : Set AuxNs119} (hK : IsBounded K) :
    2 * aux_sym_8658 K = ∫ θ in (0 : ℝ)..0 + π, (aux_decl_429 K θ + aux_decl_429 K (θ + π)) := by
  have hc := continuous_lem_33 hK
  rw [integral_eq_lem_100 hK 0, integral_add (hc.intervalIntegrable _ _)
    ((hc.comp' (continuous_add_const π)).intervalIntegrable _ _), integral_comp_add_right (aux_decl_429 K) π]

theorem integral_le_of_continuous_lem_5 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem integral_eq_lem_44 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr fun θ hθ => h θ (Set.uIcc_of_le hab ▸ hθ)

theorem integral_le_of_continuous_lem_2 {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using integral_le_of_continuous_lem_5 hab continuous_const hf h

theorem aux_le_lem_3811 {K K' : Set AuxNs119} (hK : IsBounded K) (hK' : IsBounded K') (p : AuxNs119) (δ : ℝ)
    (h : ∀ θ, aux_decl_429 K θ ≤ aux_decl_429 K' θ + aux_sym_3581 θ p + δ) : aux_sym_8658 K ≤ aux_sym_8658 K' + π * δ := by
  have hc := continuous_lem_33 hK'
  have hp := continuous_lem_50 p
  have hint := integral_le_of_continuous_lem_5 two_pi_pos.le (continuous_lem_33 hK) ((hc.fun_add hp).fun_add continuous_const)
    fun θ _ => h θ
  rw [integral_add ((hc.fun_add hp).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _), integral_eq_zero_lem_9,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold aux_sym_8658
  linarith

theorem aux_le_lem_970 {A B C D : Set AuxNs119} (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hD : IsBounded D) (h : ∀ θ, aux_decl_429 A θ - aux_decl_429 B θ ≤ aux_decl_429 C θ - aux_decl_429 D θ) : aux_sym_8658 A - aux_sym_8658 B ≤ aux_sym_8658 C - aux_sym_8658 D := by
  have hint := integral_le_of_continuous_lem_5 two_pi_pos.le ((continuous_lem_33 hA).fun_sub (continuous_lem_33 hB))
    ((continuous_lem_33 hC).fun_sub (continuous_lem_33 hD)) fun θ _ => h θ
  rw [integral_sub ((continuous_lem_33 hA).intervalIntegrable _ _) ((continuous_lem_33 hB).intervalIntegrable _ _),
    integral_sub ((continuous_lem_33 hC).intervalIntegrable _ _) ((continuous_lem_33 hD).intervalIntegrable _ _)] at hint
  unfold aux_sym_8658
  linarith

end aux_sym_4249.AuxNs65.AuxNs5795
