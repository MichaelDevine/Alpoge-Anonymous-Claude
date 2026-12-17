module

public import Proofs.Convex.ConvexEuclideanContinuousEq2

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5795

private theorem aux_lem_185 {K : Set AuxNs119} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (aux_decl_429 K) MeasureTheory.volume a b :=
  (continuous_lem_33 hK).intervalIntegrable a b

theorem integral_le_of_continuous_lem_5 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) :
    ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem integral_eq_lem_44 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr (Set.uIcc_of_le hab ▸ h)

theorem integral_le_of_continuous_lem_2 {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using integral_le_of_continuous_lem_5 hab continuous_const hf h

theorem integral_eq_lem_83 (p : AuxNs119) (a b : ℝ) :
    ∫ θ in a..b, aux_sym_3581 θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  simp only [aux_sym_3581]
  rw [integral_add (intervalIntegrable_cos.const_mul _) (intervalIntegrable_sin.const_mul _)]
  simp only [integral_const_mul, integral_cos, integral_sin]

theorem integral_eq_zero_lem_9 (p : AuxNs119) : ∫ θ in (0 : ℝ)..2 * π, aux_sym_3581 θ p = 0 := by
  simp [integral_eq_lem_83]

theorem integral_eq_lem_58 (p : AuxNs119) : ∫ θ in (0 : ℝ)..π, aux_sym_3581 θ p = 2 * p 1 := by
  rw [integral_eq_lem_83]; norm_num; ring

theorem integral_eq_lem_97 (p : AuxNs119) : ∫ θ in π..2 * π, aux_sym_3581 θ p = -(2 * p 1) := by
  rw [integral_eq_lem_83]; norm_num; ring

theorem norm_eq_lem_17 (d : AuxNs119) : ∃ φ : ℝ, ∀ θ, aux_sym_3581 θ d = ‖d‖ * sin (θ - φ) := by
  have hz : ‖(⟨d 1, -d 0⟩ : ℂ)‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, norm_eq_lem_122]; ring_nf
  refine ⟨Complex.arg ⟨d 1, -d 0⟩, fun θ => ?_⟩
  have h1 := Complex.norm_mul_cos_arg ⟨d 1, -d 0⟩
  have h2 := Complex.norm_mul_sin_arg ⟨d 1, -d 0⟩
  rw [hz] at h1 h2
  rw [sin_sub, aux_sym_3581]
  linear_combination -(sin θ) * h1 + cos θ * h2

theorem integral_norm_eq_lem_3 (d : AuxNs119) (a : ℝ) : ∫ θ in a..a + π, |aux_sym_3581 θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := norm_eq_lem_17 d
  have hper : Function.Periodic (fun θ => |aux_sym_3581 θ d|) π := fun θ => by simp [aux_eq_lem_9875]
  rw [hper.intervalIntegral_add_eq a φ, integral_eq_lem_44 (le_add_of_nonneg_right pi_pos.le)
    (g := fun θ => ‖d‖ * sin (θ - φ)) fun θ hθ => by
      rw [hφ, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])))],
    integral_const_mul, integral_comp_sub_right sin]
  simp [integral_sin]; ring

theorem integral_dist_lem_3 (p q : AuxNs119) (a : ℝ) :
    ∫ θ in a..a + π, max (aux_sym_3581 θ p) (aux_sym_3581 θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have h : ∀ θ, max (aux_sym_3581 θ p) (aux_sym_3581 θ q) =
      (aux_sym_3581 θ (p + q) + |aux_sym_3581 θ (p - q)|) / 2 := fun θ => by
    rw [aux_eq_lem_13105, aux_eq_lem_8386]; grind
  simp only [h]
  rw [integral_div, integral_add ((continuous_lem_50 _).intervalIntegrable _ _)
    ((continuous_lem_50 _).abs.intervalIntegrable _ _), integral_eq_lem_83, integral_norm_eq_lem_3,
    dist_eq_norm]
  simp [sin_add_pi, cos_add_pi]; ring

theorem integral_dist_eq_lem_9 (p q : AuxNs119) :
    ∫ θ in (0 : ℝ)..2 * π, max (aux_sym_3581 θ p) (aux_sym_3581 θ q) = 2 * dist p q := by
  have hc := ((continuous_lem_50 p).max (continuous_lem_50 q)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have h0 := integral_dist_lem_3 p q 0
  have h1 := integral_dist_lem_3 p q π
  rw [zero_add] at h0
  rw [← two_mul] at h1
  rw [← integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π)), h0, h1]
  simp; ring

theorem integral_eq_lem_100 {K : Set AuxNs119} (hK : IsBounded K) (a : ℝ) :
    2 * aux_sym_8658 K = (∫ θ in a..a + π, aux_decl_429 K θ) + ∫ θ in a + π..a + π + π, aux_decl_429 K θ := by
  rw [integral_add_adjacent_intervals (aux_lem_185 hK _ _) (aux_lem_185 hK _ _),
    add_assoc, ← two_mul, ← (aux_lem_3022 K).intervalIntegral_add_eq 0 a, zero_add, aux_sym_8658]
  ring

theorem integral_eq_lem_96 {K : Set AuxNs119} (hK : IsBounded K) :
    2 * aux_sym_8658 K = ∫ θ in (0 : ℝ)..0 + π, (aux_decl_429 K θ + aux_decl_429 K (θ + π)) := by
  have hc := continuous_lem_33 hK
  rw [integral_add (g := fun θ => aux_decl_429 K (θ + π)) (aux_lem_185 hK _ _)
    ((hc.comp (continuous_add_const π)).intervalIntegrable _ _),
    integral_comp_add_right (aux_decl_429 K), integral_eq_lem_100 hK 0]

theorem aux_le_lem_3811 {K K' : Set AuxNs119} (hK : IsBounded K) (hK' : IsBounded K') (p : AuxNs119)
    (δ : ℝ) (h : ∀ θ, aux_decl_429 K θ ≤ aux_decl_429 K' θ + aux_sym_3581 θ p + δ) : aux_sym_8658 K ≤ aux_sym_8658 K' + π * δ := by
  have hd := (continuous_lem_50 p).intervalIntegrable (μ := MeasureTheory.volume)
  have := integral_le_of_continuous_lem_5 (a := 0) (b := 2 * π) (by positivity) (continuous_lem_33 hK)
    (((continuous_lem_33 hK').add (continuous_lem_50 p)).add continuous_const) fun θ _ => h θ
  simp only [Pi.add_apply] at this
  rw [integral_add ((aux_lem_185 hK' _ _).add (hd _ _)) intervalIntegrable_const,
    integral_add (aux_lem_185 hK' _ _) (hd _ _), integral_eq_zero_lem_9, integral_const] at this
  simp only [aux_sym_8658, smul_eq_mul] at this ⊢
  linarith

theorem aux_le_lem_970 {A B C D : Set AuxNs119} (hA : IsBounded A) (hB : IsBounded B)
    (hC : IsBounded C) (hD : IsBounded D) (h : ∀ θ, aux_decl_429 A θ - aux_decl_429 B θ ≤ aux_decl_429 C θ - aux_decl_429 D θ) :
    aux_sym_8658 A - aux_sym_8658 B ≤ aux_sym_8658 C - aux_sym_8658 D := by
  have := integral_le_of_continuous_lem_5 (a := 0) (b := 2 * π) (by positivity)
    ((continuous_lem_33 hA).sub (continuous_lem_33 hB)) ((continuous_lem_33 hC).sub (continuous_lem_33 hD))
    fun θ _ => h θ
  simp only [Pi.sub_apply] at this
  rw [integral_sub (aux_lem_185 hA _ _) (aux_lem_185 hB _ _), integral_sub (aux_lem_185 hC _ _) (aux_lem_185 hD _ _)] at this
  simp only [aux_sym_8658]
  linarith

end aux_sym_4249.AuxNs65.AuxNs5795
