module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureCoprime
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512
import Proofs.CoreArithmetic.CoreArithmeticNs298CoreArithmeticEq

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_ne_zero_lem_660 (x y y' : CoreArithmeticNs2402 M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using convex_measure_eq_lem_7224 x y x y'

theorem core_arithmetic_prop_lem_3242 {S : CoreArithmeticNs3906 M} {y : CoreArithmeticNs2402 M} (hy : ∀ a, S.CoreArithmeticNs50 (y.step a)) {c : ℝ≥0} (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.CoreArithmeticNs50 ((convex_measure_eq_lem_3002 R (c • y)).step a) := by
  rw [convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 hc]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact hy _
  · exact ⟨fun _ => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 _).le, fun _ => ⟨(CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 _).le, (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 _).le⟩⟩

theorem core_arithmetic_le_lem_3574 (z : CoreArithmeticNs2402 M) : ∀ᶠ R : ℕ in atTop, dist z (convex_measure_eq_lem_3002 R z) ≤ 1 + √M.mass_2 := by
  have lim := (z.tendsto_abs_integral_eq_lem.comp tendsto_natCast_atTop_atTop).eventually (Metric.closedBall_mem_nhds z one_pos)
  filter_upwards [lim] with R hR
  refine (dist_triangle _ (z.convex_measure_le_lem_8 R) _).trans (add_le_add (dist_comm z _ ▸ hR) ?_)
  exact (FilteredRingGrading.convex_measure_le_lem_3330 one_pos _).trans_eq (one_mul _)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem abs_le_of_zmod_lem_2 (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = (p : ℝ≥0) ^ e * ω v := ⟨_, rfl⟩
  have h₁ : ((⌊t / 2⌋₊ : ℝ≥0) : ℝ) ≤ (t / 2 : ℝ≥0) := NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  have h₂ : ((t / 2 : ℝ≥0) : ℝ) < (⌊t / 2⌋₊ + 1 : ℝ≥0) := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [wt, ← ht, abs_le]
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith

theorem tendsto_eq_of_zmod_lem {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, norm_integral_eq_of_measurable_lem (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (matrix_linear_mem_of_val_lem_10 : ∀ e, IsCoprimeLePred18 (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((convexMeasureDef_200 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (coeffDef_78 (f e) (g e) s)) atTop (𝓝 (zmodZmodDef_106 C ω • x (zmodZmodDef_230 C ω s))) := by
  obtain ⟨abelian_heights_eq_lem_3072, val⟩ := tendsto_eventually_of_zmod_lem C ω f g matrix_linear_mem_of_val_lem_10
  have coef : Tendsto (fun e => ((p : ℝ≥0) ^ e)⁻¹ * ((convexMeasureDef_200 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (zmodZmodDef_106 C ω)) := by
    refine NNReal.tendsto_coe.1 (abelian_heights_eq_lem_3072.congr fun e => ?_)
    obtain ⟨f₀, g₀, h_step_hyp_45894, nonneg⟩ := convex_measure_exists_lem_402 (wt p ω e) (fun v => even_two_mul _) C
    have cast : ((convexMeasureDef_200 (wt p ω e) C (f e) (g e)).toNat : ℝ) = convexMeasureDef_200 (wt p ω e) C (f e) (g e) := by
      exact_mod_cast Int.toNat_of_nonneg (nonneg.trans ((matrix_linear_mem_of_val_lem_10 e).2 f₀ g₀ h_step_hyp_45894.1))
    push_cast
    rw [cast, div_eq_inv_mul]
  rcases (zero_le (a := zmodZmodDef_106 C ω)).eq_or_lt with zero | pos
  · rw [← zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, tendsto_iff_dist_tendsto_zero]
    have := (NNReal.tendsto_coe.2 coef).mul_const r
    rw [← zero, NNReal.coe_zero, zero_mul] at this
    exact this.congr fun e => by rw [← hx (coeffDef_78 (f e) (g e) s), ← convex_measure_eq_lem_6884, norm_integral_eq_of_measurable_lem]
  · have := (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto (zmodZmodDef_106 C ω, x (zmodZmodDef_230 C ω s))).comp (coef.prodMk_nhds tendsto_const_nhds)
    exact this.congr' ((val pos).mono fun e he => by simp only [he, Function.comp_apply])

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : ConvexMeasureNs906 M} {m : ℕ} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → CoreArithmeticNs2402 M} (hy : ∀ v ∈ C, ∀ a, S.CoreArithmeticNs50 ((y (linear_recurrence_le_lem p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (linear_recurrence_le_lem p v) = ω v) (s : OnePoint (ZMod p))
include hS hy hw

theorem card_le_of_zmod_lem_38 (e : ℕ) {f g : (ZMod p)[X]} (matrix_linear_mem_of_val_lem_10 : IsCoprimeLePred18 (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v) (linear_recurrence_le_lem p s))
      (((convexMeasureDef_200 (wt p ω e) C f g).toNat : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (coeffDef_78 f g s)) ⊞₂
        (p : ℝ≥0) ^ e • convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s)) ≤
      C.card * (2 * norm_integral_eq_of_measurable_lem S.toCoreArithmeticNs506.convexMeasureDef_8 + 2 * (1 + √M.mass_2)) := by
  have CoreArithmeticNs3418 : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨R, hR⟩ := (((C.map (linear_recurrence_le_lem p)).eventually_all).2 fun v _ =>
    core_arithmetic_le_lem_3574 ((p : ℝ≥0) ^ e • y v)).exists
  obtain ⟨z, hz⟩ : ∃ z : OnePoint K → CoreArithmeticNs2402 M, z = fun v => convex_measure_eq_lem_3002 R ((p : ℝ≥0) ^ e • y v) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : OnePoint K → ℕ, ∀ v, a (linear_recurrence_le_lem p v) = wt p ω e v :=
    ⟨Function.extend (linear_recurrence_le_lem p) (wt p ω e) 0, (linear_recurrence_le_lem p).injective.extend_apply _ _⟩
  have exact := core_arithmetic_prop_of_zmod_lem_44 p hS C matrix_linear_mem_of_val_lem_10 (z := z) (z' := fun v => (a v : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ z v)
    (fun v _ => ⟨R, hz ▸ convex_measure_eq_lem_1544 R _⟩) (fun v core_arithmetic_eq_lem_15176 => hz ▸ core_arithmetic_prop_lem_3242 (hy v core_arithmetic_eq_lem_15176) CoreArithmeticNs3418 R)
    (fun v _ => by rw [ha, wt]) s
  have scale : ∀ x : OnePoint K → CoreArithmeticNs2402 M, (p : ℝ≥0) ^ e • convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) x (linear_recurrence_le_lem p s) =
      convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => (p : ℝ≥0) ^ e • x v) (linear_recurrence_le_lem p s) := fun x => by
    rw [← convex_measure_eq_of_zmod_lem_584, (convex_measure_prop_of_zmod_lem_98 p e s).1]
  have sum_ne_zero_of_abs_lem : ∀ v ∈ C, dist ((p : ℝ≥0) ^ e • y (linear_recurrence_le_lem p v)) (z (linear_recurrence_le_lem p v)) ≤ 1 + √M.mass_2 := fun v core_arithmetic_eq_lem_15176 =>
    hz ▸ hR _ (Finset.mem_map_of_mem _ core_arithmetic_eq_lem_15176)
  have h₁ := sum_eq_zero_lem_60 p (C.map (linear_recurrence_le_lem p)) (fun v => (p : ℝ≥0) ^ e • (w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v))
    (fun v => (a v : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ z v) (linear_recurrence_le_lem p s)
  have h₂ := sum_eq_zero_lem_60 p (C.map (linear_recurrence_le_lem p)) (fun v => (p : ℝ≥0) ^ e • y v) z (linear_recurrence_le_lem p s)
  rw [Finset.sum_map] at h₁ h₂
  replace h₂ := h₂.trans (Finset.sum_le_card_nsmul C _ _ sum_ne_zero_of_abs_lem)
  replace h₁ := h₁.trans (Finset.sum_le_card_nsmul C _ (2 * norm_integral_eq_of_measurable_lem S.toCoreArithmeticNs506.convexMeasureDef_8 + (1 + √M.mass_2)) fun v core_arithmetic_eq_lem_15176 => by
    rw [convex_measure_eq_lem_5054, ← mul_smul, hw v core_arithmetic_eq_lem_15176, ha]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ (sum_ne_zero_of_abs_lem v core_arithmetic_eq_lem_15176))
    rw [abs_eq_fld, ← norm_integral_eq_of_measurable_lem, prime_card_zmod_eq_lem]
    exact mul_le_mul_of_nonneg_right (abs_le_of_zmod_lem_2 p ω e v) (convex_measure_eq_zero_lem_728 _))
  rw [exact, nsmul_eq_mul] at h₁
  rw [scale, scale]
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ (core_arithmetic_ne_zero_lem_660 _ _ _)).trans ?_)
  rw [nsmul_eq_mul, dist_comm] at h₂
  linarith

theorem core_arithmetic_eq_lem_10490 : convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v) (linear_recurrence_le_lem p s) =
    zmodZmodDef_106 C ω • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s) := by
  choose f g matrix_linear_mem_of_val_lem_10 _ using fun e => convex_measure_exists_lem_402 (wt p ω e) (fun v => even_two_mul _) C
  have star := tendsto_eq_of_zmod_lem p (fun l => S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p l)) (fun l => prime_card_zmod_eq_lem S _) C ω matrix_linear_mem_of_val_lem_10 s
  have sum := (convex_measure_le_of_cont_lem_2.tendsto (_, convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s))).comp
    (star.prodMk_nhds tendsto_const_nhds)
  have small : Tendsto (fun e : ℕ => ((p : ℝ) ^ e)⁻¹ * (C.card * (2 * norm_integral_eq_of_measurable_lem S.toCoreArithmeticNs506.convexMeasureDef_8 + 2 * (1 + √M.mass_2)))) atTop
      (𝓝 0) := by
    have one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small))
    sum
  have CoreArithmeticNs3418 : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := mul_le_mul_of_nonneg_left (card_le_of_zmod_lem_38 p hS C hy hw s e (matrix_linear_mem_of_val_lem_10 e)) (((p : ℝ≥0) ^ e)⁻¹).coe_nonneg
  rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem, convex_measure_eq_lem_5054, inv_smul_smul₀ CoreArithmeticNs3418, inv_smul_smul₀ CoreArithmeticNs3418, ← mul_smul, dist_comm] at this
  simpa using this

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
