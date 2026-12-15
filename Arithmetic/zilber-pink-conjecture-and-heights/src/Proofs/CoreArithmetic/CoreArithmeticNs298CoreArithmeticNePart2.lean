module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureCoprimePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512Part2
import Proofs.MatrixLinear.CoreArithmeticNs298CoreArithmeticEq

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_ne_zero_lem_660 (x y y' : CoreArithmeticNs2402 M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using CoreArithmeticNs3666.convex_measure_eq_lem_7224 x y x y'

theorem core_arithmetic_prop_lem_3242 {S : CoreArithmeticNs3906 M} {y : CoreArithmeticNs2402 M} (hy : ∀ a, S.CoreArithmeticNs50 (y.step a)) {c : ℝ≥0}
    (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.CoreArithmeticNs50 ((convex_measure_eq_lem_3002 R (c • y)).step a) := by
  have top : S.CoreArithmeticNs50 ⊤ := ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  have bot : S.CoreArithmeticNs50 ⊥ :=
    ⟨fun _ => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 _).le, fun _ =>
        ⟨(CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 _).le, (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 _).le⟩⟩
  simp only [ConvexMeasureNs2026.convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  · exact top
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hc]
    exact hy _
  · exact bot

theorem core_arithmetic_le_lem_3574 (z : CoreArithmeticNs2402 M) : ∀ᶠ R : ℕ in atTop, dist z (convex_measure_eq_lem_3002 R z) ≤
    1 + √M.mass_2 := by
  have sum_ne_zero_of_abs_lem := ((FilteredRingGrading.tendsto_abs_integral_eq_lem z).comp tendsto_natCast_atTop_atTop).eventually
      (Metric.ball_mem_nhds z one_pos)
  filter_upwards [sum_ne_zero_of_abs_lem] with R hR
  have clip : dist z (FilteredRingGrading.convex_measure_le_lem_8 (R : ℝ≥0) z) ≤ 1 := by
    rw [dist_comm]
    exact (Metric.mem_ball.1 hR).le
  have round := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos (FilteredRingGrading.convex_measure_le_lem_8 (R : ℝ≥0) z)
  rw [one_mul, ConvexMeasureNs826.sum_mem_lem_2074] at round
  exact (dist_triangle _ _ _).trans (add_le_add clip round)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem abs_le_of_zmod_lem_2 (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  have lo := NNReal.coe_le_coe.2 (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2))
  have hi := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  have hw : ((wt p ω e v : ℝ≥0) : ℝ) = 2 * ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) := by simp [wt]
  rw [hw, abs_le]
  push_cast at lo hi ⊢
  constructor <;> linarith

theorem tendsto_eq_of_zmod_lem {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, norm_integral_eq_of_measurable_lem (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (matrix_linear_mem_of_val_lem_10 : ∀ e, IsCoprimeLePred18 (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((convexMeasureDef_200 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (coeffDef_78 (f e) (g e) s)) atTop (𝓝 (zmodZmodDef_106 C ω • x (zmodZmodDef_230 C ω s))) := by
  obtain ⟨abelian_heights_eq_lem_3072, val⟩ := tendsto_eventually_of_zmod_lem C ω f g matrix_linear_mem_of_val_lem_10
  have cut : ∀ e, ((((p : ℝ≥0) ^ e)⁻¹ *
      ((convexMeasureDef_200 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0) : ℝ≥0) : ℝ) =
      max ((convexMeasureDef_200 (wt p ω e) C (f e) (g e) : ℝ) / p ^ e) 0 := by
    intro e
    have hp : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e
    rcases le_total (convexMeasureDef_200 (wt p ω e) C (f e) (g e)) 0 with h | h
    · rw [Int.toNat_of_nonpos h, max_eq_right
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hp.le)]
      simp
    · have hn : (((convexMeasureDef_200 (wt p ω e) C (f e) (g e)).toNat : ℕ) : ℝ) =
        (convexMeasureDef_200 (wt p ω e) C (f e) (g e) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [max_eq_left (div_nonneg (by exact_mod_cast h) hp.le)]
      push_cast
      rw [hn, div_eq_inv_mul]
  have matrixDef_808 : Tendsto (fun e =>
      ((p : ℝ≥0) ^ e)⁻¹ * ((convexMeasureDef_200 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (zmodZmodDef_106 C ω)) := by
    have := abelian_heights_eq_lem_3072.max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_left (zmodZmodDef_106 C ω).coe_nonneg] at this
    exact NNReal.tendsto_coe.1 (this.congr fun e => (cut e).symm)
  rcases (zero_le : (0 : ℝ≥0) ≤ zmodZmodDef_106 C ω).eq_or_lt with h0 | h0
  ·
    rw [← h0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, tendsto_iff_dist_tendsto_zero]
    rw [← h0] at matrixDef_808
    have := (NNReal.tendsto_coe.2 matrixDef_808).mul_const r
    rw [NNReal.coe_zero, zero_mul] at this
    refine this.congr fun e => ?_
    show _ = norm_integral_eq_of_measurable_lem _
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, hx]
  ·
    refine ((CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto _).comp
        (matrixDef_808.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [val h0] with e he
    simp only [Function.comp_apply, he]

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : ConvexMeasureNs906 M} {m : ℕ} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → CoreArithmeticNs2402 M}
      (hy : ∀ v ∈ C, ∀ a, S.CoreArithmeticNs50 ((y (linear_recurrence_le_lem p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (linear_recurrence_le_lem p v) = ω v)
      (s : OnePoint (ZMod p))
include hS hy hw

theorem card_le_of_zmod_lem_38 (e : ℕ) {f g : (ZMod p)[X]} (matrix_linear_mem_of_val_lem_10 : IsCoprimeLePred18 (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v) (linear_recurrence_le_lem p s))
      (((convexMeasureDef_200 (wt p ω e) C f g).toNat : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (coeffDef_78 f g s)) ⊞₂
        (p : ℝ≥0) ^ e • convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s)) ≤
      C.card * (2 * norm_integral_eq_of_measurable_lem S.toCoreArithmeticNs506.convexMeasureDef_8 + 2 * (1 + √M.mass_2)) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have matrix_linear_le_lem_2338 : ∀ x : OnePoint K → CoreArithmeticNs2402 M, (p : ℝ≥0) ^ e • convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) x (linear_recurrence_le_lem p s) =
      convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun u => (p : ℝ≥0) ^ e • x u) (linear_recurrence_le_lem p s) := fun x => by
    rw [← convex_measure_eq_of_zmod_lem_584 p x (linear_recurrence_le_lem p s) C e, (convex_measure_prop_of_zmod_lem_98 (K := K) p e s).1]
  have sum_ne_zero_of_abs_lem : ∀ v ∈ C, ∀ᶠ R : ℕ in atTop, dist ((p : ℝ≥0) ^ e • y (linear_recurrence_le_lem p v))
      (convex_measure_eq_lem_3002 R ((p : ℝ≥0) ^ e • y (linear_recurrence_le_lem p v))) ≤ 1 + √M.mass_2 := fun v _ =>
          core_arithmetic_le_lem_3574 _
  obtain ⟨R, hR⟩ := ((Filter.eventually_all_finset C).2 sum_ne_zero_of_abs_lem).exists
  obtain ⟨z', hz'⟩ : ∃ z' : OnePoint K → CoreArithmeticNs2402 M, ∀ v, z' (linear_recurrence_le_lem p v) =
      ((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p v) ⊞₂ convex_measure_eq_lem_3002 R
          ((p : ℝ≥0) ^ e • y (linear_recurrence_le_lem p v)) :=
    ⟨Function.extend (linear_recurrence_le_lem p) _ 0, fun v => (linear_recurrence_le_lem p).injective.extend_apply _ _ v⟩
  have core_arithmetic_eq_of_matrix_lem_476 := core_arithmetic_prop_of_zmod_lem_44 p hS C (n := fun v => ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊) matrix_linear_mem_of_val_lem_10
    (z := fun u => convex_measure_eq_lem_3002 R ((p : ℝ≥0) ^ e • y u)) (z' := z')
        (fun v _ => ⟨R, ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _⟩)
    (fun v core_arithmetic_eq_lem_15176 a => core_arithmetic_prop_lem_3242 (hy v core_arithmetic_eq_lem_15176) hq R a) (fun v _ => hz' v) s
  have log_eventually_lem_8 : dist (convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p))
      (fun u => (p : ℝ≥0) ^ e • (w u • S.mvpoly_poly_weighted_homog_le_lem_2 u ⊞₂ y u)) (linear_recurrence_le_lem p s))
      (convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z' (linear_recurrence_le_lem p s)) ≤ C.card * (2 * norm_integral_eq_of_measurable_lem S.toCoreArithmeticNs506.convexMeasureDef_8 + (1 + √M.mass_2)) := by
    refine (sum_eq_zero_lem_60 p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_).trans_eq (nsmul_eq_mul _ _)
    show dist ((p : ℝ≥0) ^ e • (w (linear_recurrence_le_lem p v) • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p v) ⊞₂ y (linear_recurrence_le_lem p v))) (z' (linear_recurrence_le_lem p v)) ≤ _
    rw [hz', CoreArithmeticNs3666.convex_measure_eq_lem_5054, ← mul_smul, hw v core_arithmetic_eq_lem_15176]
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ (hR v core_arithmetic_eq_lem_15176))
    have matrixLinearDef_184 : |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ)
        - (((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) : ℝ)| ≤ 2 :=
      abs_le_of_zmod_lem_2 p ω e v
    rw [CoreArithmeticNs3666.abs_eq_fld, ← prime_card_zmod_eq_lem S (linear_recurrence_le_lem p v)]
    exact mul_le_mul_of_nonneg_right matrixLinearDef_184 dist_nonneg
  have round : dist (convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun u => convex_measure_eq_lem_3002 R ((p : ℝ≥0) ^ e • y u)) (linear_recurrence_le_lem p s))
      (convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun u => (p : ℝ≥0) ^ e • y u) (linear_recurrence_le_lem p s)) ≤
          C.card * (1 + √M.mass_2) := by
    refine (sum_eq_zero_lem_60 p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [dist_comm]
    exact hR v core_arithmetic_eq_lem_15176
  have mid : dist (convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z' (linear_recurrence_le_lem p s))
      (((convexMeasureDef_200 (wt p ω e) C f g).toNat : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (coeffDef_78 f g s)) ⊞₂
        convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun u => (p : ℝ≥0) ^ e • y u) (linear_recurrence_le_lem p s)) ≤
            C.card * (1 + √M.mass_2) := by
    rw [core_arithmetic_eq_of_matrix_lem_476]
    exact (core_arithmetic_ne_zero_lem_660 _ _ _).trans round
  rw [matrix_linear_le_lem_2338, matrix_linear_le_lem_2338]
  exact (dist_triangle _ _ _).trans ((add_le_add log_eventually_lem_8 mid).trans_eq (by ring))

theorem core_arithmetic_eq_lem_10490 : convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v) (linear_recurrence_le_lem p s) =
    zmodZmodDef_106 C ω • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s) := by
  choose f g matrix_linear_mem_of_val_lem_10 _ using fun e => convex_measure_exists_lem_402 (wt p ω e) (fun v => even_two_mul _) C
  have hq : ∀ e : ℕ, ((p : ℝ≥0) ^ e) ≠ 0 := fun e =>
      pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have star := tendsto_eq_of_zmod_lem p (fun l => S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p l)) (fun l => prime_card_zmod_eq_lem S (linear_recurrence_le_lem p l)) C ω matrix_linear_mem_of_val_lem_10 s
  have lim := (CoreArithmeticNs3666.convex_measure_le_of_cont_lem_2.tendsto _).comp
    (star.prodMk_nhds (tendsto_const_nhds (x := convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s))))
  have small : Tendsto (fun e : ℕ => ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) *
      (C.card * (2 * norm_integral_eq_of_measurable_lem S.toCoreArithmeticNs506.convexMeasureDef_8 + 2 * (1 + √M.mass_2)))) atTop (𝓝 0) := by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp)).mul_const
      ((C.card : ℝ) * (2 * norm_integral_eq_of_measurable_lem S.toCoreArithmeticNs506.convexMeasureDef_8 + 2 * (1 + √M.mass_2)))
    rw [zero_mul] at this
    exact this.congr fun e => by simp
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small)) lim
  dsimp only [Function.comp_apply]
  rw [dist_comm, ← one_smul ℝ≥0 (convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v) (linear_recurrence_le_lem p s)),
    ← one_smul ℝ≥0 (convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s)), ← inv_mul_cancel₀ (hq e), mul_smul,
        mul_smul, mul_smul,
    ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left (card_le_of_zmod_lem_38 p hS C hy hw s e (matrix_linear_mem_of_val_lem_10 e)) (NNReal.coe_nonneg _)

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
