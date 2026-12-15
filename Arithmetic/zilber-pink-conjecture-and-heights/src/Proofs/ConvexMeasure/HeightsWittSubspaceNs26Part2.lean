module

public import Proofs.ConvexMeasure.HeightsConvexMeasureExistsPart7
public import Proofs.ConvexMeasure.HeightsCoreArithmeticNePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
abbrev WittSubspaceNs26 := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def MatrixLinearExpansionNs (w w' : S.WittSubspaceNs26) : Prop := (fun p => dist (w p) (w' p)) =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.WittSubspaceNs26}

private theorem prime_eventually_lem_10 (c : ℝ) : (fun _ => c) =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ) := by
  exact isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
    ((CoreArithmeticNs1618.tendsto_eventually_lem_44 S).comp R.tendsto_eventually_lem_6)))
private theorem convex_measure_prop_of_prime_lem_50 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.primeDef_32, dist (w p) (w' p) ≤ e p) : S.MatrixLinearExpansionNs w w' := by
  refine (IsBigO.of_bound' (h.mono fun p hp => ?_)).trans_isLittleO he
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans (Real.le_norm_self _)
private theorem tendsto_eq_of_prime_lem {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ}
    (he : e =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.primeDef_32 (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.primeDef_32 (𝓝 c) := by
  have hd : (fun p => a p - b p) =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ) :=
    (IsBigO.of_bound' (.of_forall fun p => (h p).trans (Real.le_norm_self _))).trans_isLittleO he
  simpa [sub_div] using ha.sub hd.tendsto_div_nhds_zero
theorem MatrixLinearExpansionNs.symm (h : S.MatrixLinearExpansionNs w w') : S.MatrixLinearExpansionNs w' w := by
  unfold MatrixLinearExpansionNs at *
  simpa only [dist_comm] using h
theorem MatrixLinearExpansionNs.trans (h : S.MatrixLinearExpansionNs w w') (h' : S.MatrixLinearExpansionNs w' w'') : S.MatrixLinearExpansionNs w w'' := by
  exact convex_measure_prop_of_prime_lem_50 (IsLittleO.add h h') (.of_forall fun p => dist_triangle _ _ _)
theorem convex_measure_eq_lem_1100 (h : ∀ᶠ p in R.primeDef_32, w p = w' p) : S.MatrixLinearExpansionNs w w' := by
  exact convex_measure_prop_of_prime_lem_50 (prime_eventually_lem_10 0) (h.mono fun p hp => by simp [hp])
theorem convex_measure_eq_lem_5120 {y} (h : S.CoreArithmeticNs42 y x.1) : S.PolynomialRingsNs6 x fun p => S.A.primeDef_126 p.2 (y p.1) := by
  exact ⟨y, h, (prime_eventually_lem_10 0).congr_left fun p => (dist_self _).symm⟩
theorem PolynomialRingsNs6.sum_ne_zero_of_abs_lem (h : S.PolynomialRingsNs6 x w) (h' : S.PolynomialRingsNs6 x w') : S.MatrixLinearExpansionNs w w' := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y₀, h₀, hn'⟩ := h'
  have lim : Tendsto (fun i => dist (y i) (y₀ i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_self] using CoreArithmeticNs42.tendsto_eq_lem_554 hy h₀
  refine MatrixLinearExpansionNs.trans (MatrixLinearExpansionNs.symm (w := fun p => S.A.primeDef_126 p.2 (y p.1)) hn) (MatrixLinearExpansionNs.trans (convex_measure_prop_of_prime_lem_50
    ((CoreArithmeticNs1618.core_arithmetic_eq_of_tendsto_lem_4 S lim).comp_tendsto R.tendsto_eventually_lem_6) (.of_forall fun p => ?_)) hn')
  simpa using (MatrixLinearNs110.convex_measure_le_lem_2554 p.2).dist_le_mul (y p.1) (y₀ p.1)
theorem PolynomialRingsNs6.congr (h : S.PolynomialRingsNs6 x w) (e : S.MatrixLinearExpansionNs w w') : S.PolynomialRingsNs6 x w' := by
  obtain ⟨y, hy, hn⟩ := h
  exact ⟨y, hy, MatrixLinearExpansionNs.trans (w := fun p => S.A.primeDef_126 p.2 (y p.1)) hn e⟩
theorem convex_measure_eventually_lem_20 {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ S.A.ConvexMeasureReductionNs2 (y' i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) ∧
      ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.primeDef_32, S.A.suppSumDef p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.primeDef_126 p.2 (y p.1 ⊞₂ y' p.1))
        (S.A.primeDef_126 p.2 (y p.1) ⊞₂ S.A.primeDef_126 p.2 (y' p.1)) ≤ 1 := by
  have hc := S.hA.nonneg
  have h_eq_hyp_1216 := (ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R)).eventually_ge_atTop (8 + 2 * S.c₀)
  refine ((R.convex_measure_eventually_of_log_prime_lem _ (.of_forall fun i P => MatrixLinearNs110.matrix_linear_le_lem_1636 P (y i) (y' i))
    ((h.and h_eq_hyp_1216).mono fun i ⟨⟨polynomial_rings_eq_lem_7266, h_eq_hyp_1952, hy, hy', h1, hρ, hD, hD'⟩, matrix_eq_zero_lem_168⟩ s => ?_)).and
    (R.tendsto_eventually_lem_6.eventually (h.and h_eq_hyp_1216))).mono
      fun p ⟨hp, ⟨polynomial_rings_eq_lem_7266, h_eq_hyp_1952, hy, hy', _, hρ, _⟩, matrix_eq_zero_lem_168⟩ => ⟨hp, ?_⟩
  · have box := S.hA.box _ _ 1 _ one_pos (by exact_mod_cast h1) polynomial_rings_eq_lem_7266 h_eq_hyp_1952 (convex_measure_iff_lem_166.2 hy)
      (convex_measure_iff_lem_166.2 hy')
    have := (S.d.log_prime_eq_lem_8 one_pos polynomial_rings_eq_lem_7266 h_eq_hyp_1952 (convex_measure_iff_lem_166.2 hy)
      (convex_measure_iff_lem_166.2 hy')).sum_le_tsum s fun P _ =>
        mul_nonneg (Real.log_natCast_nonneg _) (MatrixLinearNs110.matrix_linear_le_lem_1636 P _ _)
    have := mul_le_mul_of_nonneg_left (Real.log_le_self (x := 2 * ρ i / 1) (by positivity))
      (mul_nonneg hc (Nat.cast_nonneg (ρ i)))
    have h3 := pow_nonneg (by linarith : 0 ≤ R.J i) 3
    simp only [ConvexMeasureNs62.logPrimeSumDef_4] at box
    beta_reduce
    simp only [mul_comm (S.A.suppSumDef _ _ _)]
    linarith [S.d.convex_measure_eq_zero_lem_348 (polynomial_rings_eq_lem_7266.box h_eq_hyp_1952), mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Nat.cast_nonneg _) hρ 2) hc, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith :
      1 ≤ R.J i) (by norm_num : 2 ≤ 3)) hc, mul_le_mul_of_nonneg_right matrix_eq_zero_lem_168 h3]
  · refine (sq_le_one_iff₀ dist_nonneg).1 ((S.d.convex_measure_le_of_prime_lem_20 one_pos polynomial_rings_eq_lem_7266 h_eq_hyp_1952 (convex_measure_iff_lem_166.2 hy)
      (convex_measure_iff_lem_166.2 hy') p.2).1.trans ?_)
    have hcol := MatrixLinearNs110.matrix_linear_le_lem_1636 p.2 (y p.1) (y' p.1)
    beta_reduce at hp
    rw [le_div_iff₀ (by nlinarith)] at hp
    nlinarith [mul_nonneg hcol (by linarith : 0 ≤ R.J p.1)]
private theorem convex_measure_eventually_lem_154 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have matrix_eq_zero_lem_168 := ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R)
  filter_upwards [hC,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp matrix_eq_zero_lem_168).eventually_ge_atTop C,
    matrix_eq_zero_lem_168.eventually_gt_atTop 0] with i hi hb h0
  have h1 := Real.rpow_nonneg h0.le (1 / 10 : ℝ)
  have e : R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) = R.J i := by
    rw [← Real.rpow_add h0]; norm_num
  replace hb : C ≤ R.J i ^ (9 / 10 : ℝ) := hb
  rw [Real.norm_of_nonneg h1] at hi
  linarith [Real.le_norm_self (f i), mul_le_mul_of_nonneg_right hb h1]
private theorem ConvexMeasureNs1540.polynomial_rings_le_lem {y} (h : S.ConvexMeasureNs1540 y) :
    ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, convex_measure_eventually_lem_154 ((CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S).const_mul_left (max C 1)),
    CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi hl matrix_eq_zero_lem_168
  have hm := (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right C 1)).trans hl
  have h_lt_hyp_1466 : 0 ≤ R.J i := by linarith
  rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg h_lt_hyp_1466] at hi
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  nlinarith [(Real.le_norm_self (S.d.D (y i))).trans hi, le_max_left C 1, mul_nonneg h0 h_lt_hyp_1466,
    mul_nonneg (mul_nonneg h0 h0) h_lt_hyp_1466, sq_nonneg (R.J i)]
theorem PolynomialRingsNs6.box (h : S.PolynomialRingsNs6 x w) (h' : S.PolynomialRingsNs6 z w') : S.PolynomialRingsNs6 (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  obtain ⟨ρ, convexMeasureDef_462, hρ⟩ := hy.1.range
  obtain ⟨ρ', IsCombinatoricsGraphLtPred34, h_le_hyp_10960⟩ := hy'.1.range
  have of_le : ∀ {u : S.A.M.F} {r r' : ℕ}, ConvexMeasureNs2026.ConvexMeasureNs836 u r → r ≤ r' → ConvexMeasureNs2026.ConvexMeasureNs836 u r' :=
    fun {u r r'} hu hr => ⟨hu.1, top_unique (hu.2.1 ▸ u.anti (by simpa using hr)),
      le_bot_iff.1 (hu.2.2 ▸ u.anti (by simpa using hr))⟩
  refine ⟨_, (CoreArithmeticNs42.box hy hy').1, convex_measure_prop_of_prime_lem_50 ((prime_eventually_lem_10 1).add (hn.add hn'))
    ((convex_measure_eventually_lem_20 (ρ := fun i => ρ i + ρ' i + 1) ?_).mono fun p hp =>
      (dist_triangle _ _ _).trans (add_le_add hp.2 (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _)))⟩
  filter_upwards [convex_measure_eventually_lem_154 ((hρ.add h_le_hyp_10960).add (CoreArithmeticNs1618.core_arithmetic_eq_lem_24686 R 1)),
    ConvexMeasureNs1540.polynomial_rings_le_lem hy.1, ConvexMeasureNs1540.polynomial_rings_le_lem hy'.1] with i hi hD hD'
  exact ⟨hy.1.fin i, hy'.1.fin i, of_le (convexMeasureDef_462 i) (by omega), of_le (IsCombinatoricsGraphLtPred34 i) (by omega), by omega,
    by push_cast; linarith, hD, hD'⟩
theorem PolynomialRingsNs6.smul (h : S.PolynomialRingsNs6 x w) (t : ℝ≥0) : S.PolynomialRingsNs6 (t • x) fun p => t • w p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', -, sum_ne_zero_of_abs_lem, -⟩ := CoreArithmeticNs42.smul hy t
  exact ⟨y', hy', convex_measure_prop_of_prime_lem_50 ((prime_eventually_lem_10 2).add (hn.const_mul_left t)) (.of_forall fun p =>
    (dist_triangle _ (S.A.primeDef_126 p.2 (t • y p.1)) _).trans (add_le_add
      (((MatrixLinearNs110.convex_measure_le_lem_2554 p.2).dist_le_mul _ _).trans (by simpa using sum_ne_zero_of_abs_lem p.1))
      (le_of_eq (by rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem]))))⟩
theorem PolynomialRingsNs6.matrix_linear_eq_lem_120 (h : S.PolynomialRingsNs6 x w) (g : ProjectiveVarieties) : S.PolynomialRingsNs6 (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, hn⟩ := h
  refine ⟨_, (CoreArithmeticNs42.matrix_linear_eq_lem_120 hy g).1, hn.congr_left fun p => ?_⟩
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_14, MatrixLinearNs110.convex_measure_eq_lem_7158]
  exact (((S.A.res p.2).convex_measure_eq_lem_2734 (g p.1)).dist_eq _ _).symm
theorem core_arithmetic_eq_zero_lem_196 : S.PolynomialRingsNs6 0 fun _ => 0 := by
  have h0 : ∀ P, S.A.primeDef_126 P 0 = 0 := fun P => FilteredRingGrading.convex_measure_eq_zero_lem_252 _ _ _
  exact ⟨fun _ => 0, combinatorics_graph_eventually_lem_28, (prime_eventually_lem_10 0).congr_left fun p => by simp [h0]⟩
private theorem artin_galois_le_lem_2544 {y} (h : S.CoreArithmeticNs42 y x.1) :
    Tendsto (fun p => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.A.primeDef_126 p.2 (y p.1)) / S.lam p.1) R.primeDef_32 (𝓝 (norm_integral_eq_of_measurable_lem x)) :=
  ((CoreArithmeticNs42.tendsto_eq_lem_524 h).1.comp R.tendsto_eventually_lem_6).congr fun p => by
    simp only [Function.comp_apply, MatrixLinearNs110.convex_measure_eq_lem_3584]
private theorem CoreArithmeticNs42.tendsto_eq_lem_566 {y y'} (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' z.1) :
    Tendsto (fun p =>
    dist (S.A.primeDef_126 p.2 (y p.1)) (S.A.primeDef_126 p.2 (y' p.1)) / S.lam p.1) R.primeDef_32 (𝓝 (dist x z)) := by
  obtain ⟨w, hw, hn⟩ := PolynomialRingsNs6.box (convex_measure_eq_lem_5120 h) (convex_measure_eq_lem_5120 h')
  have lim := ((((artin_galois_le_lem_2544 h).pow 2).const_mul 2).add (((artin_galois_le_lem_2544 h').pow 2).const_mul 2)).sub
    ((tendsto_eq_of_prime_lem hn (fun p => by unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem; exact abs_dist_sub_le _ _ _) (artin_galois_le_lem_2544 hw)
    (b := fun p => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.A.primeDef_126 p.2 (y p.1) ⊞₂ S.A.primeDef_126 p.2 (y' p.1)))).pow 2) |>.sqrt
  rw [show 2 * norm_integral_eq_of_measurable_lem x ^ 2 + 2 * norm_integral_eq_of_measurable_lem z ^ 2 - norm_integral_eq_of_measurable_lem (x ⊞ z) ^ 2 = dist x z ^ 2 by
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.prop_fld_1570, ConvexMeasureNs1358.integral_eq_lem_174]; ring,
    Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg (S.lam p.1)))]
  simp only [div_pow, CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.convex_measure_le_lem_3988]
  ring_nf
theorem PolynomialRingsNs6.tendsto_eq_lem_554 (h : S.PolynomialRingsNs6 x w) (h' : S.PolynomialRingsNs6 z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.primeDef_32 (𝓝 (dist x z)) := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  refine tendsto_eq_of_prime_lem (hn.add hn') (fun p => ?_) (CoreArithmeticNs42.tendsto_eq_lem_566 hy hy')
  beta_reduce
  rw [← Real.dist_eq]
  exact dist_dist_dist_le _ _ _ _
theorem PolynomialRingsNs6.tendsto_eq_lem_524 (h : S.PolynomialRingsNs6 x w) :
    Tendsto (fun p => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) / S.lam p.1) R.primeDef_32 (𝓝 (norm_integral_eq_of_measurable_lem x)) := by
  obtain ⟨y, hy, hn⟩ := h
  refine tendsto_eq_of_prime_lem hn (fun p => ?_) (artin_galois_le_lem_2544 hy)
  beta_reduce
  exact abs_dist_sub_le _ _ _
theorem PolynomialRingsNs6.tendsto_eq_lem_540 (h : S.PolynomialRingsNs6 x w) (h' : S.PolynomialRingsNs6 z w') :
    Tendsto (fun p => CoreArithmeticNs3666.tensorLiouvilleDef_126 (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.primeDef_32 (𝓝 (tensorLiouvilleDef_126 x z)) := by
  have lim := ((h.tendsto_eq_lem_524.pow 2).add (h'.tendsto_eq_lem_524.pow 2)).sub
    ((h.tendsto_eq_lem_554 h').pow 2) |>.div_const 2
  rw [← ConvexMeasureNs1358.integral_eq_lem_164] at lim
  refine lim.congr fun p => ?_
  simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126, div_pow]
  ring
theorem PolynomialRingsNs6.convex_measure_mem_lem_14 (h : S.PolynomialRingsNs6 x w) (h' : S.PolynomialRingsNs6 z w) : x = z := by
  have lim := h.tendsto_eq_lem_554 h'
  simp only [dist_self, zero_div] at lim
  exact dist_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds lim).symm
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
