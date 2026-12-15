module
public import Proofs.ConvexMeasure.HeightsNormIffPart2
import Proofs.WittSubspace.PlacedTensorLiouvilleMvpolyPolyEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogSumLePart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
theorem sum_le_lem_1066 {ι : Type} [Fintype ι] (𝔭 : ι → CoreArithmeticNs226) (p : ∀ a, (S.norm_iff_lem (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).ConvexMeasureSitesNs2 R) (hd : Pairwise fun a a' => (𝔭 a).ArtinGaloisNs2326 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.norm_iff_lem _).convexMeasureDef_398 x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.norm_iff_lem _).convexMeasureDef_398 z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.norm_iff_lem _).convexMeasureDef_398 (x ⊞ z) (p a) := by
  have key := sum_le_lem_876 h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at key
  linarith

theorem prod_le_of_prime_lem (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (CoreArithmeticNs226.fin fun i => ∏ P ∈ Ps i, P).ConvexMeasureSitesNs2 R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.norm_iff_lem (.fin P)).ν x) ((S.norm_iff_lem (.fin P)).ν y) ≤ e) :
    dist ((S.norm_iff_lem (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.norm_iff_lem (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, h_val_hyp_196, hle⟩ := S.core_arithmetic_eventually_lem_22 h (fun i => prime_coprime_prod_mem_lem_2 (hP i)) x y
  refine hle.trans (he P ?_)
  filter_upwards [h_val_hyp_196] with i hi
  rwa [Nat.primeFactors_prod (hP i)] at hi

private theorem tendsto_eventually_lem_32 {v : ℕ → ℕ} (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v)) {x z x' z' : S.X} {y w y' w' : ℕ → S.A.M.F}
    (hy : S.CoreArithmeticNs42 y x.1) (hw : S.CoreArithmeticNs42 w z.1) (hy' : S.CoreArithmeticNs42 y' x'.1) (hw' : S.CoreArithmeticNs42 w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((CoreArithmeticNs226.fin v).depth R * (dist x x' * norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.wittSubspaceDef_534 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.wittSubspaceDef_534 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  have diff_on_diff_exists_lem_8 : Tendsto (fun i => Real.log (v i) / R.J i) (R.U : Filter ℕ) (𝓝 ((CoreArithmeticNs226.fin v).depth R)) :=
    core_arithmetic_eq_lem_15176.tendsto_log_le_lem_10.1
  refine ⟨_, diff_on_diff_exists_lem_8.mul (((CoreArithmeticNs42.tendsto_eq_lem_296 hy hy').mul (CoreArithmeticNs42.tendsto_eq_lem_494 hw)).add
    ((CoreArithmeticNs42.tendsto_eq_lem_494 hy').mul (CoreArithmeticNs42.tendsto_eq_lem_296 hw hw'))), ?_⟩
  filter_upwards [S.tendsto_log_eventually_lem_8] with i hi
  have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hi.1]
  have matrix_eq_zero_lem_168 : R.J i ≠ 0 := by linarith [hi.2]
  have h := S.A.log_abs_le_lem_32 (v i) (y i) (y' i) (w i) (w' i)
  rw [Int.cast_natCast, Nat.abs_cast] at h
  rw [← sub_div, div_le_iff₀ (mul_pos (pow_pos (by linarith [hi.1]) 2) (by linarith [hi.2]))]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem tendsto_eq_lem_308 {v : ℕ → ℕ} (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v)) {x z : S.X} {y y'} (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' z.1) :
    Tendsto (fun i => S.A.wittSubspaceDef_534 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.convexMeasureDef_136 v x z)) := by
  have hr := S.prime_eq_lem_232 x
  have hr' := S.prime_eq_lem_232 z
  have h0 : S.CoreArithmeticNs42 (fun _ => 0) (0 : S.X).1 := S.combinatorics_graph_eventually_lem_28
  obtain ⟨f₁, t₁, b₁⟩ := tendsto_eventually_lem_32 S core_arithmetic_eq_lem_15176 hr hr' h0 h0
  obtain ⟨f₂, t₂, b₂⟩ := tendsto_eventually_lem_32 S core_arithmetic_eq_lem_15176 h0 h0 hr hr'
  obtain ⟨C₁, hC₁⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₁ i ≤ C :=
    ⟨_, (t₁.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₂ i ≤ C :=
    ⟨_, (t₂.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  have hlim : Tendsto (fun i => S.A.wittSubspaceDef_534 (v i) (S.rep x i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.convexMeasureDef_136 v x z)) := by
    refine ConvexMeasureNs2052.tendsto_prop_of_abs_lem (C := max C₁ C₂) ?_
    filter_upwards [b₁, b₂, hC₁, hC₂] with i h1 h2 h3 h4
    simp only [MatrixLinearNs110.log_abs_eq_zero_lem_2, zero_div, sub_zero, zero_sub] at h1 h2
    exact abs_le.2 ⟨by linarith [le_max_right C₁ C₂], by linarith [le_max_left C₁ C₂]⟩
  obtain ⟨f₃, t₃, b₃⟩ := tendsto_eventually_lem_32 S core_arithmetic_eq_lem_15176 h h' hr hr'
  obtain ⟨f₄, t₄, b₄⟩ := tendsto_eventually_lem_32 S core_arithmetic_eq_lem_15176 hr hr' h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at t₃ t₄
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hlim.sub t₄)
    (by simpa only [add_zero] using hlim.add t₃) ?_ ?_
  · filter_upwards [b₄] with i hi
    linarith
  · filter_upwards [b₃] with i hi
    linarith

theorem witt_subspace_le_lem_216 (v) (y z y' z' : S.X) (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v)) : S.convexMeasureDef_136 v y z - S.convexMeasureDef_136 v y' z' ≤
    (CoreArithmeticNs226.fin v).depth R * (dist y y' * norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem y' * dist z z') := by
  obtain ⟨f, hf, hb⟩ := tendsto_eventually_lem_32 S core_arithmetic_eq_lem_15176 (S.prime_eq_lem_232 y) (S.prime_eq_lem_232 z) (S.prime_eq_lem_232 y') (S.prime_eq_lem_232 z')
  exact le_of_tendsto_of_tendsto ((S.tendsto_eq_lem_308 core_arithmetic_eq_lem_15176 (S.prime_eq_lem_232 y) (S.prime_eq_lem_232 z)).sub
    (S.tendsto_eq_lem_308 core_arithmetic_eq_lem_15176 (S.prime_eq_lem_232 y') (S.prime_eq_lem_232 z'))) hf hb

theorem witt_subspace_eq_lem_526 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R)
    (hd : (CoreArithmeticNs226.fin v').depth R = 0) (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.convexMeasureDef_136 v y z = (CoreArithmeticNs226.fin u).depth R * (S.norm_iff_lem _).convexMeasureDef_398 y ((S.norm_iff_lem (.fin u)).ν ((r : ℝ≥0) • z)) := by
  have h_step_hyp_59334 := S.prime_eq_lem_232 y
  have hu2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := hu.1
  obtain ⟨w, hw, -, h_step_hyp_47996, -⟩ := CoreArithmeticNs42.smul (S.prime_eq_lem_232 z) (r : ℝ≥0)
  have hL := S.convex_measure_eq_lem_6150 hu
  obtain ⟨supp_coeff_le_of_mvpoly_poly_lem_80, hν⟩ := hL.prop_fld_658 ((r : ℝ≥0) • z) w hw
  have h_eq_hyp_3518 := hL.tendsto_eq_fld_4 y (S.rep y) _ h_step_hyp_59334 supp_coeff_le_of_mvpoly_poly_lem_80
  rw [← hν] at h_eq_hyp_3518
  have h_eq_hyp_1620 := S.tendsto_eq_of_log_lem_2 hu (f := fun i => S.A.wittSubspaceDef_534 (u i) (S.rep y i) (w i)) (h_eq_hyp_3518.congr' (by
    filter_upwards [hu2] with i hi
    have coeff_ne_zero_of_val_lem : ((u i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show u i ≠ 0 by omega)
    rw [MatrixLinearNs110.sum_mem_of_prime_lem_6 coeff_ne_zero_of_val_lem _ _ (coreArithmeticDef_100 (u i)) fun ℓ hℓ =>
      prime_iff_lem.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, by omega⟩)]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [MatrixLinearNs110.padicValLogPrimeDef, padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2]))
  have t₁ : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := core_arithmetic_eq_lem_15176.tendsto_log_le_lem_10.1
    rwa [show R.matrix_linear_le_lem_4 (fun i => Real.log (v' i : ℝ)) = 0 from hd] at this
  have t₂ : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((CoreArithmeticNs226.fin u).depth R)) :=
    hu.tendsto_log_eq_lem_6
  have mkPlacedTensor := CoreArithmeticNs42.tendsto_eq_lem_494 h_step_hyp_59334
  have MatrixLinearSizeNs := CoreArithmeticNs42.tendsto_eq_lem_494 (S.prime_eq_lem_232 z)
  have mvpolyPolyIdealDef_142 : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun i => div_le_div_of_nonneg_right (h_step_hyp_47996 i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendsto_eventually_lem_24)
  have hb := (t₁.mul (mkPlacedTensor.mul MatrixLinearSizeNs)).add (t₂.mul (mkPlacedTensor.mul mvpolyPolyIdealDef_142))
  rw [zero_mul, mul_zero, mul_zero, add_zero] at hb
  have hdiff : Tendsto (fun i => S.A.wittSubspaceDef_534 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
      S.A.wittSubspaceDef_534 (u i) (S.rep y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hu2, h0, S.tendsto_log_eventually_lem_8] with i hi abs_sum_le_lem_246 hs
    have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have matrix_eq_zero_lem_168 : R.J i ≠ 0 := by linarith [hs.2]
    have hpos : (0 : ℝ) < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (by positivity) (by linarith [hs.2])
    have key := S.A.log_abs_le_lem_52 (v' := v' i) (u := u i) (by exact_mod_cast abs_sum_le_lem_246)
      (by exact_mod_cast (show u i ≠ 0 by omega)) r (S.rep y i) (S.rep z i) (w i)
    rw [Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at key
    rw [e i, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    push_cast
    refine key.trans (le_of_eq ?_)
    field_simp
  have hsum := h_eq_hyp_1620.add hdiff
  rw [add_zero] at hsum
  exact (hsum.congr fun i => by ring).limUnder_eq

theorem witt_subspace_eq_zero_lem_106 (v) (y z : S.X) (hd : (CoreArithmeticNs226.fin v).depth R = 0) (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v)) : S.convexMeasureDef_136 v y z = 0 := by
  have h0 : S.convexMeasureDef_136 v 0 z = 0 := tendsto_nhds_unique (S.tendsto_eq_lem_308 core_arithmetic_eq_lem_15176 (x := 0) S.combinatorics_graph_eventually_lem_28 (S.prime_eq_lem_232 z))
    (by simpa only [MatrixLinearNs110.log_abs_eq_zero_lem_2, zero_div] using tendsto_const_nhds)
  have h1 := S.witt_subspace_le_lem_216 v y z 0 z core_arithmetic_eq_lem_15176
  have h2 := S.witt_subspace_le_lem_216 v 0 z y z core_arithmetic_eq_lem_15176
  rw [hd, zero_mul] at h1 h2
  linarith

private theorem log_eventually_lem_10 :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 2 ≤ u₀ R i ∧
      R.J i ≤ Real.log (u₀ R i) ∧ Real.log (u₀ R i) ≤ R.J i + 1 := by
  filter_upwards [R.hU (R.matrix_eq_zero_lem_168.eventually_ge_atTop 1)] with i hi
  have hle : Real.exp (R.J i) ≤ (u₀ R i : ℝ) := Nat.le_ceil _
  have hlt : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h1 := Real.add_one_le_exp (R.J i)
  have h2 : Real.exp (R.J i) + 1 ≤ Real.exp (R.J i + 1) := by
    rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨hi, by exact_mod_cast (show (2 : ℝ) ≤ u₀ R i by linarith), ?_, ?_⟩
  · simpa using Real.log_le_log (Real.exp_pos _) hle
  · simpa using Real.log_le_log (by linarith) (hlt.le.trans h2)

theorem witt_subspace_eq_lem_2346 : (CoreArithmeticNs226.inf (u₀ R)).ConvexMeasureSitesNs2 R ∧ (CoreArithmeticNs226.inf (u₀ R)).depth R = 1 := by
  have matrix_eq_zero_lem_168 : Tendsto (fun i => (R.J i)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp R.matrix_eq_zero_lem_168).mono_left R.hU
  have h_eq_hyp_5212 : (CoreArithmeticNs226.inf (u₀ R)).depth R = 1 := by
    refine ConvexMeasureNs2052.artin_galois_eventually_lem_6 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using matrix_eq_zero_lem_168.const_add (1 : ℝ)) ?_ ?_) <;>
      filter_upwards [log_eventually_lem_10] with i hi <;> simp only [CoreArithmeticNs226.u]
    · rw [le_div_iff₀ (by linarith [hi.1])]; linarith [hi.2.2.1]
    · rw [div_le_iff₀ (by linarith [hi.1]), add_mul, one_mul, inv_mul_cancel₀ (by linarith [hi.1])]
      linarith [hi.2.2.2]
  refine ⟨⟨?_, ⟨2, ?_⟩, fun _ _ => by rw [h_eq_hyp_5212]; exact one_pos⟩, h_eq_hyp_5212⟩ <;>
    filter_upwards [log_eventually_lem_10] with i hi
  · exact hi.2.1
  · have hpos : (0 : ℝ) < u₀ R i := Nat.cast_pos.2 (by omega)
    have := (Real.log_le_iff_le_exp hpos).1 (show Real.log (u₀ R i) ≤ 2 * R.J i by linarith)
    simpa [CoreArithmeticNs226.u] using this

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 c))
include hac hc

private theorem tendsto_log_le_lem_12 :
    Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 fun i => Real.log (c i / a i))) ∧
      0 ≤ R.matrix_linear_le_lem_4 fun i => Real.log (c i / a i) := by
  obtain ⟨C, hC⟩ := hc
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧ Real.log (c i / a i) / R.J i ≤ C := by
    filter_upwards [hC, R.hU (R.matrix_eq_zero_lem_168.eventually_gt_atTop 0)] with i hi matrix_eq_zero_lem_168
    have ha : (1 : ℝ) ≤ a i := by exact_mod_cast (hac i).1
    have h_le_hyp_14182 : (a i : ℝ) ≤ c i := by exact_mod_cast (hac i).2
    have hc1 : (0 : ℝ) < c i := by linarith
    refine ⟨div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).2 h_le_hyp_14182)) matrix_eq_zero_lem_168.le, (div_le_iff₀ matrix_eq_zero_lem_168).2 ?_⟩
    calc Real.log (c i / a i) ≤ Real.log (c i) := Real.log_le_log (by positivity) (div_le_self hc1.le ha)
      _ ≤ C * R.J i := (Real.log_le_log hc1 (by simpa using hi)).trans_eq (Real.log_exp _)
  have ht := ConvexMeasureNs2052.tendsto_prop_of_abs_lem (supp_coeff_le_of_mvpoly_poly_lem_80.mono fun i hi => abs_le.2 ⟨by linarith [hi.1], hi.2⟩)
  exact ⟨ht, ge_of_tendsto ht (supp_coeff_le_of_mvpoly_poly_lem_80.mono fun i hi => hi.1)⟩

omit hc in
private theorem tendsto_eq_of_log_lem {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) {ξ : ℝ≥0}
    (hlim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (ξ * (CoreArithmeticNs226.inf u).depth R)))
    {x z : S.X} {w w' : ℕ → S.A.M.F} {ρ ρ' : ℕ → ℕ} {C : ℝ} (hw : S.CoreArithmeticNs42 w x.1) (hw' : S.CoreArithmeticNs42 w' z.1)
    (val_fld_5684 : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (w i) (ρ i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i) :
    Tendsto (fun i => S.d.logAbsSumDef_2 (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((CoreArithmeticNs226.inf u).depth R * (S.norm_iff_lem (.inf u)).convexMeasureDef_398 x ((S.norm_iff_lem (.inf u)).ν (ξ • z)))) := by
  have hpos : 0 < (CoreArithmeticNs226.inf u).depth R := hu.2.2 u rfl
  have h_eq_hyp_4880 : Tendsto (fun i => Real.log |(((c i : ℚ) / a i : ℚ) : ℝ)| / Real.log (u i))
      (R.U : Filter ℕ) (𝓝 (ξ : ℝ)) := by
    have := hlim.div hu.tendsto_log_eq_lem_6 hpos.ne'
    rw [mul_div_cancel_right₀ _ hpos.ne'] at this
    refine this.congr' ?_
    filter_upwards [R.hU (R.matrix_eq_zero_lem_168.eventually_gt_atTop 0)] with i matrix_eq_zero_lem_168
    have hq : |(((c i : ℚ) / a i : ℚ) : ℝ)| = (c i : ℝ) / a i := by
      push_cast; exact abs_of_nonneg (by positivity)
    simp only [Pi.div_apply, hq, div_div_div_cancel_right₀ matrix_eq_zero_lem_168.ne']
    rfl
  have matrix_linear_le_lem_796 : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (w i) (ρ i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i ∧ 1 ≤ |((c i : ℚ) / a i)| := by
    filter_upwards [val_fld_5684] with i h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ((one_le_div (by exact_mod_cast (hac i).1)).2
      (by exact_mod_cast (hac i).2)).trans (le_abs_self _)⟩
  refine S.tendsto_eq_of_log_lem_2 hu (f := fun i => S.d.logAbsSumDef_2 (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i))
    (((S.abs_eq_lem_1398 hu).logAbsSumDef_2 x z w w' ρ ρ' C (fun i => (c i : ℚ) / a i) ξ hw hw' matrix_linear_le_lem_796 h_eq_hyp_4880).congr fun i => ?_)
  show _ / _ = _ / _
  rw [mul_comm]
  rfl

theorem tendsto_eq_lem_396 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logAbsSumDef_2 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.logDef_82 a c x z)) := by
  obtain ⟨-, hs0⟩ := tendsto_log_le_lem_12 hac hc
  obtain ⟨h_ne_zero_hyp_810, hd₀⟩ := witt_subspace_eq_lem_2346 (R := R)
  have := tendsto_eq_of_log_lem S hac h_ne_zero_hyp_810 (ξ := (R.matrix_linear_le_lem_4 fun i => Real.log (c i / a i)).toNNReal)
    (by rw [hd₀, mul_one, Real.coe_toNNReal _ hs0]; exact (tendsto_log_le_lem_12 hac hc).1) h h' hρ
  rwa [hd₀, one_mul] at this

theorem witt_subspace_eq_of_log_lem (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R)
    (hξ : R.matrix_linear_le_lem_4 (fun i => Real.log (c i / a i)) = ξ * (CoreArithmeticNs226.inf u).depth R) :
    S.logDef_82 a c y z = (CoreArithmeticNs226.inf u).depth R * (S.norm_iff_lem _).convexMeasureDef_398 y ((S.norm_iff_lem (.inf u)).ν (ξ • z)) := by
  obtain ⟨hs, hs0⟩ := tendsto_log_le_lem_12 hac hc
  obtain ⟨h_ne_zero_hyp_810, hd₀⟩ := witt_subspace_eq_lem_2346 (R := R)
  set s := R.matrix_linear_le_lem_4 fun i => Real.log (c i / a i)
  have h_step_hyp_26082 (A : ℝ≥0) : (S.norm_iff_lem (.inf (u₀ R))).convexMeasureDef_398 (S.convex_measure_le_lem_8 A y)
      ((S.norm_iff_lem (.inf (u₀ R))).ν (s.toNNReal • S.convex_measure_le_lem_8 A z)) =
      (CoreArithmeticNs226.inf u).depth R * (S.norm_iff_lem (.inf u)).convexMeasureDef_398 (S.convex_measure_le_lem_8 A y) ((S.norm_iff_lem (.inf u)).ν (ξ • S.convex_measure_le_lem_8 A z)) := by
    obtain ⟨w, hw, -, hwl⟩ := core_arithmetic_exists_lem_296 (core_arithmetic_eq_zero_lem_720 A y) (Nat.le_ceil (2 * A))
    obtain ⟨w', hw', -, h_step_hyp_50044⟩ := core_arithmetic_exists_lem_296 (core_arithmetic_eq_zero_lem_720 A z) (Nat.le_ceil (2 * A))
    have val_fld_5684 : ∀ᶠ i in (R.U : Filter ℕ),
        ConvexMeasureNs2026.ConvexMeasureNs836 (w i) (⌈2 * A⌉₊ * S.lam i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (w' i) (⌈2 * A⌉₊ * S.lam i) ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i :=
      Eventually.of_forall fun i => ⟨hwl i, h_step_hyp_50044 i, by push_cast; rfl, by push_cast; rfl⟩
    have := tendsto_nhds_unique
      (tendsto_eq_of_log_lem S hac h_ne_zero_hyp_810 (by rwa [hd₀, mul_one, Real.coe_toNNReal _ hs0]) hw hw' val_fld_5684)
      (tendsto_eq_of_log_lem S hac hu (by rwa [← hξ]) hw hw' val_fld_5684)
    rwa [hd₀, one_mul] at this
  have hl := (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h_ne_zero_hyp_810).tendsto_eq_lem_62 s.toNNReal y z
  simp only [h_step_hyp_26082] at hl
  exact tendsto_nhds_unique hl (((S.witt_subspace_eq_of_mvpoly_poly_lem_350 hu).tendsto_eq_lem_62 ξ y z).const_mul _)
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
