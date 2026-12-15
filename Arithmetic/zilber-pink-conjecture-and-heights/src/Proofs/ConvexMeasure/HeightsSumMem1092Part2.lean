module

public import Proofs.ConvexMeasure.FilteredRingGradingConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureOrderNs4OrderSumMem1660
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2
import Proofs.TensorLiouville.CoreArithmeticNs3422CoreArithmeticLe
import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogSumLePart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs2062

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.MatrixLinearNs1734}

theorem sum_mem_lem_1092 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (h' : ConvexMeasureNs2026.ConvexMeasureNs836 y' ρ')
    (hc : IsConvexMeasureLePred70 y y') (φ : S.A.M.Sub Unit → ℝ) :
    ConvexMeasureNs2026.ConvexMeasureNs836 (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂
        y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i)
          := by
  exact ⟨h.box h', ConvexMeasureOrderNs4.sum_mem_lem_1338 h h' hc φ⟩

theorem CoreArithmeticNs42.convex_measure_eq_lem_2462 (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), IsConvexMeasureLePred70 (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y +
        S.ht y' := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  obtain ⟨ρ', h_le_hyp_10960, -⟩ := h'.1.range
  refine tensor_liouville_eq_lem_350 (((ConvexMeasureNs1540.tendsto_le_lem_56 h.1).1.add (ConvexMeasureNs1540.tendsto_le_lem_56 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [ConvexMeasureOrderNs4.convex_measure_le_lem_1824 S.d (h.1.fin i) (h'.1.fin i) (hρ i) (h_le_hyp_10960 i) hi, add_div]

private theorem CoreArithmeticNs42.convex_measure_exists_lem_492 (h : S.CoreArithmeticNs42 y x.1) (a : ℕ) : ∃ w, S.CoreArithmeticNs42 w (S.convex_measure_le_lem_8 a x).1 ∧
    (∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (w i) (2 * a * S.lam i)) ∧ ∀ i, ConvexMeasureOrderNs4.ConvexMeasureClassesNs2 (w i) (y i) := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  choose w IsProdLePred14 hD hd hI hs using fun i =>
    ConvexMeasureOrderNs4.convex_measure_exists_lem_492 S.d (h.1.fin i) (hρ i) ((a : ℝ≥0) * S.lam i)
  have hI' : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (w i) (2 * a * S.lam i) := fun i => by
    simpa [mul_assoc, ← Nat.cast_mul] using hI i
  obtain ⟨y', hy', -, hdist, -⟩ := CoreArithmeticNs42.convex_measure_le_lem_8 (S := S) h (a : ℝ≥0)
  have h5 : ∀ i, dist (y' i) (w i) ≤ 5 := fun i => by
    linarith [(dist_triangle_right _ _ _).trans (add_le_add (hdist i) (hd i))]
  have hm : PlacedTensorLiouville.mass_2 (S.A.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.card_lt_lem_30, S.A.mass]; simp
  have h_eq_hyp_8354 : ∀ i, |(w i).integrable_integral_eq_of_tendsto_lem - (y' i).integrable_integral_eq_of_tendsto_lem| ≤ 5 := fun i => abs_le_of_sq_le_sq (by
    nlinarith [FilteredRingGrading.convex_measure_le_lem_2794 hm (w i) (y' i), dist_comm (w i) (y' i), h5 i,
      dist_nonneg (x := w i) (y := y' i)]) (by norm_num)
  have adm : S.ConvexMeasureNs1540 w :=
    { fin := IsProdLePred14
      range := ⟨fun i => 2 * a * S.lam i, hI',
        ((CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S).const_mul_left (2 * a : ℝ)).congr_left
          fun i => by push_cast; ring⟩
      mean := CoreArithmeticNs1618.core_arithmetic_eq_of_tendsto_lem_4 S (by simpa [sub_div] using
                                                 (CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S (.of_forall h_eq_hyp_8354)).add hy'.1.mean.tendsto_div_nhds_zero)
      height := (Asymptotics.isBigO_of_le _ fun i => by
        simpa [abs_of_nonneg, S.d.convex_measure_eq_zero_lem_348, IsProdLePred14 i, h.1.fin i] using hD i).trans h.1.height }
  exact ⟨w, CoreArithmeticNs42.tensor_liouville_prop_lem_4 hy' adm (CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S
    (.of_forall fun i => by rw [abs_of_nonneg dist_nonneg]; exact h5 i)), hI', hs⟩

private theorem tendsto_log_eq_lem_38 {w : ℕ → S.A.M.F} (h : S.CoreArithmeticNs42 y x.1) (hw : S.CoreArithmeticNs42 w z.1) {ρ r : ℕ →
    ℕ} {c : ℕ}
    (int : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i)) (convex_measure_eq_lem_2568 : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (w i) (r i)) (hρ : ∀ i, ρ i ≤ c *
        S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.logAbsSumDef_2 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log
        (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.convexMeasureDef_440 x z)) := by
  have key := (S.abs_eq_lem_1398 witt_subspace_eq_lem_2346.1).logAbsSumDef_2 x z y w ρ r c (fun i => (u₀ R i : ℚ)) 1 h hw
    (.of_forall fun i => ⟨int i, convex_measure_eq_lem_2568 i, by exact_mod_cast hρ i, by exact_mod_cast hr i, by
      rw [Nat.abs_cast]
      exact_mod_cast (Nat.one_le_ceil_iff.mpr (Real.exp_pos _) : 1 ≤ u₀ R i)⟩)
          (tendsto_const_nhds.congr' ?_)
  · simpa [convexMeasureDef_440] using key
  filter_upwards [CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i matrix_eq_zero_lem_168
  simp [div_self (Real.log_pos (show (1 : ℝ) < u₀ R i from
    (Real.one_lt_exp_iff.mpr (by linarith)).trans_le (Nat.le_ceil _))).ne']

private theorem convex_measure_eq_lem_2620 (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), IsConvexMeasureLePred70 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.convexMeasureDef_440 (S.convex_measure_le_lem_8 a x ⊞ S.convex_measure_le_lem_8 a x') (S.convex_measure_le_lem_8 a z) =
      S.convexMeasureDef_440 (S.convex_measure_le_lem_8 a x) (S.convex_measure_le_lem_8 a z) + S.convexMeasureDef_440 (S.convex_measure_le_lem_8 a x') (S.convex_measure_le_lem_8 a z) := by
  obtain ⟨w, hw, IsSumEqZeroPred24, matrix_linear_eq_lem_2540⟩ := CoreArithmeticNs42.convex_measure_exists_lem_492 h a
  obtain ⟨w', hw', h_step_hyp_53370, h_le_hyp_3968⟩ := CoreArithmeticNs42.convex_measure_exists_lem_492 h' a
  obtain ⟨v, core_arithmetic_eq_lem_15176, core_arithmetic_iff_lem_206, -⟩ := CoreArithmeticNs42.convex_measure_exists_lem_492 (S.prime_eq_lem_232 z) a
  have t := fun i => le_refl (2 * a * S.lam i)
  refine tendsto_nhds_unique (tendsto_log_eq_lem_38 (hw.box hw').1 core_arithmetic_eq_lem_15176 (fun i => (IsSumEqZeroPred24 i).box (h_step_hyp_53370 i)) core_arithmetic_iff_lem_206
    (c := 4 * a) (by intro; ring_nf; rfl) (by intro; nlinarith))
    (((tendsto_log_eq_lem_38 hw core_arithmetic_eq_lem_15176 IsSumEqZeroPred24 core_arithmetic_iff_lem_206 t t).add (tendsto_log_eq_lem_38 hw' core_arithmetic_eq_lem_15176 h_step_hyp_53370 core_arithmetic_iff_lem_206 t t)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [ConvexMeasureOrderNs4.convex_measure_eq_lem_6352 S.d (IsSumEqZeroPred24 i) (h_step_hyp_53370 i) ((matrix_linear_eq_lem_2540 i).abs_eq_lem_1500 (h_le_hyp_3968 i) hi), add_div]

theorem CoreArithmeticNs42.convex_measure_eq_lem_1404 (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), IsConvexMeasureLePred70 (y i) (y' i)) (z : S.X) : S.convexMeasureDef_440 (x ⊞ x') z = S.convexMeasureDef_440 x z +
        S.convexMeasureDef_440 x' z := by
  have hl := S.witt_subspace_eq_of_mvpoly_poly_lem_350 (witt_subspace_eq_lem_2346 (R := R)).1
  have prod_eq_of_matrix_sum_lem : ∀ u : S.X, Tendsto (fun a : ℕ => S.convex_measure_le_lem_8 a u) atTop (𝓝 u) :=
    fun u => (S.tendsto_eq_lem_298 u).comp tendsto_natCast_atTop_atTop
  have MatrixLinearSizeNs := (hl.cont_tendsto_eq_lem.tendsto z).comp (prod_eq_of_matrix_sum_lem z)
  have L := hl.tendsto_eq_lem_414 ((ConvexMeasureNs1358.convex_measure_le_of_cont_lem_2.tendsto _).comp ((prod_eq_of_matrix_sum_lem x).prodMk_nhds (prod_eq_of_matrix_sum_lem x'))) MatrixLinearSizeNs
  exact tendsto_nhds_unique L (((hl.tendsto_eq_lem_414 (prod_eq_of_matrix_sum_lem x) MatrixLinearSizeNs).add (hl.tendsto_eq_lem_414 (prod_eq_of_matrix_sum_lem x') MatrixLinearSizeNs)).congr
    fun a => (convex_measure_eq_lem_2620 h h' hc z a).symm)

private theorem log_prime_prop_of_sum_lem_2 (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ U U' :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

private theorem tendsto_log_prime_eventually_lem : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i := by
  filter_upwards [R.hU (S.tendsto_eventually_lem_44.eventually_ge_atTop 1), R.hU (R.matrix_eq_zero_lem_168.eventually_ge_atTop 1)]
    with i h₁ h₂
  have : (1 : ℝ) ≤ S.lam i := by exact_mod_cast h₁
  nlinarith

theorem WittSubspaceNs282.tendsto_log_prime_eq_lem (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter
        ℕ)
    (𝓝 (S.logPrimeSumDef T T')) := by
  have e := ((h.abs_eq_lem_14 h').tendsto_eq_lem_156.add (h.convex_measure_prop_lem_8 h').tendsto_eq_lem_156).sub (h.tendsto_eq_lem_156.add h'.tendsto_eq_lem_156)
  refine tendsto_eq_lem_214 _ (C := S.matrix_linear_le_lem_12 (T ⊔ T') + S.matrix_linear_le_lem_12 (T ⊓ T') - (S.matrix_linear_le_lem_12 T + S.matrix_linear_le_lem_12 T') + 5) ?_
  filter_upwards [e.eventually (gt_mem_nhds (lt_add_one _)), S.tendsto_log_prime_eventually_lem] with i hi h1
  have hp : (0 : ℝ) < S.lam i * R.J i := by linarith
  have hs := S.d.matrix_card_le_lem_2 (h.word i) (h'.word i)
  simp only [Pi.sup_apply, Pi.inf_apply, Fintype.card_unit, ← add_div, ← sub_div,
    div_lt_iff₀ hp] at hi hs
  rw [abs_of_nonneg (div_nonneg (log_prime_prop_of_sum_lem_2 _ _) hp.le), div_le_iff₀ hp]
  push_cast at hs
  linarith

theorem WittSubspaceNs282.convex_measure_le_lem_1680 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : 0 ≤ S.logPrimeSumDef T T' :=
  ge_of_tendsto (h.tendsto_log_prime_eq_lem h') (S.tendsto_log_prime_eventually_lem.mono fun _ hi =>
    div_nonneg (log_prime_prop_of_sum_lem_2 _ _) (by linarith))

private theorem WittSubspaceNs282.tendsto_eq_lem_104 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') :
    Tendsto (fun i => S.d.logPrimeSumDef_4 (S.convexMeasureDef_852 T i) (S.convexMeasureDef_852 T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U :
        Filter ℕ)
      (𝓝 (S.matrix_linear_le_lem_12 (T ⊔ T') + S.matrix_linear_le_lem_12 (T ⊓ T') - S.matrix_linear_le_lem_12 T - S.matrix_linear_le_lem_12 T' - S.logPrimeSumDef T T')) := by
  refine Tendsto.congr' ?_ (((((h.abs_eq_lem_14 h').tendsto_eq_lem_156.add (h.convex_measure_prop_lem_8 h').tendsto_eq_lem_156).sub
    h.tendsto_eq_lem_156).sub h'.tendsto_eq_lem_156).sub (h.tendsto_log_prime_eq_lem h'))
  filter_upwards [tendsto_log_prime_eventually_lem (S := S)] with i hi
  rw [convexMeasureDef_852, convexMeasureDef_852, ConvexMeasureOrderNs4.log_prime_sum_eq_lem_6 S.d (h.word i) (h'.word i)]
  simp only [Pi.sup_apply, Pi.inf_apply, NNReal.coe_natCast]
  field_simp

private theorem convex_measure_le_lem_1386 (le : T' ≤ T) (i : ℕ) : IsConvexMeasureLePred70 (S.convexMeasureDef_852 T i) (S.convexMeasureDef_852 T' i) :=
  ((ConvexMeasureOrderNs4.convex_measure_le_lem_2244 _ _).convex_measure_eq_lem_126 _).abs_eq_lem_1500 ((ConvexMeasureOrderNs4.convex_measure_le_lem_2244 _ _).convex_measure_eq_lem_126 _)
    (ConvexMeasureOrderNs4.sum_lt_lem_162 (le i))

theorem WittSubspaceNs282.convex_measure_le_lem_3336 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') (z : S.X) :
    S.ArtinGaloisNs2456 z T + S.ArtinGaloisNs2456 z T' + S.logPrimeSumDef T T' ≤ S.ArtinGaloisNs2456 z (T ⊔ T') + S.ArtinGaloisNs2456 z (T ⊓ T') := by
  have key := core_arithmetic_prop_of_tendsto_lem_20 (S := S) (c := 1) (witt_subspace_eq_lem_2346 (R := R)).1 rfl (S.matrixLinearDef_14.ν (P₀ R) z)
    h.convex_measure_eq_lem_4712 h'.convex_measure_eq_lem_4712 (by simpa using convex_measure_eq_lem_1978 T) (by simpa using convex_measure_eq_lem_1978 T')
    (.of_forall fun _ => le_rfl) (h.tendsto_eq_lem_104 h')
  have := (h.abs_eq_lem_14 h').convex_measure_eq_lem_4712.convex_measure_eq_lem_1404 (h.convex_measure_prop_lem_8 h').convex_measure_eq_lem_4712 (.of_forall (convex_measure_le_lem_1386 inf_le_sup)) z
  rw [(witt_subspace_eq_lem_2346 (R := R)).2, one_mul] at key
  rw [← h.convex_measure_eq_lem_6016 h'] at this
  change S.convexMeasureDef_440 _ z + S.convexMeasureDef_440 _ z - S.convexMeasureDef_440 _ z ≤ _ at key
  simp only [ArtinGaloisNs2456]
  linarith

theorem tensorLiouvilleDef_6 (S : ConvexMeasureNs30 R) : S.matrixLinearDef_14.CoreArithmeticNs3364 := by
  intro u u' ξ val_fld_48 x z hu hu' e
  set t : ℝ := ξ * (CoreArithmeticNs226.inf u).depth R
  have t0 : 0 ≤ t := mul_nonneg ξ.2 (hu.2.2 u rfl).le
  set c : ℕ → ℕ := fun i => ⌈Real.exp (t * R.J i)⌉₊
  have hac : ∀ i, 0 < 1 ∧ 1 ≤ c i := fun i => ⟨one_pos, Nat.one_le_ceil_iff.2 (Real.exp_pos _)⟩
  have b : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ t * R.J i ≤ Real.log (c i) ∧
      Real.log (c i) ≤ t * R.J i + Real.log 2 := (CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R).mono fun i h => by
    have := Real.one_le_exp (mul_nonneg t0 (by linarith) : 0 ≤ t * R.J i)
    have : (c i : ℝ) < Real.exp (t * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h3 : Real.exp (t * R.J i) ≤ c i := Nat.le_ceil _
    refine ⟨h, (Real.le_log_iff_exp_le (by linarith)).2 h3, ?_⟩
    rw [← Real.log_exp (t * R.J i), ← Real.log_mul (Real.exp_pos _).ne' two_ne_zero]
    exact Real.log_le_log (by linarith) (by linarith)
  have hc : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 c) := ⟨t + 1, b.mono fun i hi => by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_log (Nat.cast_pos.2 (hac
        i).2)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9, hi.1, hi.2.2])⟩
  have hs : R.matrix_linear_le_lem_4 (fun i => Real.log (c i / ((1 : ℕ) : ℝ))) = t := R.artin_galois_eventually_lem_6 <| by
    simp only [Nat.cast_one, div_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
          ConvexMeasureNs2052.tendsto_abs_eventually_lem_2).const_add t)
      (b.mono fun i hi => by rw [le_div_iff₀ (by linarith)]; exact hi.2.1)
      (b.mono fun i hi => ?_)
    rw [div_le_iff₀ (by linarith [hi.1]), add_mul, div_mul_cancel₀ _ (by linarith [hi.1])]
    linarith [hi.2.2]
  exact (S.witt_subspace_eq_of_log_lem hac hc u ξ x z hu hs).symm.trans (S.witt_subspace_eq_of_log_lem hac hc u' val_fld_48 x z hu' (hs.trans e))

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
