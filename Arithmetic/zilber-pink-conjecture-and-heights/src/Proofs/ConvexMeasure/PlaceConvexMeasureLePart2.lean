module

public import Proofs.ConvexMeasure.HeightsIndexLogSumMemPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2964ConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs240TensorLiouville24Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem convex_measure_le_lem_3870 {y y' : FilteredRingGrading 𝔏} (hy : (Set.range y.step).Finite)
    (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.IsPolynomialRingsExistsPred102 (y.step a)) (v.T.coreArithmeticDef_804 (g * q) (v.IsPolynomialRingsExistsPred102 (y'.step (a - g))))).toReal ≤
      dist (v.val_fld_6074 (q • y)) (v.val_fld_6074 (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have key := CoreArithmeticNs2964.convex_measure_le_lem_3870 v (FilteredRingGrading.abs_eq_lem_826 hy q) (FilteredRingGrading.abs_eq_lem_826 hy' q)
    (q * a) (φ := g * q) (mul_nonneg hg q.2)
  rwa [FilteredRingGrading.convex_measure_eq_lem_7182 hq, FilteredRingGrading.convex_measure_eq_lem_7182 hq, mul_div_cancel_left₀ _ hq',
    show (q : ℝ) * a - g * q = q * (a - g) by ring, mul_div_cancel_left₀ _ hq'] at key

end PlacedTensorLiouville.Place

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs2062

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.MatrixLinearNs1734}

private theorem log_sum_le_of_prime_lem_46 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) :
    ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have hL : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have core_arithmetic_eq_lem_15176 : ∀ ℓ ∈ coreArithmeticDef_100 m, (0 : ℝ) < m.factorization ℓ := fun ℓ h => CoreArithmeticNs240.supp_lt_lem_16 ⟨ℓ, h⟩
  have hl : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
  have hsum : ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * m.factorization ℓ = Real.log m := by
    have h1 := CoreArithmeticNs240.log_lt_of_sum_lem hm
    rw [Finset.sum_coe_sort (coreArithmeticDef_100 m) (fun ℓ => CoreArithmeticNs240.tensorLiouvilleDef_24 m ℓ * m.factorization ℓ)] at h1
    simp only [CoreArithmeticNs240.tensorLiouvilleDef_24, div_mul_eq_mul_div, ← Finset.sum_div] at h1
    exact (div_eq_one_iff_eq hL.ne').1 h1
  calc ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * d ℓ
      = ∑ ℓ ∈ coreArithmeticDef_100 m, √(Real.log ℓ * m.factorization ℓ) *
          (√(Real.log ℓ / m.factorization ℓ) * d ℓ) := by
        refine Finset.sum_congr rfl fun ℓ h => ?_
        have e : Real.log ℓ * m.factorization ℓ * (Real.log ℓ / m.factorization ℓ) =
            Real.log ℓ * Real.log ℓ := by field_simp [(core_arithmetic_eq_lem_15176 ℓ h).ne']
        rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hl ℓ) (core_arithmetic_eq_lem_15176 ℓ h).le), e,
          Real.sqrt_mul_self (hl ℓ)]
    _ ≤ √(∑ ℓ ∈ coreArithmeticDef_100 m, √(Real.log ℓ * m.factorization ℓ) ^ 2) *
          √(∑ ℓ ∈ coreArithmeticDef_100 m, (√(Real.log ℓ / m.factorization ℓ) * d ℓ) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(Real.log m) * √(∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) := by
        rw [← hsum]
        congr 2 <;> refine Finset.sum_congr rfl fun ℓ h => ?_
        · exact Real.sq_sqrt (mul_nonneg (hl ℓ) (core_arithmetic_eq_lem_15176 ℓ h).le)
        · rw [mul_pow, Real.sq_sqrt (div_nonneg (hl ℓ) (core_arithmetic_eq_lem_15176 ℓ h).le)]
    _ = _ := by
        rw [Real.sqrt_div' _ hL.le, mul_div_assoc', eq_div_iff (Real.sqrt_pos.2 hL).ne',
          mul_right_comm, Real.mul_self_sqrt hL.le]

private theorem log_sum_le_lem_128 (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.logSumDef_22 m φ (w.matrix_linear_eq_lem_3254.step a) (w'.matrix_linear_eq_lem_3254.step (a - φ)) ≤ ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ *
      dist ((S.A.pl ℓ).nu_2 ((m.factorization ℓ : ℝ≥0) • w))
        ((S.A.pl ℓ).nu_2 ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ h => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have core_arithmetic_eq_lem_15176 : (m.factorization ℓ : ℝ≥0) ≠ 0 := by
    exact_mod_cast (CoreArithmeticNs240.supp_lt_lem_16 ⟨ℓ, h⟩).ne'
  have hc : (Set.range w.matrix_linear_eq_lem_3254.step).Finite := FilteredRingGrading.convex_measure_eq_lem_798 hw _
  have hc' : (Set.range w'.matrix_linear_eq_lem_3254.step).Finite := FilteredRingGrading.convex_measure_eq_lem_798 hw' _
  have key := (S.A.pl ℓ).convex_measure_le_lem_3870 hc hc' core_arithmetic_eq_lem_15176 a hφ
  rw [S.A.prop_fld_2220, S.A.prop_fld_2220, Place.nu_2, Place.nu_2, FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792]
  simpa only [NNReal.coe_natCast] using key

private theorem CoreArithmeticNs42.convex_measure_le_lem_658 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.matrixLinearDef_14.ν (.fin u) x = S.matrixLinearDef_14.ν (.fin u) x') (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' x'.1)
    (b : ℝ) : S.mvpolyPolySuppDef u g (fun i => (y i).matrix_linear_eq_lem_3254.step (b * S.lam i))
      (fun i => (y' i).matrix_linear_eq_lem_3254.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  have fl := S.convex_measure_eq_lem_6150 hu
  obtain ⟨hb, hx⟩ := fl.prop_fld_658 x y h
  obtain ⟨hb', hx'⟩ := fl.prop_fld_658 x' y' h'
  have hw := fl.tensor_liouville_eq_lem_822 _ _ hb hb'
  rw [← hx, ← hx', show (S.norm_iff_lem (.fin u)).ν x = (S.norm_iff_lem (.fin u)).ν x' from e, dist_self,
    zero_pow two_ne_zero] at hw
  set W := S.logSumDef_10 u (fun j ℓ => (S.A.pl ℓ).nu_2 (((u j).factorization ℓ : ℝ≥0) • y j))
    (fun j ℓ => (S.A.pl ℓ).nu_2 (((u j).factorization ℓ : ℝ≥0) • y' j)) with hW
  obtain ⟨C, hC⟩ := hu.2.1
  have hlim := hw.sqrt.const_mul (max C 0)
  rw [Real.sqrt_zero, mul_zero] at hlim
  refine le_of_tendsto_of_tendsto (S.tendsto_eq_lem_428 hu hg _ _) hlim ?_
  filter_upwards [hu.1, hC, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R, CoreArithmeticNs1618.convex_measure_eventually_lem_86 S]
    with i h2 h_step_hyp_44032 matrix_eq_zero_lem_168 hl
  have h2 : 2 ≤ u i := h2
  have hL : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have val_fld_4140 : (0 : ℝ) < S.lam i := by linarith
  have h_ne_zero_hyp_538 : Real.log (u i) ≤ max C 0 * R.J i := by
    have h_step_hyp_13926 : (u i : ℝ) ≤ Real.exp (C * R.J i) := by simpa [CoreArithmeticNs226.u, IsAbelianHeightsLePred24] using h_step_hyp_44032
    refine ((Real.log_le_iff_le_exp (by positivity)).2 h_step_hyp_13926).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  set d : Nat.Primes → ℝ := fun ℓ => dist ((S.A.pl ℓ).nu_2 (((u i).factorization ℓ : ℝ≥0) • y i))
    ((S.A.pl ℓ).nu_2 (((u i).factorization ℓ : ℝ≥0) • y' i))
  have key := (log_sum_le_lem_128 (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i)
    (φ := g * S.lam i)
    (mul_nonneg hg (Nat.cast_nonneg _))).trans (log_sum_le_of_prime_lem_46 h2 d)
  have hX : √((∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i)) =
      S.lam i * √(W i) := by
    have e2 : (∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i) =
        (S.lam i : ℝ) ^ 2 * W i := by
      rw [hW, ConvexMeasureNs30.logSumDef_10]
      field_simp
      rfl
    rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq val_fld_4140.le]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ Real.log (u i) * (S.lam i * √(W i)) := hX ▸ key
    _ ≤ max C 0 * R.J i * (S.lam i * √(W i)) := by gcongr
    _ = _ := by ring

private theorem CoreArithmeticNs42.tendsto_eq_of_abs_lem_6 (h : S.CoreArithmeticNs42 y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).integrable_integral_eq_of_tendsto_lem) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have hlim := tendsto_const_nhds (x := b) |>.add h.1.mean.tendsto_div_nhds_zero
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [CoreArithmeticNs1618.convex_measure_eventually_lem_86 S] with i hl
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem convex_measure_le_lem_3198 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.matrixLinearDef_14.ν (.fin u) x = S.matrixLinearDef_14.ν (.fin u) x') (h : S.IsSubmoduleIffPred T ≤ (S.IsCoreArithmeticEqPred10 x).step β)
    (h' : (S.IsCoreArithmeticEqPred10 x').step (β - g) ≤ S.IsSubmoduleIffPred T') : S.mvpolyPolySuppDef u g T T' ≤ 0 := by
  have hR := S.prime_eq_lem_232 x
  have hR' := S.prime_eq_lem_232 x'
  have mvpolyPolyDef_976 : ∀ {V V' : S.MatrixLinearNs1734}, S.IsSubmoduleIffPred V ≤ S.IsSubmoduleIffPred V' → S.mvpolyPolySuppDef u g V V' ≤ 0 := fun hV =>
    (witt_subspace_le_lem_564 hu hg _ _).trans (by rw [convex_measure_eq_zero_lem_766 hV, mul_zero])
  have key : ∀ b < β, S.mvpolyPolySuppDef u g T T' ≤
      (CoreArithmeticNs226.fin u).depth R * g * (val ((S.IsCoreArithmeticEqPred10 x').step (b - g)) - val ((S.IsCoreArithmeticEqPred10 x').step (β - g))) := by
    intro b hb
    have eY' : (fun i => (S.rep x' i).matrix_linear_eq_lem_3254.step (b * S.lam i - g * S.lam i)) =
        fun i => (S.rep x' i).step ((b - g) * S.lam i - -(S.rep x' i).integrable_integral_eq_of_tendsto_lem) := by
      funext i; simp [FilteredRingGrading.matrix_linear_eq_lem_3254, sub_mul]
    have hY : S.IsSubmoduleIffPred T ≤ S.IsSubmoduleIffPred fun i => (S.rep x i).matrix_linear_eq_lem_3254.step (b * S.lam i) := by
      exact h.trans (hR.convex_measure_le_of_tendsto_lem_34 (hR.tendsto_eq_of_abs_lem_6 b) hb)
    have hY' : S.IsSubmoduleIffPred (fun i => (S.rep x' i).matrix_linear_eq_lem_3254.step (b * S.lam i - g * S.lam i)) ≤
        S.IsSubmoduleIffPred (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x').step (b - g))) := by
      rw [eY', convex_measure_eq_lem_5514]; exact hR'.convex_measure_le_lem_1098 (hR'.tendsto_eq_of_abs_lem_6 (b - g)) le_rfl
    have hE : (S.IsCoreArithmeticEqPred10 x').step (β - g) ≤ (S.IsCoreArithmeticEqPred10 x').step (b - g) := (S.IsCoreArithmeticEqPred10 x').anti (by linarith)
    have h12 : S.mvpolyPolySuppDef u g (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x').step (b - g))) (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x').step (β - g))) ≤
        (CoreArithmeticNs226.fin u).depth R * g *
          (val ((S.IsCoreArithmeticEqPred10 x').step (b - g)) - val ((S.IsCoreArithmeticEqPred10 x').step (β - g))) := by
      refine (witt_subspace_le_lem_564 hu hg _ _).trans_eq ?_
      rw [convex_measure_eq_lem_5514, convex_measure_eq_lem_5514, rel, inf_eq_right.2 hE]
    have h_step_hyp_50432 : S.mvpolyPolySuppDef u g (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x').step (β - g))) T' ≤ 0 := mvpolyPolyDef_976 (by rwa [convex_measure_eq_lem_5514])
    linarith [convex_measure_le_lem_3394 hu hg T (fun i => (S.rep x i).matrix_linear_eq_lem_3254.step (b * S.lam i)) T', mvpolyPolyDef_976 hY,
      convex_measure_le_lem_3394 hu hg (fun i => (S.rep x i).matrix_linear_eq_lem_3254.step (b * S.lam i))
        (fun i => (S.rep x' i).matrix_linear_eq_lem_3254.step (b * S.lam i - g * S.lam i)) T',
      CoreArithmeticNs42.convex_measure_le_lem_658 hu hg e hR hR' b, mvpolyPolyDef_976 hY',
      convex_measure_le_lem_3394 hu hg (fun i => (S.rep x' i).matrix_linear_eq_lem_3254.step (b * S.lam i - g * S.lam i))
        (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x').step (b - g))) T',
      convex_measure_le_lem_3394 hu hg (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x').step (b - g))) (S.core_arithmetic_eq_zero_lem_8 ((S.IsCoreArithmeticEqPred10 x').step (β - g))) T']
  have hsub : Tendsto (fun b => b - g) (𝓝[<] β) (𝓝[<] (β - g)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right g).tendsto β).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun b hb => sub_lt_sub_right hb g)
  have ht := (((FilteredRingGrading.tendsto_lt_lem_12 (S.IsCoreArithmeticEqPred10 x') (β - g)).comp hsub).sub_const
    (val ((S.IsCoreArithmeticEqPred10 x').step (β - g)))).const_mul ((CoreArithmeticNs226.fin u).depth R * g)
  rw [sub_self, mul_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall key)

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
