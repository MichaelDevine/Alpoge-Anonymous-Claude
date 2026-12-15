module

public import Proofs.ConvexMeasure.ConvexMeasureNs1506ZmodEqPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs936ArtinGalois182
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeMatrixLinearEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart3
public import Proofs.ConvexMeasure.CoreArithmeticNs2430ZmodZmod206

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1424

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_eq_lem_6008 {p : ℕ} (hW : IsConvexMeasureIffPred8) {hi : ℝ} (hhi : hi < p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (μ : ℝ) (hμ : μ ≠ 1) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ μ = γ μ := by
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [Set.indicator_apply, h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨lt_of_le_of_ne h1 (Ne.symm hμ), by linarith⟩) γ

theorem convex_measure_lt_lem_120 {p : ℕ} (hW : IsConvexMeasureIffPred8) {γ : ℝ → ℝ≥0} {μ : ℝ} (h : AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ μ ≠ 0) :
    1 < μ ∧ μ < p := by
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2 at h
  rw [hW.1 p] at h
  exact (Set.mem_of_indicator_ne_zero h : μ ∈ Set.Ioo (1 : ℝ) p)

theorem convex_measure_ne_lem_42 : ∀ᵐ μ : ℝ ∂volume, μ ≠ 1 := by
  simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℝ)) (1 : ℝ))

theorem convex_measure_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (hW : IsConvexMeasureIffPred8) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (hb : ∀ m μ, b m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    AnalyticZeroFree.Cone.matrixMatrixDef_4 p n a b = sumIntegralDef n a b := by
  rcases hhi with rfl | hhi
  · simp [AnalyticZeroFree.Cone.matrixMatrixDef_4, sumIntegralDef]
  unfold AnalyticZeroFree.Cone.matrixMatrixDef_4 sumIntegralDef
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef
  rw [integral_eq_of_prime_lem_10 (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae convex_measure_ne_lem_42] with μ hμ
    rw [convex_measure_eq_lem_6008 hW hhi (ha m) μ hμ, convex_measure_eq_lem_6008 hW hhi (hb m) μ hμ]
  · have h1 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ ≠ 0 := by
      intro h
      simp [h] at hμ
    exact convex_measure_lt_lem_120 hW h1

theorem convex_measure_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (hW : IsConvexMeasureIffPred8) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    AnalyticZeroFree.Cone.mass_2 p n a = IsPrimeSumIntegralNeZeroPred n a := by
  rcases hhi with rfl | hhi
  · simp [AnalyticZeroFree.Cone.mass_2, IsPrimeSumIntegralNeZeroPred]
  unfold AnalyticZeroFree.Cone.mass_2 IsPrimeSumIntegralNeZeroPred
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_2
  rw [integral_eq_of_prime_lem_10 (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae convex_measure_ne_lem_42] with μ hμ
    rw [convex_measure_eq_lem_6008 hW hhi (ha m) μ hμ]
  · exact convex_measure_lt_lem_120 hW (p := p) (γ := a m) (by exact_mod_cast hμ)

theorem abs_lt_lem_36 (n : ℕ) (r : ℝ≥0) : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 n fun _ => r) := by
  refine ⟨fun m => ?_, ⟨r, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact le_rfl
    · simp
  · unfold IsPrimeZmodLtPred4; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold IsPrimeZmodLtPred4; simp [show ¬ m < n by omega]

theorem convex_measure_ne_zero_lem_10 (n : ℕ) (t : ℝ≥0) : (t • IsPrimeZmodLtPred4 n fun _ => (1 : ℝ≥0)) = IsPrimeZmodLtPred4 n fun _ => t := by
  funext j μ
  simp only [IsPrimeZmodLtPred4, Pi.smul_apply]
  split_ifs <;> simp

open Classical in
theorem norm_abs_le_lem_116 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ]
    [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, ConvexMeasureNs1910 sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (matrix_linear_eq_lem_8968 : IsConvexMeasureLePred78 e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_le_hyp_11510 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (h_step_hyp_8564 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n)) (hE : MatrixLinearNs1134 fun o α => E α o)
    (N : Finset (OnePoint (ZMod (P : ℕ)))) (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v ∈ N, ∃ norm_sum_le_lem_4 : (w.core P).W'.M.F, ConvexMeasureNs956 norm_sum_le_lem_4 ∧
      zc v = σ' • (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ norm_sum_le_lem_4))
    (hzi : ∃ matrixLinearDef_166 : (w.core P).W'.M.F, ConvexMeasureNs956 matrixLinearDef_166 ∧
      zc OnePoint.infty = hi.toNNReal • (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ matrixLinearDef_166))
    (s : OnePoint (ZMod (P : ℕ))) (hs : s ∉ insert OnePoint.infty N)
    {MvpolyPolyStruct30 : ℝ} (h_le_hyp_776 : ∀ v ∈ insert OnePoint.infty N, norm_integral_eq_of_measurable_lem (zc v) ≤ MvpolyPolyStruct30)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi ≤ (P : ℕ))
    (h_step_hyp_57490 : 8 * √(sc.n : ℝ) * ((N.card + 1) * MvpolyPolyStruct30) ≤ (P : ℕ)) :
    N.card * σ' * sumDef_196 sc.n st + hi * sumDef_564 e sc.n st - 2 * Fintype.card Pl ≤
      tensorLiouvilleDef_126 (zmodDef_6 (P : ℕ) (insert OnePoint.infty N) zc s)
        (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
          (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) s)
          (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  have h_le_hyp_3136 : 1 ≤ lo := le_trans (by exact_mod_cast hσ1) h_le_hyp_11510
  have h_le_hyp_15048 : 0 ≤ lo := by linarith
  have h_lt_hyp_202 : 0 ≤ hi := by linarith
  have h_eq_hyp_3760 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_le_hyp_15048
  have h_eq_hyp_7754 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_lt_hyp_202
  have h_step_hyp_12372 : sc.n = 0 ∨ hi < ((P : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos sc.n with h | h
    · exact Or.inl h
    · right
      have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast h
      have hn2 : (1 : ℝ) ≤ (sc.n : ℝ) ^ 2 := by nlinarith
      have hc3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
      have h5 : (16 : ℝ) * 1 * 5 * hi ≤ 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi := by
        gcongr
        linarith
      linarith
  have h_fin_place_supp_eq_hyp_2 : ∀ α j μ, st α j μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi := fun α j μ h =>
    ⟨le_trans h_le_hyp_3136 (hsupp α j μ h).1, (hsupp α j μ h).2⟩
  have h_eq_hyp_4118 : ∀ α, MatrixLinearNs1134 (E α) := fun α =>
    hE.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have hud : ∀ π, e.up π ≠ e.lo π := fun π h => by
    have h' := e.injective h
    simp at h'
  have h_eq_hyp_6414 : ∀ π, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E (e.up π)) (E (e.lo π))) := fun π =>
    hE.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.lo π)))
      fun y => ⟨fun α => if α = e.up π then y.1 else y.2, by simp [(hud π).symm]⟩)
  let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →
      (Pl → ZMod ((P : ℕ) ^ sc.n)) × (Pl → ZMod ((P : ℕ) ^ sc.n)) × (h_step_hyp_49496 → ZMod ((P : ℕ) ^ sc.n)) :=
    fun x => (fun π => x (e.up π), fun π => x (e.lo π), fun i => x (e (Sum.inr i)))
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | j
      · fin_cases i
        · exact congrFun h1 π
        · exact congrFun h2 π
      · exact congrFun h3 j
    · rintro ⟨A, B, C⟩
      refine ⟨fun α => match e.symm α with
        | Sum.inl (π, i) => if i = 0 then A π else B π
        | Sum.inr j => C j, ?_⟩
      simp [f, CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo]
  have val_fld_2138 : MatrixLinearNs1134 fun o =>
      ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective f hfb))
  have hz' : ∀ v ∈ N, ∃ norm_sum_le_lem_4 : (w.core P).W'.M.F, ConvexMeasureNs956 norm_sum_le_lem_4 ∧
      zc v = core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) sc.n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ norm_sum_le_lem_4 := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨norm_sum_le_lem_4, ⟨I, hI⟩, witt_subspace_prop_lem_538⟩ := hz v core_arithmetic_eq_lem_15176
    refine ⟨σ' • norm_sum_le_lem_4, ⟨I, ConvexMeasureNs1308.convex_measure_eq_lem_7566 hI σ'⟩, ?_⟩
    rw [witt_subspace_prop_lem_538, convex_measure_eq_lem_5054, PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336]
    congr 2
    funext x
    rcases x with π | i
    · exact (CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_330 (w.sys P h_step_hyp_8564) (hst _) (hst _) σ' (h_eq_hyp_6414 π) v).symm
    · exact (artin_galois_mem_lem_746 (w.sys P h_step_hyp_8564) (hst _) σ' (h_eq_hyp_4118 _)).symm
  have h_ideal_mem_hyp : ∃ matrixLinearDef_166 : (w.core P).W'.M.F, ConvexMeasureNs956 matrixLinearDef_166 ∧
      zc OnePoint.infty = core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => hi.toNNReal) (E (e.lo π)))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => hi.toNNReal) (E (e (Sum.inr i))))) ⊞₂ matrixLinearDef_166 := by
    obtain ⟨matrixLinearDef_166, ⟨I, hI⟩, witt_subspace_prop_lem_538⟩ := hzi
    refine ⟨hi.toNNReal • matrixLinearDef_166, ⟨I, ConvexMeasureNs1308.convex_measure_eq_lem_7566 hI _⟩, ?_⟩
    rw [witt_subspace_prop_lem_538, convex_measure_eq_lem_5054, PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336]
    congr 2
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← artin_galois_mem_lem_746 (w.sys P h_step_hyp_8564) (abs_lt_lem_36 sc.n 1) _ (h_eq_hyp_4118 _), convex_measure_ne_zero_lem_10]
    · simp only [Sum.elim_inr]
      rw [← artin_galois_mem_lem_746 (w.sys P h_step_hyp_8564) (abs_lt_lem_36 sc.n 1) _ (h_eq_hyp_4118 _), convex_measure_ne_zero_lem_10]
  have h_step_hyp_8682 : 8 * √(sc.n : ℝ) * norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) (insert OnePoint.infty N) zc s) ≤ (P : ℕ) := by
    have h1 := CombinatoricsGraphNs730.sum_le_of_prime_zmod_lem_8 (insert OnePoint.infty N) zc s
    have h2 : ∑ v ∈ insert OnePoint.infty N, norm_integral_eq_of_measurable_lem (zc v) ≤ (N.card + 1) * MvpolyPolyStruct30 := by
      have h := Finset.sum_le_card_nsmul (insert OnePoint.infty N) (fun v => norm_integral_eq_of_measurable_lem (zc v)) MvpolyPolyStruct30 h_le_hyp_776
      rw [Finset.card_insert_of_notMem h_step_hyp_51838, nsmul_eq_mul] at h
      exact_mod_cast h
    have h3 : 0 ≤ 8 * √(sc.n : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) h3).trans h_step_hyp_57490
  have key := ConvexMeasureNs936.convex_measure_prop_lem_864 (w.sys P h_step_hyp_8564) w.matrix_linear_mem_lem_64 (n := sc.n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(matrix_linear_eq_lem_8968 π m μ).1, (matrix_linear_eq_lem_8968 π m μ).2.1⟩) (fun π m μ => (matrix_linear_eq_lem_8968 π m μ).2.2.1)
    (fun i m μ => hle _ m μ)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, h_eq_hyp_3760]; simpa using h_le_hyp_3136)
    (Real.toNNReal_le_toNNReal hlh) (by rw [h_eq_hyp_3760, h_eq_hyp_7754]; exact hhi)
    (fun π m μ h => by rw [h_eq_hyp_3760, h_eq_hyp_7754]; exact hsupp _ m μ h)
    (fun i m μ h => by rw [h_eq_hyp_3760, h_eq_hyp_7754]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) val_fld_2138 N h_step_hyp_51838 hk
    (σ := σ') (by rw [← NNReal.coe_le_coe, h_eq_hyp_3760]; exact h_le_hyp_11510) (by rw [h_eq_hyp_7754]; exact hp) zc
    hz' h_ideal_mem_hyp s hs h_step_hyp_8682
  have hg : ∀ α, matrixMatrixDef_4 (P : ℕ) sc.n (st α) (st α) = sumIntegralDef sc.n (st α) (st α) :=
    fun α => convex_measure_eq_of_prime_lem_2 w.matrix_linear_mem_lem_64 h_step_hyp_12372 (h_fin_place_supp_eq_hyp_2 α) (h_fin_place_supp_eq_hyp_2 α)
  have hm : ∀ α, AnalyticZeroFree.Cone.mass_2 (P : ℕ) sc.n (st α) = IsPrimeSumIntegralNeZeroPred sc.n (st α) :=
    fun α => convex_measure_eq_of_prime_lem_6 w.matrix_linear_mem_lem_64 h_step_hyp_12372 (h_fin_place_supp_eq_hyp_2 α)
  have h_step_hyp_9926 : ∑ π, primePrimeDef_20 (P : ℕ) sc.n (st (e.up π)) (st (e.lo π)) +
      ∑ i, matrixMatrixDef_4 (P : ℕ) sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = sumDef_196 sc.n st := by
    unfold sumDef_196 primePrimeDef_20
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo]
  have h_sum_hyp_258 : ∑ π, AnalyticZeroFree.Cone.mass_2 (P : ℕ) sc.n (st (e.lo π)) +
      ∑ i, AnalyticZeroFree.Cone.mass_2 (P : ℕ) sc.n (st (e (Sum.inr i))) = sumDef_564 e sc.n st := by
    unfold sumDef_564
    simp only [hm]
  beta_reduce at key
  rw [h_step_hyp_9926, h_sum_hyp_258, h_eq_hyp_7754] at key
  exact key

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1424

