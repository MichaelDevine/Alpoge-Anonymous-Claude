module
public import Proofs.ConvexMeasure.ConvexMeasureNs1312AbelianHeights530
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureCard
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticAbs
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeMeasurableLe40

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

private theorem artin_galois_not_lem_24 {g : CoreArithmeticNs2422} (hβ : 0 ≤ g.β) {i j : ℕ} (hij : i < j) {μ : ℝ}
    (hi : μ ∈ g.absDef_114 i) (hj : μ ∈ g.absDef_114 j) : False := by
  unfold CoreArithmeticNs2422.absDef_114 at hi hj
  obtain ⟨hi1, norm_le_lem_352⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  rcases le_or_gt 0 g.η with hη | hη
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hij' hη)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith

private theorem convex_measure_lt_lem_194 {g : CoreArithmeticNs2422} (hβ : 0 ≤ g.β) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i)
    (hj : μ ∈ g.absDef_114 j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (artin_galois_not_lem_24 hβ h hi hj).elim
  · exact h
  · exact (artin_galois_not_lem_24 hβ h hj hi).elim

private theorem convex_measure_iff_lem_34 {g : CoreArithmeticNs2422} (hβ : 0 ≤ g.β) {l L i : ℕ} {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) :
    μ ∈ (⋃ k ∈ Finset.Ico l (l + L), g.absDef_114 k) ↔ i ∈ Finset.Ico l (l + L) := by
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, hk'⟩
    rwa [convex_measure_lt_lem_194 hβ hμ hk']
  · intro h
    exact ⟨i, h, hμ⟩

private theorem convex_measure_prop_lem_1628 {g : CoreArithmeticNs2422} (hβ : 0 ≤ g.β) {m l L : ℕ} (hK : l + L ≤ g.K) :
    g.CoreArithmeticNs2604 (convexMeasureDef_300 g m l L) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold convexMeasureDef_300 AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
    split_ifs
    · by_cases h : i ∈ Finset.Ico l (l + L)
      · rw [Set.indicator_of_mem ((convex_measure_iff_lem_34 hβ hμ).2 h), Set.indicator_of_mem ((convex_measure_iff_lem_34 hβ hμ').2 h)]
        simp only [Pi.one_apply]
      · rw [Set.indicator_of_notMem (fun h' => h ((convex_measure_iff_lem_34 hβ hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((convex_measure_iff_lem_34 hβ hμ').1 h'))]
    · rfl
  · unfold convexMeasureDef_300 AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
    split_ifs
    · apply Set.indicator_of_notMem
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro k hk hk'
      exact hμ k (by have := (Finset.mem_Ico.1 hk).2; omega) hk'
    · rfl

private theorem convex_measure_exists_lem_54 {g : CoreArithmeticNs2422} {m l L : ℕ} :
    ∀ j μ, convexMeasureDef_300 g m l L j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i := by
  intro j μ h
  unfold convexMeasureDef_300 AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem at h
  split_ifs at h
  · by_contra hc
    apply h
    apply Set.indicator_of_notMem
    simp only [Set.mem_iUnion, exists_prop]
    exact hc
  · exact absurd rfl h

private theorem measurable_mem_lem_4 (g : CoreArithmeticNs2422) (l L : ℕ) :
    MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.absDef_114 i) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc

private theorem convex_measure_prop_lem_94 {c k j : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hW : ArtinGaloisNs1314 c sc g sc.T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : ArtinGaloisNs1314 j sc g (sc.T ^ k) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans hW.2.2.1
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ k := le_self_pow₀ val_fld_5822 (by omega)
  have deriv_coeff_nat_deg_le_lem_6 : (sc.T ^ k) ^ j ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ val_fld_5822 hkj
  have hb : (g.β * sc.T ^ k) ^ j ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ k ≤ (g.β * sc.T) ^ k := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ h_le_hyp_2972 (by omega)
    calc (g.β * sc.T ^ k) ^ j ≤ ((g.β * sc.T) ^ k) ^ j := by
          gcongr
      _ = (g.β * sc.T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822) hkj
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := hW
  refine ⟨h1.trans h_step_hyp_26376, h2.trans h_step_hyp_26376, deriv_coeff_nat_deg_le_lem_6.trans h3, hb.trans h4, hb.trans h5, core_arithmetic_eq_lem_23628, fun P hP => ?_, h_dvd_hyp_98⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ j)⁻¹ := inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6
  gcongr

private theorem convex_measure_eq_lem_4036 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {B' : towerBound → Box Q} (hB : MatrixLinearNs1134 B') :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => B' o α := by
  obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun α o => B' o α)).1 hB
  have h := sum_eq_of_inj_lem_16 w.A.toConvexMeasureNs210 ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI (fun α => (hU α).1)
    (e := id) Function.injective_id
  refine h.trans ?_
  unfold AnalyticZeroFree.coreArithmeticDef_1216
  refine convex_measure_eq_lem_5068 fun α _ => ?_
  simp [Finset.sum_apply, Pi.single_apply]

theorem exp_prime_le_lem (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)],
      q₀.Prime → (q₀ : ℝ) ≤ sc.T → l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) → m ≤ sc.n →
      (∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α) → (∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α) →
      (∀ α, Real.log (Q α) ≤ sc.T / 100) → (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α) →
      (Fintype.card σ : ℝ) ≤ 2 →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
    ∀ (x : w.A.M.F) (δ : ℝ), 0 ≤ δ →
      sc.ω.ConvexMeasureNs2124 (1 / 4) (fun P =>
        ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω α => E α ω) →
          (∀ α, card_abs_prod_le_lem (fun ω => E α ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) ω) ≤ sc.τ) →
          tensorLiouvilleDef_126 (w.A.primeDef_126 P x) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') ≤
            tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (convexMeasureDef_300 g m l L) (E α)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') + δ) →
      tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ (sc.T ^ c₁)⁻¹ + δ := by
  obtain ⟨cf, h_step_hyp_22042⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_8 hS (c₁ + 1)
  obtain ⟨cF, h_step_hyp_23306⟩ := exp_le_lem_168 hS
  refine ⟨(c₁ + 10 + cf) * (cF + 1) + 10, ?_⟩
  intro c hc w sc g hR hG σ _ _ m l L q₀ N Q _ _ hq₀ h_le_hyp_7478 hK matrix_linear_eq_lem_5150 hm h_dvd_hyp_224 h_le_hyp_4876 h_log_hyp_64 h_step_hyp_59902 hcard B' Z hU x δ hδ hP
  have hc1 : c₁ + 10 + cf ≤ c := by nlinarith
  have norm_le_lem_26 : (c₁ + 10 + cf) * cF ≤ c := by nlinarith
  have hc3 : 10 ≤ c := by omega
  have hcf : cf ≤ c := by omega
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hR' := hR
  obtain ⟨⟨he, h_mem_hyp_2884⟩, hW⟩ := hR'
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans hW.2.2.1
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.computable_exists_lem_38 P₀ hP₀).2
  have h_step_hyp_32994 : 0 ≤ sc.Y ^ sc.n := pow_nonneg hY _
  have h_ne_zero_hyp_604 : ∀ α, (0 : ℝ) < Q α := fun α => by
    have := NeZero.ne (Q α)
    positivity
  have hpc : (0 : ℝ) < sc.T ^ (c₁ + 10 + cf) := by positivity
  have hee' : sc.e ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ :=
    he.trans (inv_anti₀ hpc (pow_le_pow_right₀ val_fld_5822 hc1))
  have h_lt_hyp_36 : 0 < (sc.T ^ (c₁ + 10 + cf))⁻¹ := inv_pos.2 hpc
  have h_le_hyp_10852 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ val_fld_2864 (le_self_pow₀ val_fld_5822 (by omega))
  have h_step_hyp_1286 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]
      have := sc.tot_deg_le_lem_36
      have : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; exact val_fld_5822
      linarith
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self sc.polynomial_rings_lt_lem_40.le val_fld_5822
  have h_le_hyp_3706 : sc.τ ≤ ((sc.e / sc.T) ^ 4) := sc.prop_fld_2020
  have hτ' : sc.τ ≤ ((sc.T ^ (c₁ + 10 + cf))⁻¹ / sc.T) ^ 4 :=
    h_le_hyp_3706.trans (pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le)
      (div_le_div_of_nonneg_right hee' val_fld_2864.le) 4)
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
  have h_eq_hyp_8132 : (sc.G / (sc.T ^ (c₁ + 10 + cf))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (div_nonneg h_ne_zero_hyp_1506 h_lt_hyp_36.le)
      (div_le_div_of_nonneg_left h_ne_zero_hyp_1506 sc.polynomial_rings_lt_lem_40 hee') 20) sc.prop_fld_1558
  let sc' : CoreArithmeticNs3364 := ⟨sc.ω, sc.n, sc.T, (sc.T ^ (c₁ + 10 + cf))⁻¹, sc.τ, sc.G, sc.lo, sc.Y, sc.computable_exists_lem_38,
    sc.core_arithmetic_le_lem_838, sc.log_le_fld_60, sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844, h_lt_hyp_36, h_le_hyp_10852, sc.core_arithmetic_lt_lem_244, hτ', h_eq_hyp_8132⟩
  have h_step_hyp_6868 : (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (c₁ + 10 + cf) ≤ (g.β * sc.T) ^ (c₁ + 10 + cf) := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ h_le_hyp_2972 (by omega)
    calc (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ ((g.β * sc.T) ^ (c₁ + 10 + cf)) ^ cF := by
          gcongr
      _ = (g.β * sc.T) ^ ((c₁ + 10 + cf) * cF) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ h_le_hyp_5008 norm_le_lem_26
  have h_sum_hyp_174 : ConvexMeasureNs1910 sc.n (convexMeasureDef_300 g m l L) := convex_measure_lt_of_measurable_lem hm (measurable_mem_lem_4 g l L)
  have hon : g.CoreArithmeticNs2604 (convexMeasureDef_300 g m l L) := convex_measure_prop_lem_1628 (by linarith) hK
  have h_val_hyp_138 : ∀ j μ, convexMeasureDef_300 g m l L j μ ≤ 1 := fun j μ => measurable_le_lem_40 _ _ _ _
  have matrix_eq_zero_lem_168 : ∀ α, Nonempty (w.ConvexMeasureNs1206 sc' (Q α) (convexMeasureDef_300 g m l L)) := fun α => by
    refine h_step_hyp_23306 w sc' g (sc.T ^ (c₁ + 10 + cf)) (le_self_pow₀ val_fld_5822 (by omega)) le_rfl
      (convex_measure_prop_lem_94 hW (by omega) norm_le_lem_26) (h_step_hyp_6868.trans hG) ?_ h_mem_hyp_2884 _ (Q α) h_sum_hyp_174 hon h_val_hyp_138 ?_ ?_
    · have h1 : sc.e ≤ ((sc.T ^ (c₁ + 10 + cf)) ^ cF)⁻¹ := by
        refine he.trans (inv_anti₀ (by positivity) ?_)
        rw [← pow_mul]
        exact pow_le_pow_right₀ val_fld_5822 norm_le_lem_26
      exact h_step_hyp_1286.trans h1
    · exact (mul_le_mul_of_nonneg_left h_step_hyp_6868 h_step_hyp_32994).trans (h_step_hyp_59902 α)
    · rw [← Real.exp_log (h_ne_zero_hyp_604 α)]
      exact Real.exp_le_exp.2 (by linarith [h_log_hyp_64 α])
  let J : ∀ α, w.ConvexMeasureNs1206 sc' (Q α) (convexMeasureDef_300 g m l L) := fun α => (matrix_eq_zero_lem_168 α).some
  have hUp : MatrixLinearNs1134 fun ω α => (B' ω α, Z ω α) :=
    hU.comp (convex_measure_eq_lem_4216 (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (Q α)) (fun α => ZMod (N α))).symm)
  obtain ⟨h_step_hyp_40784, h_step_hyp_26658⟩ := (convex_measure_iff_lem_316 (E := fun α ω => (B' ω α, Z ω α))).1 hUp
  have h_step_hyp_52102 : ∀ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => B' o α) (fun o => Z o α)) := h_step_hyp_40784
  have h_eq_hyp_1406 : ∀ α, MatrixLinearNs1134 fun o => B' o α := fun α => (convex_measure_iff_lem_102.1 (h_step_hyp_52102 α)).1
  have h_det_hyp_82 : ∀ α, MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) α := fun α => by
    obtain ⟨h1, -, h3⟩ := convex_measure_iff_lem_102.1 (h_step_hyp_52102 α)
    exact (Indep.wittSubspaceDef_454 h1 h3 fun d => Equiv.addRight ((d.val : ZMod (Q α)))).1
  have h_eq_hyp_9734 : ∀ α, IsConvexMeasureEqPred184 (fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) (fun ω => (B' ω α, Z ω α)) := fun α ω ω' h => by
    have h1 : B' ω α = B' ω' α := congrArg Prod.fst h
    have h2 : Z ω α = Z ω' α := congrArg Prod.snd h
    simp only [IsZmodZmodEqPred20, h1, h2]
  have h_step_hyp_14992 : MatrixLinearNs1134 fun ω α => IsZmodZmodEqPred20 (B' ω) (Z ω) α := combinatorics_graph_eq_lem_2416 hUp h_eq_hyp_9734 h_det_hyp_82
  have h_step_hyp_52250 : Loc B' := (convex_measure_iff_lem_102.1 hU).1.1
  have val_fld_5230 : H B' ≤ sc.T := by
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc H B' ≤ Real.log (Fintype.card (Box Q)) := AnalyticZeroFree.log_card_sum_le_lem_20 h_step_hyp_52250
      _ = ∑ α, Real.log (Q α) := by
          rw [Fintype.card_pi]
          push_cast
          simp only [ZMod.card]
          exact Real.log_prod fun α _ => (h_ne_zero_hyp_604 α).ne'
      _ ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_log_hyp_64 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ 2 * (sc.T / 100) := by gcongr
      _ ≤ sc.T := by linarith
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc'.Y ^ sc'.n / Q α) ≤ sc'.τ / 4 := fun α => by
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4
    have hD : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    have hD1 : 100 * g.β ≤ (g.β * sc.T) ^ c := by
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_le_hyp_5008 (by omega)
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ c := by
      rw [div_le_div_iff₀ (h_ne_zero_hyp_604 α) hD]
      nlinarith [h_step_hyp_59902 α]
    have h2 : 10 / (g.β * sc.T) ^ c ≤ g.β⁻¹ / 10 := by
      have polynomial_rings_eq_lem_496 : (0 : ℝ) < g.β := by linarith
      calc 10 / (g.β * sc.T) ^ c ≤ 10 / (100 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD1
        _ = g.β⁻¹ / 10 := by field_simp; norm_num
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ Fintype.card σ * (10 / (g.β * sc.T) ^ c) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ 2 * (10 / (g.β * sc.T) ^ c) := by gcongr
      _ ≤ 2 * (g.β⁻¹ / 10) := by gcongr
      _ ≤ sc.τ / 4 := by
          have : 0 ≤ g.β⁻¹ := inv_nonneg.2 (by linarith)
          linarith
  have h_le_hyp_4618 : 10 * (Fintype.card σ : ℝ) ≤ sc'.T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have key := ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_prop_of_card_zmod_lem_14 w (sc := sc') (q := Q) (s := fun _ => convexMeasureDef_300 g m l L) J
    (B := fun α ω => IsZmodZmodEqPred20 (B' ω) (Z ω) α) h_step_hyp_14992 hq h_le_hyp_4618 h_step_hyp_52250 val_fld_5230 x zero_le_one hδ
    (by simp only [one_mul]; exact hP)
  have hfα : ∀ α, tensorLiouvilleDef_126 ((J α).Y fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => B' o α) ≤
      (sc.T ^ (c₁ + 1))⁻¹ := fun α => by
    have heq : (fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) = mvpolyPolyDef_12 (fun o => B' o α) (core_arithmetic_iff_lem_206 fun o => Z o α) := by
      funext o
      simp [IsZmodZmodEqPred20, mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
    rw [heq]
    have h_step_hyp_6722 : ConvexMeasureNs326 cf sc' g :=
      ⟨⟨inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)), h_mem_hyp_2884⟩, ArtinGaloisNs1314.convex_measure_prop_lem_1146 hW val_fld_5822 hcf⟩
    refine h_step_hyp_22042 w sc' g h_step_hyp_6722 ((pow_le_pow_right₀ h_le_hyp_5008 hcf).trans hG) q₀ hq₀ h_le_hyp_7478 l L hK matrix_linear_eq_lem_5150 _ m hm
        (convex_measure_lt_of_measurable_lem le_rfl (measurable_mem_lem_4 g l L)) h_val_hyp_138 hon convex_measure_exists_lem_54 (N α) ?_ (Q α) ?_ ?_ (J α) _ _
        (h_step_hyp_52102 α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 hcf) (by positivity)) (h_dvd_hyp_224 α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by omega)) (Nat.cast_nonneg _))
        (h_le_hyp_4876 α)
    · linarith [h_log_hyp_64 α]
  have h_step_hyp_6368 : MatrixLinearNs1134 B' := (convex_measure_iff_lem_102.1 hU).1
  have h_eq_hyp_3608 : tensorLiouvilleDef_126 (w.IsZmodEqPred2 J fun α ω => IsZmodZmodEqPred20 (B' ω) (Z ω) α) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
      Fintype.card σ * (sc.T ^ (c₁ + 1))⁻¹ := by
    have hx : ∀ α, ((J α).Y fun o => IsZmodZmodEqPred20 (B' o) (Z o) α).integrable_integral_eq_of_tendsto_lem = 0 ∧
        ConvexMeasureConeNs2 (fun ω => (B' ω α, Z ω α)) ((J α).Y fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) := fun α =>
      ⟨(J α).toArtinGaloisNs814.mean _ (h_det_hyp_82 α), ((J α).toArtinGaloisNs814.fix _ (h_det_hyp_82 α)).mono (h_eq_hyp_9734 α)⟩
    have hy : ∀ α, (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => B' o α).integrable_integral_eq_of_tendsto_lem = 0 ∧
        ConvexMeasureConeNs2 (fun ω => (B' ω α, Z ω α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => B' o α) := fun α =>
      ⟨AnalyticZeroFree.combinatorics_graph_eq_zero_lem_344 _ (h_eq_hyp_1406 α).1, (convex_measure_eq_lem_6708 (h_eq_hyp_1406 α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
    have hreg := (AnalyticZeroFree.IsMvpolyPolyEqPred34 h_step_hyp_26658 hx hy).2.2
    show tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ _
    rw [convex_measure_eq_lem_4036 (w := w) h_step_hyp_6368, hreg]
    calc ∑ α, tensorLiouvilleDef_126 ((J α).Y fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => B' o α)
        ≤ ∑ _α : σ, (sc.T ^ (c₁ + 1))⁻¹ := Finset.sum_le_sum fun α _ => hfα α
      _ = _ := by simp
  have hu : 0 < (sc.T ^ c₁)⁻¹ := by positivity
  have hA : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) hu.le
  have hB : (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ c₁)⁻¹ / 10000 := by
    have h1 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
    have h2 : (sc.T ^ (c₁ + 3))⁻¹ * sc.T = (sc.T ^ c₁)⁻¹ / sc.T ^ 2 := by
      field_simp
      ring
    have h3 : (sc.T ^ c₁)⁻¹ / sc.T ^ 2 ≤ (sc.T ^ c₁)⁻¹ / 10000 :=
      div_le_div_of_nonneg_left hu.le (by norm_num) (by nlinarith)
    calc (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ (c₁ + 3))⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_right h1 val_fld_2864.le
      _ = _ := h2
      _ ≤ _ := h3
  have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_step_hyp_39980 : 1 * tensorLiouvilleDef_126 (w.IsZmodEqPred2 J fun α ω => IsZmodZmodEqPred20 (B' ω) (Z ω) α) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
      2 * ((sc.T ^ c₁)⁻¹ / 100) := by
    rw [one_mul]
    refine h_eq_hyp_3608.trans ?_
    have h0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by positivity
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ ≤ 2 * (sc.T ^ (c₁ + 1))⁻¹ := by gcongr
      _ ≤ 2 * ((sc.T ^ c₁)⁻¹ / 100) := by gcongr
  have h_sum_hyp_8 : 1000 * 1 * sc'.e * sc'.T * Fintype.card σ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by
    show 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ ≤ _
    have h0 : 0 ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T := by positivity
    calc 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ =
          1000 * ((sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T) * Fintype.card σ := by ring
      _ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by gcongr
  refine key.trans ((add_le_add (add_le_add h_step_hyp_39980 (le_refl δ)) h_sum_hyp_8).trans ?_)
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312
