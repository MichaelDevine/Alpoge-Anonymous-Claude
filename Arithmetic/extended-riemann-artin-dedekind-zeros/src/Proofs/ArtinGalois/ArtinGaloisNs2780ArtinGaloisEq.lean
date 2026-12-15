module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs556CoreArithmeticLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpMem20

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2780
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}

theorem artin_galois_eq_of_prime_lem_82 {p : ℕ} [Fact p.Prime] (hW : IsConvexMeasureIffPred8) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    AnalyticZeroFree.Cone.matrixMatrixDef_4 p n a b = sumIntegralDef n a b := by
  unfold AnalyticZeroFree.Cone.matrixMatrixDef_4 sumIntegralDef
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [convex_measure_eq_lem_5566 hW hlo (ha m), convex_measure_eq_lem_5566 hW hlo (hb m)]
  unfold PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef
  refine integral_eq_of_prime_lem fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

open Classical in
theorem sum_eq_of_prime_zmod_lem (w₀ : AnalyticZeroFree.CombinatoricsGraphNs232) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hB : ∀ α, ConvexMeasureNs1910 n (B α))
    {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    tensorLiouvilleDef_126 (w₀.ideal_mem_of_mvpoly_poly_lem P n A E) (w₀.ideal_mem_of_mvpoly_poly_lem P n B E) = ∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 (P : ℕ) n (A α) (B α) := by
  have h_ncard_lt_hyp : ∀ C : σ → ℕ → ℝ → ℝ≥0, w₀.ideal_mem_of_mvpoly_poly_lem P n C E =
      (w₀.core P).convexMeasureDef_4 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w₀.sys P hP) n C fun o α => E α o) := fun C => by
    unfold AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos hP]
    exact (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046.convex_measure_eq_lem_2378 _ _ _ _).symm
  rw [h_ncard_lt_hyp A, h_ncard_lt_hyp B, ((w₀.core P).convex_measure_eq_lem_6734 _ _).1]
  exact AnalyticZeroFree.Cone.sum_eq_lem_664 (w₀.sys P hP) hA hB hE

theorem artin_galois_prop_of_zmod_lem_2 {ν : Type} [Fintype ν] [DecidableEq ν] (prop_fld_1632 : CoreArithmeticNs3364) (h_card_hyp_30 : w.artinGaloisDef_1328 ≤ prop_fld_1632.T) (hIn : w.ArtinGaloisNs846 prop_fld_1632.ω)
    {A A' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ i, ConvexMeasureNs1910 prop_fld_1632.n (A i)) (hA' : ∀ i, ConvexMeasureNs1910 prop_fld_1632.n (A' i))
    (hsA : ∀ i k μ, A i k μ ≠ 0 → 1 < μ ∧ μ < prop_fld_1632.lo) (h_step_hyp_57362 : ∀ i k μ, A' i k μ ≠ 0 → 1 < μ ∧ μ < prop_fld_1632.lo)
    {V : ν → towerBound → 𝓞 L} {x x' : w.W.M.F} (hx : w.ArtinGaloisNs2986 prop_fld_1632 A V x) (hx' : w.ArtinGaloisNs2986 prop_fld_1632 A' V x')
    (artin_galois_ne_lem_14 : ∀ P ∈ prop_fld_1632.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ prop_fld_1632.n), w.IsPrimeZmodPropPred2 P prop_fld_1632.n prop_fld_1632.τ E V) :
    0 ≤ ∑ i, sumIntegralDef prop_fld_1632.n (A i) (A i) ∧ 0 ≤ ∑ i, sumIntegralDef prop_fld_1632.n (A' i) (A' i) ∧
    |norm_integral_eq_of_measurable_lem x - √(∑ i, sumIntegralDef prop_fld_1632.n (A i) (A i))| ≤ prop_fld_1632.e ∧
    |norm_integral_eq_of_measurable_lem x' - √(∑ i, sumIntegralDef prop_fld_1632.n (A' i) (A' i))| ≤ prop_fld_1632.e ∧
    0 ≤ ∑ i, (sumIntegralDef prop_fld_1632.n (A i) (A i) + sumIntegralDef prop_fld_1632.n (A' i) (A' i) - 2 * sumIntegralDef prop_fld_1632.n (A i) (A' i)) ∧
    |dist x x' - √(∑ i, (sumIntegralDef prop_fld_1632.n (A i) (A i) + sumIntegralDef prop_fld_1632.n (A' i) (A' i) -
      2 * sumIntegralDef prop_fld_1632.n (A i) (A' i)))| ≤ 15 * prop_fld_1632.e := by
  classical
  set CombinatoricsGraphGenNs := ∑ i, sumIntegralDef prop_fld_1632.n (A i) (A i) with h_mem_hyp_2742
  set ConvexMeasureNs918 := ∑ i, sumIntegralDef prop_fld_1632.n (A' i) (A' i) with hNB
  set IsMvpolyPolyExistsPred176 := ∑ i, (sumIntegralDef prop_fld_1632.n (A i) (A i) + sumIntegralDef prop_fld_1632.n (A' i) (A' i) -
      2 * sumIntegralDef prop_fld_1632.n (A i) (A' i)) with h_mem_hyp_3828
  have he := prop_fld_1632.polynomial_rings_lt_lem_40
  have polynomial_rings_eq_lem_2166 : ∀ P ∈ prop_fld_1632.ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ prop_fld_1632.n), w.IsPrimeZmodPropPred2 P prop_fld_1632.n prop_fld_1632.τ E V →
      norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A E) = √CombinatoricsGraphGenNs ∧ norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A' E) = √ConvexMeasureNs918 ∧
      dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A' E) = √IsMvpolyPolyExistsPred176 ∧ 0 ≤ CombinatoricsGraphGenNs ∧ 0 ≤ ConvexMeasureNs918 ∧ 0 ≤ IsMvpolyPolyExistsPred176 := by
    intro P hP E hE
    have h7 := prop_fld_1632.ω.prop_fld_2172 P hP
    have hlo : prop_fld_1632.lo ≤ (P : ℝ) := (prop_fld_1632.computable_exists_lem_38 P hP).1
    have g : ∀ (C C' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, ConvexMeasureNs1910 prop_fld_1632.n (C i)) → (∀ i, ConvexMeasureNs1910 prop_fld_1632.n (C' i)) →
        (∀ i k μ, C i k μ ≠ 0 → 1 < μ ∧ μ < prop_fld_1632.lo) → (∀ i k μ, C' i k μ ≠ 0 → 1 < μ ∧ μ < prop_fld_1632.lo) →
        tensorLiouvilleDef_126 (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n C E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n C' E) = ∑ i, sumIntegralDef prop_fld_1632.n (C i) (C' i) := by
      intro C C' hC hC' hsC h_step_hyp_34072
      rw [sum_eq_of_prime_zmod_lem w.combinatoricsGraphDef_32 h7 hC hC' (by convert hE.1)]
      exact Finset.sum_congr rfl fun i _ => artin_galois_eq_of_prime_lem_82 w.matrix_linear_mem_lem_64 hlo (hsC i) (h_step_hyp_34072 i)
    have g1 := g A A hA hA hsA hsA
    have g2 := g A' A' hA' hA' h_step_hyp_57362 h_step_hyp_57362
    have coreArithmeticDef_2204 := g A A' hA hA' hsA h_step_hyp_57362
    rw [convex_measure_eq_zero_lem_266, ← h_mem_hyp_2742] at g1
    rw [convex_measure_eq_zero_lem_266, ← hNB] at g2
    have h_ideal_norm_ideal_ne_zero_hyp_4 : 0 ≤ CombinatoricsGraphGenNs := g1 ▸ sq_nonneg _
    have h_le_hyp_9516 : 0 ≤ ConvexMeasureNs918 := g2 ▸ sq_nonneg _
    have has_deriv_eq_lem_62 : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A' E) ^ 2 = IsMvpolyPolyExistsPred176 := by
      have hip : tensorLiouvilleDef_126 (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A' E) =
          (norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A E) ^ 2 + norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A' E) ^ 2 -
            dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A' E) ^ 2) / 2 := rfl
      rw [h_mem_hyp_3828, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← h_mem_hyp_2742, ← hNB, ← coreArithmeticDef_2204, ← g1, ← g2,
        hip]
      ring
    have h_le_hyp_13738 : 0 ≤ IsMvpolyPolyExistsPred176 := has_deriv_eq_lem_62 ▸ sq_nonneg _
    refine ⟨?_, ?_, ?_, h_ideal_norm_ideal_ne_zero_hyp_4, h_le_hyp_9516, h_le_hyp_13738⟩
    · rw [← g1, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
    · rw [← g2, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
    · rw [← has_deriv_eq_lem_62, Real.sqrt_sq dist_nonneg]
  obtain ⟨-, hAx, h_step_hyp_480⟩ := hx
  obtain ⟨-, h_step_hyp_3162, h_step_hyp_36708⟩ := hx'
  have hM2 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 prop_fld_1632.ω h_step_hyp_480 h_step_hyp_36708
  obtain ⟨P0, hP0, h_ne_zero_hyp_604, h_eq_hyp_802⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists prop_fld_1632.ω hM2 (by norm_num)
  obtain ⟨PolynomialRingsNs1206, h_step_hyp_4904⟩ := artin_galois_ne_lem_14 P0 hP0
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, h_ideal_norm_ideal_ne_zero_hyp_4, h_le_hyp_9516, h_le_hyp_13738⟩ := polynomial_rings_eq_lem_2166 P0 hP0 PolynomialRingsNs1206 h_step_hyp_4904
  have d1 : dist (w.zmodZmodDef P0 x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P0 prop_fld_1632.n A PolynomialRingsNs1206) ≤ prop_fld_1632.e := h_ne_zero_hyp_604 PolynomialRingsNs1206 h_step_hyp_4904
  have d2 : dist (w.zmodZmodDef P0 x') (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P0 prop_fld_1632.n A' PolynomialRingsNs1206) ≤ prop_fld_1632.e := h_eq_hyp_802 PolynomialRingsNs1206 h_step_hyp_4904
  have hSp : P0 ∈ w.IsMultiplicativeSpectrumPoint := hIn hP0
  have r1 : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P0 x) = norm_integral_eq_of_measurable_lem x := (w.artin_galois_eq_lem_10470 hSp x).2
  have r2 : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P0 x') = norm_integral_eq_of_measurable_lem x' := (w.artin_galois_eq_lem_10470 hSp x').2
  refine ⟨h_ideal_norm_ideal_ne_zero_hyp_4, h_le_hyp_9516, ?_, ?_, h_le_hyp_13738, ?_⟩
  · rw [← r1, ← n1]
    exact (abs_dist_sub_le _ _ 0).trans d1
  · rw [← r2, ← polynomial_rings_not_lem_24]
    exact (abs_dist_sub_le _ _ 0).trans d2
  · rw [abs_le]
    constructor
    ·
      have h_step_hyp_26672 := w.artin_galois_le_of_prime_lem_32 P0 x x'
      have t : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P0 prop_fld_1632.n A PolynomialRingsNs1206) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P0 prop_fld_1632.n A' PolynomialRingsNs1206) ≤
          dist (w.zmodZmodDef P0 x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P0 prop_fld_1632.n A PolynomialRingsNs1206) + dist (w.zmodZmodDef P0 x) (w.zmodZmodDef P0 x') +
            dist (w.zmodZmodDef P0 x') (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P0 prop_fld_1632.n A' PolynomialRingsNs1206) := by
        have := dist_triangle4 (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P0 prop_fld_1632.n A PolynomialRingsNs1206) (w.zmodZmodDef P0 x) (w.zmodZmodDef P0 x') (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P0 prop_fld_1632.n A' PolynomialRingsNs1206)
        rw [dist_comm (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P0 prop_fld_1632.n A PolynomialRingsNs1206) (w.zmodZmodDef P0 x)] at this
        exact this
      rw [convexMeasureDef_106] at t
      linarith
    ·
      have hM : prop_fld_1632.ω.ConvexMeasureNs2124 (1 / 10 + 1 / 10) fun P => dist (w.zmodZmodDef P x) (w.zmodZmodDef P x') ≤ √IsMvpolyPolyExistsPred176 + 2 * prop_fld_1632.e := by
        refine ConvexMeasureNs10.ConvexMeasureNs2124.mono prop_fld_1632.ω hM2 le_rfl fun P hP hPQ => ?_
        obtain ⟨E, hE⟩ := artin_galois_ne_lem_14 P hP
        obtain ⟨-, -, abelian_heights_eq_lem_2914, -⟩ := polynomial_rings_eq_lem_2166 P hP E hE
        have e1 : dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A E) ≤ prop_fld_1632.e := hPQ.1 E hE
        have e2 : dist (w.zmodZmodDef P x') (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A' E) ≤ prop_fld_1632.e := hPQ.2 E hE
        have h_finrank_eq_hyp_16 : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A' E) (w.zmodZmodDef P x') ≤ prop_fld_1632.e := (dist_comm _ _).trans_le e2
        calc dist (w.zmodZmodDef P x) (w.zmodZmodDef P x')
            ≤ dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A E) +
                dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A' E) +
                dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P prop_fld_1632.n A' E) (w.zmodZmodDef P x') := dist_triangle4 _ _ _ _
          _ ≤ prop_fld_1632.e + √IsMvpolyPolyExistsPred176 + prop_fld_1632.e := add_le_add (add_le_add e1 abelian_heights_eq_lem_2914.le) h_finrank_eq_hyp_16
          _ = √IsMvpolyPolyExistsPred176 + 2 * prop_fld_1632.e := by ring
      have := w.convex_measure_le_lem_3322 prop_fld_1632 hAx h_step_hyp_3162 hIn h_card_hyp_30 (by norm_num) hM
      linarith

theorem card_sum_eq_lem_16 (f : (L ≃ₐ[ℚ] L) → ℝ) : ∑ i : Unit × (L ≃ₐ[ℚ] L), f i.2 = ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  simp

theorem galois_finrank_card_ne_zero_lem (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.finrank_card_le_lem_2, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem card_ne_zero_lem_40 {m : ℕ} {a : ConvexMeasureNs884 L} (norm_le_lem_26 : 2 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) :
    (∀ τ, ConvexMeasureNs1910 m (a τ)) ∧ (∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < sc.lo) ∧
      sumDef_634 m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨-, hmn, g, ⟨⟨-, hW⟩, -⟩, -, h_mem_hyp_1824⟩ := ha
  have hTY : sc.T ≤ sc.Y := AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_le_lem_1464 hW (by omega)
  obtain ⟨hK1, hK, h_step_hyp_55652, hlo, -⟩ := hW
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_mem_hyp_3552 : (1 : ℝ) < g.β * sc.T := by nlinarith
  have hlt : g.β * sc.T < sc.lo := by
    have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
    exact h2.trans_le ((pow_le_pow_right₀ h_mem_hyp_3552.le norm_le_lem_26).trans hlo)
  refine ⟨fun τ => (h_mem_hyp_1824 τ).1, fun τ => AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_ne_zero_of_exp_lem (h_mem_hyp_1824 τ).2.1 h_le_hyp_2972 hK hlt, ?_⟩
  have h_le_hyp_7728 : (g.K : ℝ) * g.η ≤ Real.log sc.T := by
    rw [← Real.log_exp ((g.K : ℝ) * g.η)]
    exact Real.log_le_log (Real.exp_pos _) hK
  have h_log_hyp_74 : 0 ≤ Real.log sc.Y := Real.log_nonneg (by linarith)
  have h_le_hyp_7224 : (m : ℝ) * ((g.K : ℝ) * g.η) ≤ sc.T := by
    calc (m : ℝ) * ((g.K : ℝ) * g.η) ≤ (m : ℝ) * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (h_le_hyp_7728.trans (Real.log_le_log (by linarith) hTY)) (Nat.cast_nonneg _)
      _ ≤ (sc.n : ℝ) * Real.log sc.Y := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) h_log_hyp_74
      _ ≤ sc.T := sc.log_le_fld_60
  unfold sumDef_634
  calc ∑ τ, sumIntegralDef m (a τ) (a τ) ≤ ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, sc.T := Finset.sum_le_sum fun τ _ =>
        (AnalyticZeroFree.convex_measure_le_of_measurable_lem_44 (h_mem_hyp_1824 τ).2.1 (h_mem_hyp_1824 τ).2.2 (h_mem_hyp_1824 τ).1.1).trans h_le_hyp_7224
    _ = Fintype.card w.D * sc.T := by rw [Finset.sum_const, Finset.card_univ, galois_finrank_card_ne_zero_lem w, nsmul_eq_mul]

theorem ideal_exists_of_prime_lem (R : ArtinGaloisNs36 w sc c B) {m q : ℕ} [NeZero q] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c)
    (ha : ArtinGaloisNs2378 w sc c B m a) (ha' : ArtinGaloisNs2378 w sc c B m a') (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    0 ≤ sumDef_634 m a a ∧ sumDef_634 m a a ≤ Fintype.card w.D * sc.T ∧ 0 ≤ sumDef_634 m a' a' ∧
      sumDef_634 m a' a' ≤ Fintype.card w.D * sc.T ∧
      |norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) - √(sumDef_634 m a a)| ≤ sc.e ∧ |norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q X) - √(sumDef_634 m a' a')| ≤ sc.e ∧
      0 ≤ artinGaloisDef_168 m a a' ∧ |dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) - √(artinGaloisDef_168 m a a')| ≤ 15 * sc.e := by
  obtain ⟨h_card_hyp_30, hIn, hn⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  obtain ⟨hst, mvpoly_poly_submodule_exists_lem_6, hg⟩ := card_ne_zero_lem_40 norm_le_lem_26 ha
  obtain ⟨hst', h_step_hyp_37802, hg'⟩ := card_ne_zero_lem_40 norm_le_lem_26 ha'
  have hx := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha hq hX
  have hx' := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha' hq hX
  have artin_galois_ne_lem_14 : ∀ P ∈ (CoreArithmeticNs3364.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n),
      w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n (CoreArithmeticNs3364.depth sc m).τ E (fun _ => w.artinGaloisDef_1058 1 X) := by
    intro P hP
    have h := ArtinGaloisNs2488.prime_zmod_eventually_lem hc ha hq hX P hP
    rw [← hn] at h
    obtain ⟨E, val_fld_2826, val_fld_1674⟩ := h
    exact ⟨E, val_fld_2826, fun α τ' => (val_fld_1674 α τ').trans (show sc.τ / 4 ≤ sc.τ by linarith [sc.core_arithmetic_lt_lem_244])⟩
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (a i.2) := fun i => by rw [hn]; exact hst i.2
  have hA' : ∀ i : Unit × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (a' i.2) := fun i => by rw [hn]; exact hst' i.2
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := artin_galois_prop_of_zmod_lem_2 (CoreArithmeticNs3364.depth sc m) h_card_hyp_30 hIn hA hA' (fun i => mvpoly_poly_submodule_exists_lem_6 i.2)
    (fun i => h_step_hyp_37802 i.2) hx hx' artin_galois_ne_lem_14
  have eA : ∑ i : Unit × (L ≃ₐ[ℚ] L), sumIntegralDef (CoreArithmeticNs3364.depth sc m).n (a i.2) (a i.2) = sumDef_634 m a a := by
    rw [hn, card_sum_eq_lem_16 (fun τ => sumIntegralDef m (a τ) (a τ))]; rfl
  have matrix_linear_le_lem_188 : ∑ i : Unit × (L ≃ₐ[ℚ] L), sumIntegralDef (CoreArithmeticNs3364.depth sc m).n (a' i.2) (a' i.2) = sumDef_634 m a' a' := by
    rw [hn, card_sum_eq_lem_16 (fun τ => sumIntegralDef m (a' τ) (a' τ))]; rfl
  have coreArithmeticDef_430 : ∑ i : Unit × (L ≃ₐ[ℚ] L), (sumIntegralDef (CoreArithmeticNs3364.depth sc m).n (a i.2) (a i.2) +
      sumIntegralDef (CoreArithmeticNs3364.depth sc m).n (a' i.2) (a' i.2) - 2 * sumIntegralDef (CoreArithmeticNs3364.depth sc m).n (a i.2) (a' i.2)) =
      artinGaloisDef_168 m a a' := by
    rw [hn, card_sum_eq_lem_16 (fun τ => sumIntegralDef m (a τ) (a τ) + sumIntegralDef m (a' τ) (a' τ) -
      2 * sumIntegralDef m (a τ) (a' τ))]
    unfold artinGaloisDef_168 sumDef_634
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [eA] at h1 h3
  rw [matrix_linear_le_lem_188] at h2 h4
  rw [coreArithmeticDef_430] at h5 core_arithmetic_eq_lem_23628
  exact ⟨h1, hg, h2, hg', h3, h4, h5, core_arithmetic_eq_lem_23628⟩

theorem abs_le_lem_994 {u N e T : ℝ} (hu : 0 ≤ u) (h : |u - √N| ≤ e) (hN : 0 ≤ N) (h_step_hyp_44056 : N ≤ T ^ 2 / 4) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |u ^ 2 - N| ≤ e * (T + 1) := by
  have hs : √N ≤ T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  have hs0 := Real.sqrt_nonneg N
  have hsq := Real.sq_sqrt hN
  rw [abs_le] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hfac : u ^ 2 - N = (u - √N) * (u + √N) := by linear_combination hsq
  rw [hfac]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 (add_nonneg hu hs0)]

theorem card_le_lem_578 {m : ℕ} {a : ConvexMeasureNs884 L} (ha : ArtinGaloisNs2378 w sc c B m a) : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨-, -, g, ⟨-, -, -, prop_fld_2202⟩, -, -⟩ := ha
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hT := sc.artin_galois_le_lem_1846
  rcases le_or_gt w.artinGaloisDef_1328 25 with h | h
  · linarith
  · have h2 : w.artinGaloisDef_1328 ^ 2 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith

theorem det_ne_zero_lem_178 (R : ArtinGaloisNs36 w sc c B) {m q : ℕ} [NeZero q] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c)
    (ha : ArtinGaloisNs2378 w sc c B m a) (ha' : ArtinGaloisNs2378 w sc c B m a') (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    |norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ^ 2 - sumDef_634 m a a| ≤ sc.e * (sc.T + 1) ∧
      |norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q X) ^ 2 - sumDef_634 m a' a'| ≤ sc.e * (sc.T + 1) ∧
      |dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) ^ 2 - artinGaloisDef_168 m a a'| ≤ 15 * sc.e * (2 * sc.T + 3) ∧
      dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) ≤ √(artinGaloisDef_168 m a a') + 15 * sc.e ∧ sumDef_634 m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨matrixLinearDef_936, artinGaloisDef_1138, h_step_hyp_38706, h_step_hyp_20150, n1, polynomial_rings_not_lem_24, d0, d1⟩ := ideal_exists_of_prime_lem R hc norm_le_lem_26 ha ha' hq hX
  have h4 := card_le_lem_578 ha
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.zmod_ne_lem_36
  have h_mem_hyp_2742 : sumDef_634 m a a ≤ sc.T ^ 2 / 4 := by nlinarith
  have hNB : sumDef_634 m a' a' ≤ sc.T ^ 2 / 4 := by nlinarith
  have s1 := abs_le_lem_994 (convex_measure_eq_zero_lem_728 _) n1 matrixLinearDef_936 h_mem_hyp_2742 he.le (by linarith) hT
  have s2 := abs_le_lem_994 (convex_measure_eq_zero_lem_728 _) polynomial_rings_not_lem_24 h_step_hyp_38706 hNB he.le (by linarith) hT
  have hsA : √(sumDef_634 m a a) ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have hsB : √(sumDef_634 m a' a') ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have h_eq_hyp_6180 : dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) ≤ norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q X) := by
    have := dist_triangle (R.matrix_linear_exists_lem_470 a q X) 0 (R.matrix_linear_exists_lem_470 a' q X)
    rw [dist_comm 0 (R.matrix_linear_exists_lem_470 a' q X)] at this
    exact this
  rw [abs_le] at n1 polynomial_rings_not_lem_24 d1
  have h_eq_hyp_5872 : √(artinGaloisDef_168 m a a') ≤ sc.T + 1 := by linarith
  have h_mem_hyp_3828 : artinGaloisDef_168 m a a' ≤ (2 * sc.T + 2) ^ 2 / 4 := by
    calc artinGaloisDef_168 m a a' = √(artinGaloisDef_168 m a a') ^ 2 := (Real.sq_sqrt d0).symm
      _ ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h_eq_hyp_5872 2
      _ = (2 * sc.T + 2) ^ 2 / 4 := by ring
  have witt_subspace_eq_lem_2272 := abs_le_lem_994 dist_nonneg (abs_le.2 d1) d0 h_mem_hyp_3828 (by linarith) (by linarith) (by linarith)
  refine ⟨s1, s2, ?_, by linarith, artinGaloisDef_1138⟩
  calc |dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) ^ 2 - artinGaloisDef_168 m a a'| ≤ 15 * sc.e * (2 * sc.T + 2 + 1) := witt_subspace_eq_lem_2272
    _ = 15 * sc.e * (2 * sc.T + 3) := by ring

theorem abs_le_lem_436 (R : ArtinGaloisNs36 w sc c B) {m q : ℕ} [NeZero q] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c)
    (norm_le_lem_26 : 2 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (ha' : ArtinGaloisNs2378 w sc c B m a') (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q}
    (hX : MatrixLinearNs1134 X) : |tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) - sumDef_634 m a a'| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272, -, -⟩ := det_ne_zero_lem_178 R hc norm_le_lem_26 ha ha' hq hX
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have hip : tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) = (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ^ 2 + norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q X) ^ 2 -
      dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) ^ 2) / 2 := rfl
  have hG : sumDef_634 m a a' = (sumDef_634 m a a + sumDef_634 m a' a' - artinGaloisDef_168 m a a') / 2 := by unfold artinGaloisDef_168; ring
  rw [hip, hG]
  rw [abs_le] at s1 s2 witt_subspace_eq_lem_2272 ⊢
  have norm_le_lem_540 : 16 * sc.T + 24 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left norm_le_lem_540 he.le
  constructor <;> nlinarith

theorem card_le_lem_448 (R : ArtinGaloisNs36 w sc c B) {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c)
    (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  obtain ⟨s1, -, -, -, artinGaloisDef_1138⟩ := det_ne_zero_lem_178 R hc norm_le_lem_26 ha ha hq hX
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.tot_deg_le_lem_36 (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith)] at this
  have he1 : sc.e ≤ 1 / 100 := sc.zmod_ne_lem_36
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  rw [abs_le] at s1
  nlinarith

theorem card_prop_lem_98 (R : ArtinGaloisNs36 w sc c B) {m q : ℕ} [NeZero q] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c)
    (ha : ArtinGaloisNs2378 w sc c B m a) (ha' : ArtinGaloisNs2378 w sc c B m a') (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q}
    (hX : MatrixLinearNs1134 X) : dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) ^ 2 ≤ artinGaloisDef_168 m a a' + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, witt_subspace_eq_lem_2272, -, -⟩ := det_ne_zero_lem_178 R hc norm_le_lem_26 ha ha' hq hX
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have norm_le_lem_540 : 30 * sc.T + 45 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left norm_le_lem_540 he.le
  rw [abs_le] at witt_subspace_eq_lem_2272
  nlinarith

theorem artin_galois_le_lem_3030 (R : ArtinGaloisNs36 w sc c B) {m q : ℕ} [NeZero q] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c)
    (ha : ArtinGaloisNs2378 w sc c B m a) (ha' : ArtinGaloisNs2378 w sc c B m a') (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q}
    (hX : MatrixLinearNs1134 X) : dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) ≤ √(artinGaloisDef_168 m a a') + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, -, witt_subspace_eq_lem_3180, -⟩ := det_ne_zero_lem_178 R hc norm_le_lem_26 ha ha' hq hX
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have norm_le_lem_540 : 15 ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left norm_le_lem_540 he.le]

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2780
