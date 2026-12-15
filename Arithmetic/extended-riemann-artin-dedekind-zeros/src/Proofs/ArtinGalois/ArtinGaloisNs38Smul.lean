module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.QuantitativeConvexMeasureLePart4
public import Proofs.ArtinGalois.FieldCardLt
public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem CoreArithmeticNs3040.smul {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : CoreArithmeticNs3040 w ω y x e δ) {c : ℝ≥0} (hc : 1 ≤ c) :
    CoreArithmeticNs3040 w ω (c • y) (fun P => c • x P) (c * e) (c * δ) := by
  obtain ⟨g, hg0, IsSumExistsPred28, hm⟩ := h
  have hm' := hm
  unfold ConvexMeasureNs10.ConvexMeasureNs2124 at hm'
  have hδ : 0 ≤ δ := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hm'
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left IsSumExistsPred28 hc0
  · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hm (by nlinarith) fun P _ hP => ?_
    show dist (w.zmodZmodDef P (c • y)) (c • x P) ≤ c * g P + c * δ
    rw [w.matrix_linear_eq_lem_886 P c y, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have := mul_le_mul_of_nonneg_left hP hc0
    linarith

theorem CoreArithmeticNs3040.artin_galois_eq_of_prime_lem_94 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : CoreArithmeticNs3040 w ω y x e δ) (hδ : 0 ≤ δ) {c : ℝ≥0} (hc : c ≤ 1) :
    CoreArithmeticNs3040 w ω (c • y) (fun P => c • x P) (c * e) δ := by
  obtain ⟨g, hg0, IsSumExistsPred28, hm⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left IsSumExistsPred28 hc0
  · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.zmodZmodDef P (c • y)) (c • x P) ≤ c * g P + δ
    rw [w.matrix_linear_eq_lem_886 P c y, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have h1 := mul_le_mul_of_nonneg_left hP hc0
    have h2 : (c : ℝ) * δ ≤ δ := mul_le_of_le_one_left hδ hc1
    linarith

theorem CoreArithmeticNs3040.move {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η : ℝ} (h : CoreArithmeticNs3040 w ω y x e δ) (hη : 0 ≤ η) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) :
    CoreArithmeticNs3040 w ω y x' (e + η) δ := by
  obtain ⟨g, hg0, IsSumExistsPred28, hm⟩ := h
  refine ⟨fun P => g P + η, fun P => add_nonneg (hg0 P) hη, ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (g P + η) = ∑ P ∈ ω.S, ω.w P * g P + η := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.artin_galois_eq_of_sum_lem_26, one_mul]
    rw [e1]
    linarith
  · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hm le_rfl fun P hP hd => ?_
    show dist (w.zmodZmodDef P y) (x' P) ≤ g P + η + δ
    have h1 := dist_triangle (w.zmodZmodDef P y) (x P) (x' P)
    have h2 := hx P hP
    have h3 : dist (w.zmodZmodDef P y) (x P) ≤ g P + δ := hd
    linarith

theorem CoreArithmeticNs3040.ideal_exists_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : CoreArithmeticNs3040 w ω y x e δ) (MatrixLinearNs2220 : WittSubspaceNs122) (h_sum_hyp_130 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      CoreArithmeticNs3040 w ω y' (fun P => ArtinDedekindLSeries.ArtinGaloisNs38.ideal_exists_lem (w.A.res P) MatrixLinearNs2220 ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  exact artin_galois_eq_of_prime_lem_36 hreg hy hR hB h MatrixLinearNs2220 h_sum_hyp_130 h_lt_hyp_82

theorem CoreArithmeticNs3040.artin_galois_prop_of_prime_lem_22 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 6) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : CoreArithmeticNs3040 w ω y x e δ) (l : List (WittSubspaceNs122 × ℝ≥0)) (hl : (l.length : ℝ) ≤ S)
    (h_sum_hyp_130 : ∀ b ∈ l, norm_integral_eq_of_measurable_lem (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S)
    (h_coeff_nat_deg_eq_hyp_2 : B + l.length * S ^ 30 ≤ G) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + l.length * S ^ 4) (B + l.length * S ^ 30) ∧
      CoreArithmeticNs3040 w ω y' (fun P => l.foldr (fun b z => ArtinDedekindLSeries.ArtinGaloisNs38.ideal_exists_lem (w.A.res P) b.1 b.2 z) (x P)) e
        (δ + l.length * S⁻¹ ^ 12) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  induction l with
  | nil =>
    refine ⟨y, ?_, ?_⟩
    · simpa using hy
    · simpa using h
  | cons b l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl h_coeff_nat_deg_eq_hyp_2 ⊢
    have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have h_le_hyp_14602 : (0 : ℝ) ≤ S ^ 30 := by positivity
    have e0 : ((l.length : ℝ) + 1) * S ^ 30 = l.length * S ^ 30 + S ^ 30 := by ring
    obtain ⟨core_arithmetic_le_lem_1694, hy1, hc1⟩ := ih (by linarith) (fun c hc => h_sum_hyp_130 c (List.mem_cons_of_mem b hc)) (by linarith)
    have hR1 : R + l.length * S ^ 4 ≤ S ^ 7 := by
      have h5 := mul_le_mul_of_nonneg_right (by linarith : (l.length : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 4)
      have matrix_linear_eq_lem_8308 : S * S ^ 4 = S ^ 5 := by ring
      have h_le_hyp_344 : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_le_hyp_11184 := mul_le_mul_of_nonneg_right (by linarith [hreg.1.1] : (2 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 6)
      have h_eq_hyp_5750 : S * S ^ 6 = S ^ 7 := by ring
      linarith
    obtain ⟨y2, hy2, norm_le_lem_26⟩ := artin_galois_eq_of_prime_lem_36 hreg hy1 hR1 (by linarith) hc1 b.1 (h_sum_hyp_130 b List.mem_cons_self).1
      (h_sum_hyp_130 b List.mem_cons_self).2
    refine ⟨y2, hy2.mono (le_of_eq (by ring)) (le_of_eq (by ring)), ?_⟩
    have matrix_linear_eq_lem_9940 : δ + ((l.length : ℝ) + 1) * S⁻¹ ^ 12 = δ + l.length * S⁻¹ ^ 12 + S⁻¹ ^ 12 := by ring
    rw [matrix_linear_eq_lem_9940]
    exact norm_le_lem_26

theorem prime_zmod_mem_lem_2 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} {B e : ℝ} (h : w.ConvexMeasureNs1088 ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → towerBound → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (tau_2 S) (E P) V) →
        CoreArithmeticNs3040 w ω y (fun P => w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hd⟩ := h
  refine ⟨y, hy, fun E hE => ⟨f, core_arithmetic_eq_zero_lem_46, hfe, ConvexMeasureNs10.matrix_linear_eq_lem_1110 ω fun P hP => ?_⟩⟩
  show dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) ≤ f P + 0
  rw [add_zero]
  exact hd P hP (E P) (hE P hP)

private theorem artin_galois_eq_of_prime_lem_138 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (y : w.A.M.F) :
    w.zmodZmodDef P (Ext.ArtinGaloisNs1344.prodDef_38 w.toExt y) = w.A.primeDef_126 P y := by
  rw [w.artin_galois_eq_of_prime_lem_52 hP]
  apply FilteredRingGrading.ext
  funext a
  simp only [ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466, Ext.ArtinGaloisNs1344.prodDef_38, MatrixLinearNs110.convex_measure_eq_lem_2754]
  rw [w.artin_galois_eq_lem_5446, w.prop_fld_58 (w.convexMeasureDef_482 P hP).1.P (w.convexMeasureDef_482 P hP).2 (w.convexMeasureDef_482 P hP).1.ι]
  rfl

theorem prime_zmod_mem_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} (hω : w.ArtinGaloisNs846 ω) {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → ℤ} {B e : ℝ}
    (h : w.combinatoricsGraphDef_32.ConvexMeasureNs1088 ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → towerBound → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, AnalyticZeroFree.CombinatoricsGraphNs150 (tau_2 S) (E P) V) →
        CoreArithmeticNs3040 w ω y (fun P => w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hd⟩ := h
  refine ⟨Ext.ArtinGaloisNs1344.prodDef_38 w.toExt y, ⟨Ext.ArtinGaloisNs1344.convex_measure_eq_lem_1406 w.toExt hy.fin, ?_, ?_, ?_⟩,
    fun E hE => ⟨f, core_arithmetic_eq_zero_lem_46, hfe, ConvexMeasureNs10.matrix_linear_eq_lem_1110 ω fun P hP => ?_⟩⟩
  · rw [← hy.mean]
    exact FilteredRingGrading.convex_measure_eq_lem_2214 (w.ext Unit) (fun U => Ext.ArtinGaloisNs1344.combinatorics_graph_eq_of_finrank_lem_6 w.toExt U)
      (Ext.ArtinGaloisNs1344.artin_galois_eq_lem_128 w.toExt) y
  · exact (MatrixLinearNs370.convex_measure_prop_lem_1216 (w.ext Unit) (fun U => Ext.ArtinGaloisNs1344.combinatorics_graph_eq_of_finrank_lem_6 w.toExt U)
      (Ext.ArtinGaloisNs1344.artin_galois_eq_lem_128 w.toExt) (δ := 0)).1 hy.range
  · rw [Ext.ArtinGaloisNs1344.artin_galois_eq_lem_2938 w.toExt hy.fin]
    exact hy.ht
  · show dist (w.zmodZmodDef P (Ext.ArtinGaloisNs1344.prodDef_38 w.toExt y)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) ≤ f P + 0
    rw [add_zero]
    convert hd P hP (E P) (hE P hP) using 2
    congr 1
    exact artin_galois_eq_of_prime_lem_138 w (hω hP) y

end ArtinDedekindLSeries.ArtinGaloisNs38
