module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

private theorem artin_galois_eq_lem_6444 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (c : ℝ≥0)
    (s : Finset ι) (u : ι → X) : c • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => c • u i := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, convex_measure_eq_lem_5054, ih]

private theorem artin_galois_eq_of_prime_zmod_lem_60 (polynomial_rings_lt_lem_158 : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ConvexMeasureNs1910 n a) (c : ℝ≥0) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    polynomial_rings_lt_lem_158.cone_2 P n (fun m μ => c * a m μ) E = c • polynomial_rings_lt_lem_158.cone_2 P n a E := by
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.cone_2
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, AnalyticZeroFree.Cone.artin_galois_mem_lem_746 (polynomial_rings_lt_lem_158.sys P h7) ha c hE, Core.convex_measure_eq_zero_lem_566]
  · exact (CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c).symm

private theorem artin_galois_eq_lem_9414 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (c : ℝ≥0) :
    ConvexMeasureNs1910 n fun m μ => c * a m μ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun m => (hm m).const_mul c, ⟨c * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) c.2⟩,
    fun m μ => mul_le_mul_of_nonneg_left (hmono m μ) c.2, fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

private theorem sum_mem_lem_892 (n : ℕ) : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem sum_mem_lem_1568 {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) :
    (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = ∑ i ∈ s, (u i).integrable_integral_eq_of_tendsto_lem := by
  have key : ∀ l : List w.W.M.F, (l.foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = (l.map FilteredRingGrading.integrable_integral_eq_of_tendsto_lem).sum := by
    intro l
    induction l with
    | nil => simpa using FilteredRingGrading.convex_measure_eq_zero_lem_854
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, FilteredRingGrading.convex_measure_eq_lem_1062, ih]
  unfold core_arithmetic_prop_lem_1546
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem SchemesCurvesNs116.smul {ν : Type} [Fintype ν] [DecidableEq ν] {ω : ConvexMeasureNs10} {n : ℕ} {ε e τ : ℝ}
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, ConvexMeasureNs1910 n (a i)) {V : ν → towerBound → 𝓞 L} {x : w.W.M.F}
    (h : w.SchemesCurvesNs116 ω n ε e τ a V x) (c : ℝ≥0) :
    w.SchemesCurvesNs116 ω n ε (c * e) τ (fun i m μ => c * a i m μ) V (c • x) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  unfold CombinatoricsGraphNs232.SchemesCurvesNs116 at h ⊢
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h le_rfl fun P _ hP E hE => ?_
  have hP' := hP E hE
  have h_eq_hyp_4118 : ∀ i, MatrixLinearNs1134 (E i) := (convex_measure_iff_lem_316.1 hE.1).1
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem at hP' ⊢
  have prod_prop_lem : (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n (fun m μ => c * a i m μ) (E i)) =
      c • core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n (a i) (E i) := by
    rw [artin_galois_eq_lem_6444]
    congr 1
    funext i
    exact artin_galois_eq_of_prime_zmod_lem_60 w.combinatoricsGraphDef_32 P (ha i) c (h_eq_hyp_4118 i)
  rw [w.matrix_linear_eq_lem_886, prod_prop_lem]
  erw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem combinatorics_graph_prop_of_card_zmod_lem_6 {ν : Type} [Fintype ν] [DecidableEq ν] {ω : ConvexMeasureNs10} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 ω i.2 (q i.1) n (a i) R B e τ ε) (ha : ∀ i, ConvexMeasureNs1910 n (a i))
    (U : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (hU : ∀ α, MatrixLinearNs1134 (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.ArtinGaloisNs846 ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.artinGaloisDef_1328 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • (J i).Y (U i.1)).integrable_integral_eq_of_tendsto_lem = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.artinGaloisDef_1328 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • (J i).Y (U i.1)) ≤ 20 * N * e ∧
      w.SchemesCurvesNs116 ω n (N * ε + δ) (41 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.artinGaloisDef_1058 1 (U α)) y) ∧
    w.SchemesCurvesNs116 ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.artinGaloisDef_1058 1 (U α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  have hs : (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ hs hN1 (fun i => (J i).Y (U i.1)) c ω hω
    (fun i _ => CombinatoricsGraphNs232.ArtinGaloisNs814.integrable_integral_eq_of_tendsto_lem w (J i) (hU i.1)) (fun i _ => (J i).approx (U i.1) (hU i.1)) (fun i _ => hc i)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ N := by exact_mod_cast hN
  have h_eq_hyp_8354 : (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • (J i).Y (U i.1)).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [w.sum_mem_lem_1568]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [FilteredRingGrading.integral_le_lem_12, CombinatoricsGraphNs232.ArtinGaloisNs814.integrable_integral_eq_of_tendsto_lem w (J i) (hU i.1), mul_zero]
  have core_arithmetic_le_lem_1142 : ∀ i ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), ω.ConvexMeasureNs2124 ε fun P => ∀ E : towerBound → ZMod ((P : ℕ) ^ n),
      w.ConvexMeasureNs1418 P n τ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem i.2) (U i.1 o)) →
        dist (w.zmodZmodDef P ((J i).Y (U i.1))) (w.combinatoricsGraphDef_32.cone_2 P n (a i) E) ≤ e :=
    fun i _ => (J i).names (U i.1) (hU i.1)
  have h_step_hyp_38256 := ω.matrix_linear_mem_lem_1724 Finset.univ (fun _ => ε) _ core_arithmetic_le_lem_1142
  have h_step_hyp_34028 : ∑ _i : ν × (L ≃ₐ[ℚ] L), ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hcard hε) δ
  have h_step_hyp_20156 : w.SchemesCurvesNs116 ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.artinGaloisDef_1058 1 (U α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • (J i).Y (U i.1)) := by
    unfold CombinatoricsGraphNs232.SchemesCurvesNs116
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 _ h_step_hyp_38256 hcomm) h_step_hyp_34028 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have h_eq_hyp_4118 : ∀ i, MatrixLinearNs1134 (E i) := by
      letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      exact (convex_measure_iff_lem_316.1 hE.1).1
    unfold AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem
    have h_abs_hyp_36 : ∀ i, dist (c i • w.zmodZmodDef P ((J i).Y (U i.1)))
        (w.combinatoricsGraphDef_32.cone_2 P n (fun m μ => c i * a i m μ) (E i)) ≤ e := by
      intro i
      rw [artin_galois_eq_of_prime_zmod_lem_60 w.combinatoricsGraphDef_32 P (ha i) (c i) (h_eq_hyp_4118 i)]
      erw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      have hpr : card_abs_prod_le_lem (fun o => E i o ≠ w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem i.2) (U i.1 o))) ≤ τ := by
        have h := hE.2 i.1 i.2
        simp only [← w.artin_galois_eq_lem_4820] at h
        exact h
      have h1 := hn i (Finset.mem_univ i) (E i) ⟨h_eq_hyp_4118 i, hpr⟩
      have h2 : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ i, dist (c i • w.zmodZmodDef P ((J i).Y (U i.1)))
        (w.combinatoricsGraphDef_32.cone_2 P n (fun m μ => c i * a i m μ) (E i)) ≤ N * e := by
      calc _ ≤ ∑ _i : ν × (L ≃ₐ[ℚ] L), e := Finset.sum_le_sum fun i _ => h_abs_hyp_36 i
        _ = Fintype.card (ν × (L ≃ₐ[ℚ] L)) * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • (J i).Y (U i.1)))
          (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n (fun m μ => c i * a i m μ) (E i))
        ≤ dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • (J i).Y (U i.1)))
            (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • w.zmodZmodDef P ((J i).Y (U i.1))) +
          dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • w.zmodZmodDef P ((J i).Y (U i.1)))
            (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n (fun m μ => c i * a i m μ) (E i)) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((sum_le_lem_206 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_eq_hyp_8354, ?_, h_step_hyp_20156⟩
  obtain ⟨y, hy, h_step_hyp_37684⟩ := happ
  refine ⟨y, hy, h_step_hyp_37684, ?_⟩
  unfold CombinatoricsGraphNs232.SchemesCurvesNs116 at h_step_hyp_20156 ⊢
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_step_hyp_20156 le_rfl fun P _ hP E hE => ?_
  calc dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun i m μ => c i * a i m μ) E)
      ≤ dist (w.zmodZmodDef P y) (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • (J i).Y (U i.1))) +
        dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • (J i).Y (U i.1)))
          (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun i m μ => c i * a i m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.prime_le_lem_62 P _ _).trans h_step_hyp_37684) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem combinatorics_graph_prop_of_card_zmod_lem_4 {ν : Type} [Fintype ν] [DecidableEq ν] (sc : CoreArithmeticNs3364) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω i.2 (q i.1) sc.n (a i) R B e τ ε) (ha : ∀ i, ConvexMeasureNs1910 sc.n (a i))
    (U : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (hU : ∀ α, MatrixLinearNs1134 (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.ArtinGaloisNs846 sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.artinGaloisDef_1328 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_step_hyp_34028 : N * ε + δ ≤ 1 / 10) (h_sum_hyp_8 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_step_hyp_18880 : N * B + w.artinGaloisDef_1328 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.ArtinGaloisNs2986 sc (fun i m μ => c i * a i m μ) (fun α => w.artinGaloisDef_1058 1 (U α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  obtain ⟨h_eq_hyp_8354, ⟨y, hy, h_step_hyp_37684, _⟩, h_step_hyp_20156⟩ :=
    w.combinatorics_graph_prop_of_card_zmod_lem_6 J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg val_fld_4070 he.le
  unfold CombinatoricsGraphNs232.ArtinGaloisNs2986
  refine ⟨h_eq_hyp_8354, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans h_step_hyp_18880⟩, by linarith⟩, ?_⟩
  unfold CombinatoricsGraphNs232.SchemesCurvesNs116 at h_step_hyp_20156
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_step_hyp_20156 h_step_hyp_34028 fun P _ hP E hE => ?_
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

open Classical in
theorem artin_galois_eq_of_prime_zmod_lem_4 {ν : Type} [Fintype ν] (β : (L ≃ₐ[ℚ] L)) (P : Nat.Primes) (n : ℕ)
    {b : ν → ℕ → ℝ → ℝ≥0} (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 fun o i => E i o) :
    w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (artinGaloisDef_706 β b) E = core_arithmetic_prop_lem_1546 Finset.univ fun α => w.combinatoricsGraphDef_32.cone_2 P n (b α) (E (α, β)) := by
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem
  have hst : ∀ i, ConvexMeasureNs1910 n (artinGaloisDef_706 β b i) := by
    intro i
    unfold artinGaloisDef_706
    split_ifs
    · exact hb _
    · exact sum_mem_lem_892 n
  rw [← w.combinatoricsGraphDef_32.convex_measure_eq_of_prime_zmod_lem_46 P n (artinGaloisDef_706 β b) hst E hE Finset.univ (fun α => (α, β))
    (fun i _ j _ h => (Prod.ext_iff.1 h).1)
    (fun i hi => by
      unfold artinGaloisDef_706
      rw [if_neg]
      intro h'
      exact hi i.1 (Finset.mem_univ _) (Prod.ext rfl h'.symm))]
  simp [artinGaloisDef_706]

theorem artin_galois_prop_of_card_lem_46 {ν : Type} [Fintype ν] [DecidableEq ν] {ω : ConvexMeasureNs10} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.ArtinGaloisNs814 ω β (q α) n (a α) R B e τ ε) (ha : ∀ α, ConvexMeasureNs1910 n (a α))
    (U : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (hU : ∀ α, MatrixLinearNs1134 (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.ArtinGaloisNs846 ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.artinGaloisDef_1328 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)).integrable_integral_eq_of_tendsto_lem = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.artinGaloisDef_1328 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.SchemesCurvesNs116 ω n (N * ε + δ) (41 * N * e + δ) τ (artinGaloisDef_706 β fun α m μ => c α * a α m μ) (fun α => w.artinGaloisDef_1058 1 (U α)) y) ∧
    w.SchemesCurvesNs116 ω n (N * ε + δ) (21 * N * e + δ) τ (artinGaloisDef_706 β fun α m μ => c α * a α m μ) (fun α => w.artinGaloisDef_1058 1 (U α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  have hs : (Finset.univ : Finset ν).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω hω
    (fun α _ => CombinatoricsGraphNs232.ArtinGaloisNs814.integrable_integral_eq_of_tendsto_lem w (J α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card ν : ℝ) ≤ N := by exact_mod_cast hN
  have h_eq_hyp_8354 : (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [w.sum_mem_lem_1568]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [FilteredRingGrading.integral_le_lem_12, CombinatoricsGraphNs232.ArtinGaloisNs814.integrable_integral_eq_of_tendsto_lem w (J α) (hU α), mul_zero]
  have h_step_hyp_38256 := ω.matrix_linear_mem_lem_1724 Finset.univ (fun _ => ε)
    (fun α P => ∀ E : towerBound → ZMod ((P : ℕ) ^ n), w.ConvexMeasureNs1418 P n τ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (U α o)) →
      dist (w.zmodZmodDef P ((J α).Y (U α))) (w.combinatoricsGraphDef_32.cone_2 P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have h_step_hyp_34028 : ∑ _α : ν, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have h_step_hyp_20156 : w.SchemesCurvesNs116 ω n (N * ε + δ) (21 * N * e + δ) τ (artinGaloisDef_706 β fun α m μ => c α * a α m μ)
      (fun α => w.artinGaloisDef_1058 1 (U α)) (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold CombinatoricsGraphNs232.SchemesCurvesNs116
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 _ h_step_hyp_38256 hcomm) h_step_hyp_34028 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have h_eq_hyp_4118 : ∀ i, MatrixLinearNs1134 (E i) := (convex_measure_iff_lem_316.1 hE.1).1
    rw [w.artin_galois_eq_of_prime_zmod_lem_4 β P n (fun α => artin_galois_eq_lem_9414 (ha α) (c α)) E hE.1]
    have h_abs_hyp_36 : ∀ α, dist (c α • w.zmodZmodDef P ((J α).Y (U α)))
        (w.combinatoricsGraphDef_32.cone_2 P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ e := by
      intro α
      rw [artin_galois_eq_of_prime_zmod_lem_60 w.combinatoricsGraphDef_32 P (ha α) (c α) (h_eq_hyp_4118 (α, β))]
      erw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      have hpr : card_abs_prod_le_lem (fun o => E (α, β) o ≠ w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (U α o))) ≤ τ := by
        have h := hE.2 α β
        simp only [← w.artin_galois_eq_lem_4820] at h
        exact h
      have h1 := hn α (Finset.mem_univ α) (E (α, β)) ⟨h_eq_hyp_4118 (α, β), hpr⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.zmodZmodDef P ((J α).Y (U α)))
        (w.combinatoricsGraphDef_32.cone_2 P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ N * e := by
      calc _ ≤ ∑ _α : ν, e := Finset.sum_le_sum fun α _ => h_abs_hyp_36 α
        _ = Fintype.card ν * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)))
          (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.combinatoricsGraphDef_32.cone_2 P n (fun m μ => c α * a α m μ) (E (α, β)))
        ≤ dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)))
            (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.zmodZmodDef P ((J α).Y (U α))) +
          dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.zmodZmodDef P ((J α).Y (U α)))
            (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.combinatoricsGraphDef_32.cone_2 P n (fun m μ => c α * a α m μ) (E (α, β))) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((sum_le_lem_206 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_eq_hyp_8354, ?_, h_step_hyp_20156⟩
  obtain ⟨y, hy, h_step_hyp_37684⟩ := happ
  refine ⟨y, hy, h_step_hyp_37684, ?_⟩
  unfold CombinatoricsGraphNs232.SchemesCurvesNs116 at h_step_hyp_20156 ⊢
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_step_hyp_20156 le_rfl fun P _ hP E hE => ?_
  calc dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (artinGaloisDef_706 β fun α m μ => c α * a α m μ) E)
      ≤ dist (w.zmodZmodDef P y) (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)))
          (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (artinGaloisDef_706 β fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.prime_le_lem_62 P _ _).trans h_step_hyp_37684) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem artin_galois_prop_of_card_lem_38 {ν : Type} [Fintype ν] [DecidableEq ν] (sc : CoreArithmeticNs3364) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.ArtinGaloisNs814 sc.ω β (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, ConvexMeasureNs1910 sc.n (a α))
    (U : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (hU : ∀ α, MatrixLinearNs1134 (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.ArtinGaloisNs846 sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.artinGaloisDef_1328 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_step_hyp_34028 : N * ε + δ ≤ 1 / 10) (h_sum_hyp_8 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_step_hyp_18880 : N * B + w.artinGaloisDef_1328 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.ArtinGaloisNs2986 sc (artinGaloisDef_706 β fun α m μ => c α * a α m μ) (fun α => w.artinGaloisDef_1058 1 (U α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨h_eq_hyp_8354, ⟨y, hy, h_step_hyp_37684, _⟩, h_step_hyp_20156⟩ :=
    w.artin_galois_prop_of_card_lem_46 J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ (τ := τ)
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg val_fld_4070 he.le
  unfold CombinatoricsGraphNs232.ArtinGaloisNs2986
  refine ⟨h_eq_hyp_8354, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans h_step_hyp_18880⟩, by linarith⟩, ?_⟩
  unfold CombinatoricsGraphNs232.SchemesCurvesNs116 at h_step_hyp_20156
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_step_hyp_20156 h_step_hyp_34028 fun P _ hP E hE => ?_
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative

