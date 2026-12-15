module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

theorem combinatorics_graph_eq_lem_4698 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (c : ℝ≥0) (s : Finset ι)
    (u : ι → X) : c • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => c • u i := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, convex_measure_eq_lem_5054, ih]

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232)

theorem sum_mem_lem_1568 {ι : Type} (s : Finset ι) (u : ι → w.A.M.F) :
    (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = ∑ i ∈ s, (u i).integrable_integral_eq_of_tendsto_lem := by
  have key : ∀ l : List w.A.M.F, (l.foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = (l.map FilteredRingGrading.integrable_integral_eq_of_tendsto_lem).sum := by
    intro l
    induction l with
    | nil => simpa using FilteredRingGrading.convex_measure_eq_zero_lem_854
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, FilteredRingGrading.convex_measure_eq_lem_1062, ih]
  unfold core_arithmetic_prop_lem_1546
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem combinatorics_graph_eq_of_prime_zmod_lem_6 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (c : ℝ≥0)
    {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    w.cone_2 P n (fun m μ => c * a m μ) E = c • w.cone_2 P n a E := by
  unfold CombinatoricsGraphNs232.cone_2
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, Cone.artin_galois_mem_lem_746 (w.sys P h7) ha c hE, Core.convex_measure_eq_zero_lem_566]
  · exact (CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c).symm

theorem SchemesCurvesNs116.smul {σ : Type} [Fintype σ] [DecidableEq σ] {ω : ConvexMeasureNs10} {n : ℕ} {ε e τ : ℝ}
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α)) {V : σ → towerBound → ℤ} {x : w.A.M.F}
    (h : w.SchemesCurvesNs116 ω n ε e τ a V x) (c : ℝ≥0) :
    w.SchemesCurvesNs116 ω n ε (c * e) τ (fun α m μ => c * a α m μ) V (c • x) := by
  unfold CombinatoricsGraphNs232.SchemesCurvesNs116 at h ⊢
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h le_rfl fun P _ hP E hE hτ => ?_
  have hP' := hP E hE hτ
  have h_eq_hyp_4118 : ∀ α, MatrixLinearNs1134 (E α) := (convex_measure_iff_lem_316.1 hE).1
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem at hP' ⊢
  have prod_prop_lem : (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P n (fun m μ => c * a α m μ) (E α)) =
      c • core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P n (a α) (E α) := by
    rw [combinatorics_graph_eq_lem_4698]
    congr 1
    funext α
    exact w.combinatorics_graph_eq_of_prime_zmod_lem_6 P (ha α) c (h_eq_hyp_4118 α)
  rw [MatrixLinearNs110.convex_measure_eq_lem_6320, prod_prop_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem combinatorics_graph_prop_of_card_zmod_lem_6 {σ : Type} [Fintype σ] [DecidableEq σ] {ω : ConvexMeasureNs10} {n : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.ArtinGaloisNs814 ω (q α) n (a α) R B e τ ε) (ha : ∀ α, ConvexMeasureNs1910 n (a α))
    (U : ∀ α, towerBound → ZMod (q α)) (hU : ∀ α, MatrixLinearNs1134 (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ ω.Λ) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)).integrable_integral_eq_of_tendsto_lem = 0 ∧
    (∃ y, IsRat w.d y (2 * (N * (R + 2))) (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.SchemesCurvesNs116 ω n (N * ε + δ) (41 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => core_arithmetic_iff_lem_206 (U α)) y) ∧
    w.SchemesCurvesNs116 ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => core_arithmetic_iff_lem_206 (U α)) (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)) := by
  have hs : (Finset.univ : Finset σ).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω
    (fun α _ => (J α).mean (U α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card σ : ℝ) ≤ N := by exact_mod_cast hN
  have h_eq_hyp_8354 : (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [w.sum_mem_lem_1568]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [FilteredRingGrading.integral_le_lem_12, (J α).mean (U α) (hU α), mul_zero]
  have h_step_hyp_38256 := ω.matrix_linear_mem_lem_1724 Finset.univ (fun _ => ε)
    (fun α P => ∀ E : towerBound → ZMod ((P : ℕ) ^ n), ConvexMeasureNs634 τ E (core_arithmetic_iff_lem_206 (U α)) →
      dist (w.A.primeDef_126 P ((J α).Y (U α))) (w.cone_2 P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have h_step_hyp_34028 : ∑ _α : σ, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have h_step_hyp_20156 : w.SchemesCurvesNs116 ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => core_arithmetic_iff_lem_206 (U α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold CombinatoricsGraphNs232.SchemesCurvesNs116
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 _ h_step_hyp_38256 hcomm) h_step_hyp_34028 fun P _ hP E hE hτ => ?_
    obtain ⟨hn, hc'⟩ := hP
    have h_eq_hyp_4118 : ∀ α, MatrixLinearNs1134 (E α) := (convex_measure_iff_lem_316.1 hE).1
    unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem
    have h_abs_hyp_36 : ∀ α, dist (c α • w.A.primeDef_126 P ((J α).Y (U α)))
        (w.cone_2 P n (fun m μ => c α * a α m μ) (E α)) ≤ e := by
      intro α
      rw [w.combinatorics_graph_eq_of_prime_zmod_lem_6 P (ha α) (c α) (h_eq_hyp_4118 α), CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      have h1 := hn α (Finset.mem_univ α) (E α) ⟨h_eq_hyp_4118 α, hτ α⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.A.primeDef_126 P ((J α).Y (U α)))
        (w.cone_2 P n (fun m μ => c α * a α m μ) (E α)) ≤ N * e := by
      calc _ ≤ ∑ _α : σ, e := Finset.sum_le_sum fun α _ => h_abs_hyp_36 α
        _ = Fintype.card σ * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)))
          (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P n (fun m μ => c α * a α m μ) (E α))
        ≤ dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)))
            (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.A.primeDef_126 P ((J α).Y (U α))) +
          dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • w.A.primeDef_126 P ((J α).Y (U α)))
            (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P n (fun m μ => c α * a α m μ) (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((sum_le_lem_206 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_eq_hyp_8354, ?_, h_step_hyp_20156⟩
  obtain ⟨y, hy, h_step_hyp_37684⟩ := happ
  refine ⟨y, hy, h_step_hyp_37684, ?_⟩
  unfold CombinatoricsGraphNs232.SchemesCurvesNs116 at h_step_hyp_20156 ⊢
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_step_hyp_20156 le_rfl fun P _ hP E hE hτ => ?_
  calc dist (w.A.primeDef_126 P y) (w.ideal_mem_of_mvpoly_poly_lem P n (fun α m μ => c α * a α m μ) E)
      ≤ dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)))
          (w.ideal_mem_of_mvpoly_poly_lem P n (fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) :=
        add_le_add ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2554 P _ _).trans h_step_hyp_37684) (hP E hE hτ)
    _ = 41 * N * e + δ := by ring

theorem combinatorics_graph_prop_of_card_zmod_lem_4 {σ : Type} [Fintype σ] [DecidableEq σ] (sc : CoreArithmeticNs3364) {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.ArtinGaloisNs814 sc.ω (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, ConvexMeasureNs1910 sc.n (a α))
    (U : ∀ α, towerBound → ZMod (q α)) (hU : ∀ α, MatrixLinearNs1134 (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_step_hyp_34028 : N * ε + δ ≤ 1 / 10) (h_sum_hyp_8 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_step_hyp_18880 : N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.ArtinGaloisNs2986 sc (fun α m μ => c α * a α m μ) (fun α => core_arithmetic_iff_lem_206 (U α)) (core_arithmetic_prop_lem_1546 Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨h_eq_hyp_8354, ⟨y, hy, h_step_hyp_37684, _⟩, h_step_hyp_20156⟩ :=
    w.combinatorics_graph_prop_of_card_zmod_lem_6 J ha U hU c hc hN hN1 hR hB he he1 hε hδ hΛ
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg val_fld_4070 he.le
  unfold CombinatoricsGraphNs232.ArtinGaloisNs2986
  refine ⟨h_eq_hyp_8354, ⟨y, hy.mono hG h_step_hyp_18880, by linarith⟩, ?_⟩
  unfold CombinatoricsGraphNs232.SchemesCurvesNs116 at h_step_hyp_20156
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_step_hyp_20156 h_step_hyp_34028 fun P _ hP E hE h_le_hyp_5570 => ?_
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem at hP
  exact (hP E hE fun α => (h_le_hyp_5570 α).trans hτ).trans (by linarith)

end CombinatoricsGraphNs232

end AnalyticZeroFree
