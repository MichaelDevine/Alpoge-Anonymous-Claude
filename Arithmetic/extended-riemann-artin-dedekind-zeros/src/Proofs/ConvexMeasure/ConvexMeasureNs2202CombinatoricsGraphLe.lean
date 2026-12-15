module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart15
public import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.LiftConeConvexMeasure714Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.CoreArithmetic.MatrixLinearNs2808ConvexMeasureMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs2202
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

private theorem combinatorics_graph_le_lem_1850 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] (a b : X) : norm_integral_eq_of_measurable_lem a ≤ norm_integral_eq_of_measurable_lem b + dist a b := by
  unfold norm_integral_eq_of_measurable_lem
  linarith [dist_triangle a b 0]

private theorem convex_measure_prop_lem_1492 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) {p u : w.A.M.F} {R R' B B' δ S : ℝ}
    (hp : IsRat w.d p R B) (hu : IsRat w.d u R' B') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ v, IsRat w.d v (R + R' + 8 * δ) (B + B' + 2000 * S * (2 * S / δ)) ∧ dist v (p ⊞₂ u) ≤ 8 * δ ∧
      ω.ConvexMeasureNs2124 ((B + B' + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ)) fun P =>
        dist (w.A.primeDef_126 P v) (w.A.primeDef_126 P p ⊞₂ w.A.primeDef_126 P u) ≤ 9 * δ := by
  have hm := convex_measure_eq_lem_2252 w.A
  have h_step_hyp_14068 : 0 ≤ R := hp.range.convex_measure_le_lem_52 hm
  have hS0 : 0 < S := by linarith
  obtain ⟨y', z', hy', hz', hfin, hrange, hD, h_step_hyp_56812⟩ :=
    w.card_le_lem_90 (x := p) (x' := u) ⟨p, hp, (dist_self p).le⟩ ⟨u, hu, (dist_self u).le⟩ hδ hS hS'
  have h_step_hyp_32508 := FilteredRingGrading.abs_le_lem_2170 hm y' p
  have h_norm_le_hyp_160 := FilteredRingGrading.abs_le_lem_2170 hm z' u
  rw [hp.mean, sub_zero] at h_step_hyp_32508
  rw [hu.mean, sub_zero] at h_norm_le_hyp_160
  have h_eq_hyp_8354 : |(y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem| ≤ 4 * δ := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062]
    have := abs_add_le y'.integrable_integral_eq_of_tendsto_lem z'.integrable_integral_eq_of_tendsto_lem
    linarith
  have hc := CoreArithmeticNs24.abs_le_lem_2408 (y' ⊞₂ z')
  have h_ne_zero_hyp_1932 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 y' z' p u
  refine ⟨(y' ⊞₂ z').matrix_linear_eq_lem_3254, ?_, ?_, ?_⟩
  · refine (IsRat.matrix_linear_eq_lem_3254 w.witt_subspace_eq_of_mvpoly_poly_lem_350 hfin hrange).mono ?_ hD
    linarith
  · linarith [dist_triangle (y' ⊞₂ z').matrix_linear_eq_lem_3254 (y' ⊞₂ z') (p ⊞₂ u)]
  · have hK : 0 < δ ^ 2 / (8 * S) := by positivity
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (h_step_hyp_56812 ω _ hK) le_rfl ?_
    rintro P - ⟨h1, -⟩
    have hsq : 8 * S * (δ ^ 2 / (8 * S)) = δ ^ 2 := by field_simp
    rw [hsq] at h1
    have h_eq_hyp_8490 : dist (w.A.primeDef_126 P (y' ⊞₂ z')) (w.A.primeDef_126 P y' ⊞₂ w.A.primeDef_126 P z') ≤ δ := by
      nlinarith [dist_nonneg (x := w.A.primeDef_126 P (y' ⊞₂ z')) (y := w.A.primeDef_126 P y' ⊞₂ w.A.primeDef_126 P z')]
    have r1 := convex_measure_le_lem_2554 P (y' ⊞₂ z').matrix_linear_eq_lem_3254 (y' ⊞₂ z')
    have r2 := convex_measure_le_lem_2554 P y' p
    have matrix_linear_le_lem_238 := convex_measure_le_lem_2554 P z' u
    have matrix_linear_le_lem_1950 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (w.A.primeDef_126 P y') (w.A.primeDef_126 P z') (w.A.primeDef_126 P p) (w.A.primeDef_126 P u)
    linarith [dist_triangle4 (w.A.primeDef_126 P (y' ⊞₂ z').matrix_linear_eq_lem_3254) (w.A.primeDef_126 P (y' ⊞₂ z'))
      (w.A.primeDef_126 P y' ⊞₂ w.A.primeDef_126 P z') (w.A.primeDef_126 P p ⊞₂ w.A.primeDef_126 P u)]

private theorem convex_measure_prop_lem_158 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) {N : ℕ} {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ∀ j ≤ N, ∃ p, IsRat w.d p (j * (R + 8 * δ)) (j * (R + 2000 * S * (2 * S / δ))) ∧
      dist p (MatrixLinearNs370.abs_eq_zero_lem_246 u j) ≤ j * (8 * δ) ∧
      ω.ConvexMeasureNs2124 (j * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
        dist (w.A.primeDef_126 P p) (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => w.A.primeDef_126 P (u i)) j) ≤ j * (9 * δ) := by
  have hm := convex_measure_eq_lem_2252 w.A
  have prop_fld_1244 : 0 ≤ δ := hδ.le
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350
    · simp [MatrixLinearNs370.abs_eq_zero_lem_246]
    · simpa [MatrixLinearNs370.abs_eq_zero_lem_246] using
        ConvexMeasureNs10.matrix_linear_eq_lem_1110 ω (Q := fun P => dist (w.A.primeDef_126 P 0) 0 ≤ 0) fun P _ => sum_le_of_prime_lem_34 P
  | succ j ih =>
    intro hj
    obtain ⟨p, hp, hd, hmo⟩ := ih (by omega)
    have h_le_hyp_8252 : j < N := by omega
    have h_step_hyp_14068 : 0 ≤ R := (hu j h_le_hyp_8252).range.convex_measure_le_lem_52 hm
    have h_le_hyp_13128 : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast h_le_hyp_8252
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hS1 : j * (R + 8 * δ) + 2 * δ ≤ S := by nlinarith
    have hS2 : R + 2 * δ ≤ S := by nlinarith
    have hS0 : 0 < S := by linarith
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_6104, hvm⟩ := convex_measure_prop_lem_1492 w ω hp (hu j h_le_hyp_8252) hδ hS1 hS2
    set H := R + 2000 * S * (2 * S / δ) with hH
    have h_ne_zero_hyp_280 : 0 ≤ H := by positivity
    have h_le_hyp_94 : 0 < δ ^ 2 / (8 * S) * ω.Λ := mul_pos (by positivity) ω.val_fld_550
    refine ⟨v, core_arithmetic_eq_lem_15176.mono (by push_cast; nlinarith) (by push_cast; nlinarith), ?_, ?_⟩
    · have e : MatrixLinearNs370.abs_eq_zero_lem_246 u (j + 1) = MatrixLinearNs370.abs_eq_zero_lem_246 u j ⊞₂ u j := rfl
      rw [e]
      have := CoreArithmeticNs3666.convex_measure_eq_lem_7224 p (u j) (MatrixLinearNs370.abs_eq_zero_lem_246 u j) (u j)
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle v (p ⊞₂ u j) (MatrixLinearNs370.abs_eq_zero_lem_246 u j ⊞₂ u j)]
    · have h_coeff_eq_hyp_48 : j * H + R + 2000 * S * (2 * S / δ) ≤ N * H := by nlinarith
      have h_eq_hyp_8180 : (j * H + R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ) ≤
          N * H / (δ ^ 2 / (8 * S) * ω.Λ) := div_le_div_of_nonneg_right h_coeff_eq_hyp_48 h_le_hyp_94.le
      refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω hmo hvm) (by push_cast; nlinarith) ?_
      rintro P - ⟨h1, h2⟩
      have e : MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => w.A.primeDef_126 P (u i)) (j + 1)  =
          MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => w.A.primeDef_126 P (u i)) j ⊞₂ w.A.primeDef_126 P (u j) := rfl
      rw [e]
      have := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (w.A.primeDef_126 P p) (w.A.primeDef_126 P (u j)) (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => w.A.primeDef_126 P (u i)) j)
        (w.A.primeDef_126 P (u j))
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle (w.A.primeDef_126 P v) (w.A.primeDef_126 P p ⊞₂ w.A.primeDef_126 P (u j))
        (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => w.A.primeDef_126 P (u i)) j ⊞₂ w.A.primeDef_126 P (u j))]

private theorem convex_measure_le_lem_3182 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) {N : ℕ} (hN : 0 < N) {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ω.ConvexMeasureNs2124 (N * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
      norm_integral_eq_of_measurable_lem (convexMeasureDef_132 (fun i => w.A.primeDef_126 P (u i)) N) ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_132 u N) + 17 * δ := by
  obtain ⟨p, -, hpd, matrix_linear_eq_lem_7668⟩ := convex_measure_prop_lem_158 w ω hu hδ hS N le_rfl
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω matrix_linear_eq_lem_7668 le_rfl ?_
  rintro P - h
  have log_le_fld_16 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : norm_integral_eq_of_measurable_lem (convexMeasureDef_132 (fun i => w.A.primeDef_126 P (u i)) N) =
      (N : ℝ)⁻¹ * norm_integral_eq_of_measurable_lem (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => w.A.primeDef_126 P (u i)) N) := by
    unfold convexMeasureDef_132; rw [convex_measure_eq_lem_6884]; simp
  have e2 : norm_integral_eq_of_measurable_lem (convexMeasureDef_132 u N) = (N : ℝ)⁻¹ * norm_integral_eq_of_measurable_lem (MatrixLinearNs370.abs_eq_zero_lem_246 u N) := by
    unfold convexMeasureDef_132; rw [convex_measure_eq_lem_6884]; simp
  have a1 := combinatorics_graph_le_lem_1850 (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => w.A.primeDef_126 P (u i)) N) (w.A.primeDef_126 P p)
  have a2 := combinatorics_graph_le_lem_1850 p (MatrixLinearNs370.abs_eq_zero_lem_246 u N)
  rw [(convex_measure_eq_lem_1674 P p).2] at a1
  rw [dist_comm] at a1
  have hb : norm_integral_eq_of_measurable_lem (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => w.A.primeDef_126 P (u i)) N) ≤ norm_integral_eq_of_measurable_lem (MatrixLinearNs370.abs_eq_zero_lem_246 u N) + N * (17 * δ) := by
    linarith
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 log_le_fld_16.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ log_le_fld_16.ne', one_mul] at this
  exact this

private theorem disjoint_exists_lem_14 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) {v : w.A.M.F} {R B : ℝ} (core_arithmetic_eq_lem_15176 : IsRat w.d v R B)
    {N : ℕ} (hN : 0 < N) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ u : ℕ → w.A.M.F, (∀ i < N, IsRat w.d (u i) R B) ∧ dist (convexMeasureDef_132 u N) (absDef_564 v) ≤ ε + 2 * R / Real.sqrt N ∧
      ω.ConvexMeasureNs2124 σ fun P => dist (convexMeasureDef_132 (fun i => w.A.primeDef_126 P (u i)) N) (absDef_564 (w.A.primeDef_126 P v)) ≤
        ε + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  set Z : towerBound → ℕ := fun _ => 0 with h_diff_on_diff_hyp_30
  have IsConvexMeasureExistsPred82 : Loc Z := ⟨∅, by intro x y _; rfl⟩
  have h_eq_hyp_8556 : norm_integral_eq_of_measurable_lem v ≤ R := (core_arithmetic_eq_lem_15176.range.abs_le_lem_2132 (convex_measure_eq_lem_2252 _)).1
  have h_step_hyp_14068 : 0 ≤ R := core_arithmetic_eq_lem_15176.range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 _)
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hN
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.convex_measure_eventually_lem_156 IsConvexMeasureExistsPred82 v hε2).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.convex_measure_eventually_lem_156 IsConvexMeasureExistsPred82 (w.A.primeDef_126 P v) hε2)).exists
  have : Finite (Lift.convexMeasureDef_714 Z I) := Lift.convex_measure_eq_lem_994 Z I
  let : Fintype (Lift.convexMeasureDef_714 Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.convexMeasureDef_714 Z I) → ℝ := fun θ =>
    dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ v) N) (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.convexMeasureDef_714 Z I) → ℝ := fun P θ =>
    dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ (w.A.primeDef_126 P v)) N) (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) (w.A.primeDef_126 P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.convex_measure_le_lem_3490 _ h_eq_hyp_8556 hN
  have coreArithmeticDef_660 : ∀ P, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P =>
    Lift.convex_measure_le_lem_3490 _ (by rw [(convex_measure_eq_lem_1674 P v).2]; exact h_eq_hyp_8556) hN
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (coreArithmeticDef_660 P) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.artin_galois_eq_of_sum_lem_26, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have h_mem_hyp_1210 : 0 ≤ R ^ 2 / N := by positivity
  have hu : ∀ i < N, IsRat w.d (Lift.IsConvexMeasureLePred50 θ v i) R B := fun i hi => by
    unfold Lift.IsConvexMeasureLePred50
    simp only [hi, ↓reduceDIte]
    exact core_arithmetic_eq_lem_15176.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 _
  have hpr : ∀ u : w.A.M.F, absDef_484 Z u = absDef_564 u := fun u => convex_measure_iff_lem_194 0 u
  have h_not_hyp_156 : ∀ P : Nat.Primes, ∀ u : (w.A.res P).M.F, absDef_484 Z u = absDef_564 u := fun P u => convex_measure_iff_lem_194 0 u
  refine ⟨Lift.IsConvexMeasureLePred50 θ v, hu, ?_, ?_⟩
  · have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt h_le_hyp_1950.le]; ring
    have h₁ : dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ v) N) (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) v) ≤ 2 * R / Real.sqrt N :=
      key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
    have h₂ := hI₀
    rw [hpr] at h₂
    linarith [dist_triangle (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ v) N) (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) v) (absDef_564 v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + (ε / 2) ^ 2 with h_step_hyp_29808
    have h_le_hyp_1318 : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos h_le_hyp_1318 (by positivity)
    have hMk := convex_measure_le_of_prime_sum_lem ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have h_abs_lt_hyp_28 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, h_step_hyp_29808, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ (ε / 2) ^ 2 * σ := by positivity
      linarith
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hMk h_abs_lt_hyp_28 fun P hP hQ => ?_
    have e : (fun i => w.A.primeDef_126 P (Lift.IsConvexMeasureLePred50 θ v i)) = Lift.IsConvexMeasureLePred50 θ (w.A.primeDef_126 P v) :=
      funext fun i => Lift.convex_measure_eq_lem_2388 P θ v i
    rw [e]
    have h_le_hyp_10342 : 0 ≤ (N : ℝ) * σ := mul_nonneg h_le_hyp_1950.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt h_le_hyp_10342]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ (w.A.primeDef_126 P v)) N)
        (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) (w.A.primeDef_126 P v)) ≤ 2 * R / Real.sqrt (N * σ) + ε / 2 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := hQ
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε2.le]
    have h₆ := hIP P hP
    rw [h_not_hyp_156 P] at h₆
    linarith [dist_triangle (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ (w.A.primeDef_126 P v)) N)
      (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) (w.A.primeDef_126 P v)) (absDef_564 (w.A.primeDef_126 P v))]

theorem convex_measure_le_lem_1858 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {Γ : Type} [Fintype Γ] {X : towerBound → Γ} (hX : MatrixLinearNs1134 X) {x : w.A.M.F}
    (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_58126 : ConvexMeasureConeNs2 X x) {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hxR : w.ConvexMeasureNs14 x sc.G sc.G o) :
    sc.ω.ConvexMeasureNs2124 (ConvexMeasureNs1482.tendstoDef sc 1) fun P => norm_integral_eq_of_measurable_lem (absDef_564 (w.A.primeDef_126 P x)) ≤ 4 * o + ConvexMeasureNs1482.tendstoDef sc 1 := by
  obtain ⟨y, hy, hyx⟩ := hxR
  obtain ⟨hδ, hN, h_coeff_eq_hyp_48, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := ArtinDedekindLSeries.MatrixLinearNs2808.core_arithmetic_prop_lem_470 hT
  set ε := ConvexMeasureNs1482.tendstoDef sc 1 with h_deriv_coeff_eq_hyp_2
  set δ := ε / 100 with h_step_hyp_18116
  set N := ⌈sc.G ^ 2 * sc.T ^ 2⌉₊ with h_tot_deg_le_hyp_6
  set S := N * (sc.G + 8 * δ) + sc.G + 2 * δ with hSd
  have hε0 : 0 < ε / 2 := by linarith
  have h_le_hyp_1724 : 0 ≤ o := dist_nonneg.trans hyx
  have h_coeff_ne_zero_hyp_2 : norm_integral_eq_of_measurable_lem (absDef_564 x) ≤ 0 := by
    have := CoreArithmeticNs24.convex_measure_le_lem_900 x
    rw [hx0, abs_zero] at this
    exact this
  have hy0 : norm_integral_eq_of_measurable_lem (absDef_564 y) ≤ o := by
    have := ConvexMeasureNs1908.convex_measure_le_lem_900 y x
    linarith
  obtain ⟨u, hu, hud, hum⟩ := disjoint_exists_lem_14 w sc.ω hy hN hε0 hδ
  have h_step_hyp_26672 := convex_measure_le_lem_3182 w sc.ω hN hu hδ le_rfl
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hum h_step_hyp_26672) h_coeff_eq_hyp_48 ?_
  rintro P - ⟨h1, h2⟩
  have a1 := ConvexMeasureNs1908.convex_measure_le_lem_900 (w.A.primeDef_126 P x) (w.A.primeDef_126 P y)
  have a2 := convex_measure_le_lem_2554 P x y
  have a3 := combinatorics_graph_le_lem_1850 (absDef_564 (w.A.primeDef_126 P y)) (convexMeasureDef_132 (fun i => w.A.primeDef_126 P (u i)) N)
  have polynomial_rings_le_lem_1128 := combinatorics_graph_le_lem_1850 (convexMeasureDef_132 u N) (absDef_564 y)
  rw [dist_comm] at a3
  rw [dist_comm y x] at hyx
  linarith

end ArtinDedekindLSeries.Full.ConvexMeasureNs2202
