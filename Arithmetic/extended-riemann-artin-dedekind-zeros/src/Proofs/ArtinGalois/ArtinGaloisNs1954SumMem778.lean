module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs1954
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_step_hyp_58664

private theorem sum_mem_lem_778 (E : SchemesCurvesNs564 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = ∑ i ∈ s, (u i).integrable_integral_eq_of_tendsto_lem := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = (l.map FilteredRingGrading.integrable_integral_eq_of_tendsto_lem).sum := by
    intro l
    induction l with
    | nil => simpa using FilteredRingGrading.convex_measure_eq_zero_lem_854
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, FilteredRingGrading.convex_measure_eq_lem_1062, ih]
  unfold core_arithmetic_prop_lem_1546
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

private theorem artin_galois_eq_zero_lem_164 (E : SchemesCurvesNs564 L) {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} {X : towerBound → convexMeasureDef_696 E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a) (hq : ConvexMeasureNs1540 E.w E.sc m q) (hX : MatrixLinearNs1134 X) :
    (E.ℛ.matrix_linear_exists_lem_470 a q X).integrable_integral_eq_of_tendsto_lem = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

private theorem artin_galois_le_lem_1526 (E : SchemesCurvesNs564 L) : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (Nat.cast_nonneg _).trans (E.sc.computable_exists_lem_38 P hP).2

private theorem artin_galois_eq_lem_232 (E : SchemesCurvesNs564 L) (F : E.ArtinGaloisNs3050) : ConvexMeasureNs1540 E.w E.sc F.m F.q₁ := by
  obtain ⟨hA1, hA2⟩ := F.adm
  obtain ⟨hS1, -, -⟩ := F.side
  have h_le_hyp_4088 : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_le_hyp_2472 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  refine ⟨?_, ?_⟩
  · have h_le_hyp_11730 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    rcases Nat.lt_or_ge E.Υ 2 with h_le_hyp_814 | h_le_hyp_814
    · have h1 : E.Υ = 1 := by omega
      rw [F.q₁_eq, h1, Nat.div_one]
      exact hA1
    · have h_step_hyp_57772 : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_hyp_814
      have ht : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (artin_galois_le_lem_1526 E) _
      have hlo : E.sc.lo ≤ (E.Υ : ℝ) :=   by
        rcases le_or_gt E.sc.lo 1 with    h | h
        · exact h.trans (by linarith)
        · have h2 : E.sc.lo ≤ E.sc.lo     ^ 2 := by nlinarith
          refine h2.trans (le_of_eq_of_le rfl ?_)
          have h3 := E.prop_fld_1228
          have h4 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) :     ℝ) ^ E.υ := by
            simp only [SchemesCurvesNs564.Υ, SchemesCurvesNs564.P,         Nat.cast_pow]
          rw [h4]
          exact h3
      have log_height_le_lem_26 : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        have h1 := Nat.lt_div_mul_add     (a := F.q) (b := E.Υ) (by omega)
        rw [← F.q₁_eq] at h1
        have h2 : ((F.q : ℕ) : ℝ) < ((F.q₁ * E.Υ + E.Υ : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      have h_eq_hyp_1326 : E.sc.Y ^ F.m * (E.Υ  : ℝ) ≤ F.q₁ := by
        rcases le_or_gt (E.sc.Y ^ F.m     * (E.Υ : ℝ)) 1 with h | h
        · exact h.trans h_le_hyp_4088
        · have h4 : E.sc.Y ^ F.m * (E.Υ   : ℝ) ^ 4 =
              (E.sc.Y ^ F.m * (E.Υ : ℝ))  * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) := by ring
          have h5 : (E.sc.Y ^ F.m * (E.Υ  : ℝ)) * (E.Υ : ℝ) ^ 2 < (F.q₁ : ℝ) + 1 := by
            have core_arithmetic_eq_lem_23628 : (E.sc.Y ^ F.m * (E.Υ : ℝ)) * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
              rw [← h4]
              exact lt_of_le_of_lt hS1    log_height_le_lem_26
            exact lt_of_mul_lt_mul_right  core_arithmetic_eq_lem_23628 (by linarith)
          nlinarith
      calc E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) := mul_le_mul_of_nonneg_left hlo ht
        _ ≤ F.q₁ := h_eq_hyp_1326
  · refine le_trans ?_ hA2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by exact_mod_cast h_le_hyp_2472)) (Nat.cast_nonneg _)

end h_step_hyp_58664

theorem artin_galois_eq_zero_lem_88 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, F.artinGaloisDef_1116.integrable_integral_eq_of_tendsto_lem = 0 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hon : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.y := by
    refine ArtinGaloisNs1624.convex_measure_le_lem_3034 E fun τ j => ?_
    unfold artinGaloisDef_1080
    split_ifs
    · exact F.val_le_lem_24.trans F.r_le
    · exact Nat.zero_le _
  have hXs : ∀ k, MatrixLinearNs1134 (F.CombinatoricsGraphNs270 k) :=
    (convex_measure_iff_lem_316.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 F.deriv_norm_eventually_lem)).1
  show (core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 k)).integrable_integral_eq_of_tendsto_lem = 0
  rw [sum_mem_lem_778 E]
  exact Finset.sum_eq_zero fun k _ => artin_galois_eq_zero_lem_164 E F.prop_fld_1336 F.m_le_n hon (artin_galois_eq_lem_232 E F) (hXs k)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs1954

end
