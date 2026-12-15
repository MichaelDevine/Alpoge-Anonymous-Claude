import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs1034 ConvexMeasureSitesNs ConvexMeasureNs1122 matrix_linear_prop_of_mvpoly_poly_lem_16 polynomial_rings_eq_lem_2610 measurable_eq_lem_82)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (ConvexMeasureNs106)

section h_step_hyp_5040
variable {B : Type} (P : ConvexMeasureNs1122)

private theorem convex_measure_le_lem_2808 {ω : ConvexMeasureSitesNs B} (h : ω ∈ P.PolynomialRingsNs1660) (β : B) :
    P.y ω β - P.Δ ≤ (ω β).2 ∧ (ω β).2 < P.y ω β := by
  simp only [ConvexMeasureNs1122.PolynomialRingsNs1660, ConvexMeasureNs1122.IsAbsLePred50, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  have core_arithmetic_eq_lem_15176 := (h.1 β)
  simp only [ConvexMeasureNs1122.y, polynomial_rings_eq_lem_2610] at core_arithmetic_eq_lem_15176 ⊢
  constructor <;> linarith [core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2]

private theorem measurable_abs_le_lem_16 : (P.PolynomialRingsNs1660 : Set (ConvexMeasureSitesNs B)) ⊆ P.CoreArithmeticNs918 := by
  intro ω h
  simp only [ConvexMeasureNs1122.PolynomialRingsNs1660, ConvexMeasureNs1122.IsAbsLePred50, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact fun β => ⟨(h.1 β).1, (h.2 β).1⟩

private theorem measurable_abs_le_lem_4 [Finite B] (τ : B → ℝ) (r : ℝ) :
    MeasurableSet {ω : ConvexMeasureSitesNs B | ∀ β, |P.y ω β - τ β| ≤ r} := by
  have := Fintype.ofFinite B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply β).comp P.measurable_eq_lem_226).sub_const _)) measurable_const

end h_step_hyp_5040

variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem prime_card_sum_le_lem (t : ConvexMeasureNs106 dep → ℕ) : primeSumDef_6 p 1 t = ∑ β, convexMeasureDef_572 p t β := by
  simp [primeSumDef_6]

private theorem card_le_of_prime_lem_16 [Fact p.Prime] [DecidableEq ι] {n : ℕ} {a e σ : ℝ} (scale : IsPolynomialRingsLePred68)
    (S : PrimeStruct122 p dep n a e σ) :
    3 * (Fintype.card (ConvexMeasureNs106 dep) : ℝ) +
        Fintype.card (ConvexMeasureNs106 dep) * (IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ).Δ ≤
      e * (IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ).N ∧
    0 ≤ (Fintype.card (ConvexMeasureNs106 dep) : ℝ) * (IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ).Δ ∧
    (IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ).N ≤ (IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ).R := by
  obtain ⟨h80, -, h2, h_le_hyp_12202, -, -, h_step_hyp_54196, -⟩ := scale _ n a e σ _ S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (ConvexMeasureNs106 dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have hR : (IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ).R = σ ^ 2 := rfl
  have hΔ : 3 ≤ (IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ).Δ := by linarith
  have hσ : 1 ≤ σ := by nlinarith [one_le_mul_of_one_le_of_one_le hb hn]
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ Fintype.card (ConvexMeasureNs106 dep))]
  · rw [hR]
    nlinarith

private theorem card_le_of_abs_lem_22 {P : ConvexMeasureNs1122} {t : ConvexMeasureNs106 dep → ℕ} {ω : ConvexMeasureSitesNs (ConvexMeasureNs106 dep)} (hO : ω ∈ P.IsAbsSumExistsPred4)
    (hg : ω ∈ P.PolynomialRingsNs1660) (hω : ∀ β, |P.y ω β - convexMeasureDef_572 p t β| ≤ 3) :
    P.N - 3 * Fintype.card (ConvexMeasureNs106 dep) ≤ primeSumDef_6 p 1 t := by
  obtain ⟨-, matrix_eq_of_mvpoly_poly_lem_14⟩ := hO
  have hsum : P.N ≤ ∑ β, (ω β).2 := by
    rcases matrix_eq_of_mvpoly_poly_lem_14 with ⟨β, hβ⟩ | h
    · simp only [ConvexMeasureNs1122.PolynomialRingsNs1660, ConvexMeasureNs1122.IsAbsLePred50, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
      exact absurd hβ (not_le.2 (hg.1 β).2)
    · exact h
  have key : ∑ β, ((ω β).2 - 3) ≤ ∑ β, convexMeasureDef_572 p t β := Finset.sum_le_sum fun β _ => by
    linarith [(convex_measure_le_lem_2808 P hg β).2, (abs_le.1 (hω β)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [prime_card_sum_le_lem]
  linarith

theorem convex_measure_eq_lem_184 : IsPolynomialRingsEqPred1168 := by
  intro scale p _ ι _ _ dep n a e σ S
  obtain ⟨val_fld_2332, h_step_hyp_15336, h_le_hyp_11796⟩ := card_le_of_prime_lem_16 scale S
  have he := S.sizes.abelian_heights_eq_lem_3072.1
  set P := IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ
  have hO : ∀ {t : ConvexMeasureNs106 dep → ℕ} {ω : ConvexMeasureSitesNs (ConvexMeasureNs106 dep)}, ω ∈ P.IsAbsSumExistsPred4 → ω ∈ P.PolynomialRingsNs1660 →
      (∀ β, |P.y ω β - convexMeasureDef_572 p t β| ≤ 3) → (1 - e) * P.N ≤ primeSumDef_6 p 1 t :=
    fun hO hg hω => by linarith [card_le_of_abs_lem_22 (p := p) hO hg hω]
  have h_step_hyp_16080 := P.measurable_eq_lem_112 (B := ConvexMeasureNs106 dep)
  have h_step_hyp_18912 := P.measurable_eq_lem_64 (B := ConvexMeasureNs106 dep)
  have h_le_hyp_1140 := P.measurable_abs_lt_lem (B := ConvexMeasureNs106 dep)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine S.X.C.convex_measure_le_of_measurable_lem_48 (h_step_hyp_16080.diff h_le_hyp_1140) h_step_hyp_18912
      (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
    by_contra h_eq_hyp_4800
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at h_eq_hyp_4800
    refine hg ⟨fun β => ⟨(hM β).1, h_eq_hyp_4800.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
    have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
    linarith [h_eq_hyp_4800.2]
  · exact S.X.C.convex_measure_le_of_measurable_lem_48 h_step_hyp_18912 h_step_hyp_16080 Set.inter_subset_left.eventuallyLE
  · refine S.Z.G.combinatorics_graph_le_lem_32 fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono ?_)
    refine S.X.C.convex_measure_le_of_measurable_lem_48 (h_le_hyp_1140.inter (measurable_abs_le_lem_4 _ _ _)) h_step_hyp_18912
      (LE.le.eventuallySubset fun ω ⟨hg, hω⟩ => ⟨measurable_abs_le_lem_16 _ hg, .inr ?_⟩)
    have key : ∑ β, (convexMeasureDef_572 p t β - (3 + P.Δ)) ≤ ∑ β, (ω β).2 :=
      Finset.sum_le_sum fun β _ => by
        linarith [(convex_measure_le_lem_2808 _ hg β).1, (abs_le.1 (hω β)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have ht' : (1 + e) * P.N ≤ ∑ β, convexMeasureDef_572 p t β := by
      simpa [prime_card_sum_le_lem] using ht
    change P.N ≤ ∑ β, (ω β).2
    nlinarith
  · exact (S.Z.L.lift_le _ h_step_hyp_18912).trans
      (S.Z.G.matrix_linear_eq_zero_lem_30 fun t ⟨ω, ⟨h_eq_hyp_4800, hg⟩, hω⟩ _ => hO h_eq_hyp_4800 hg hω)
  · intro w γ hw
    have matrixLinearDef_1242 : MeasurableSet {ω : ConvexMeasureSitesNs (ConvexMeasureNs106 dep) | γ * P.N ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 0 (fun β => w β.1.1) ω} :=
      measurableSet_le measurable_const (measurable_eq_lem_82 _ _)
    have h_step_hyp_62560 : coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.c w γ) =
        S.X.C.cell (P.CoreArithmeticNs918 ∩ {ω | γ * P.N ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 0 (fun β => w β.1.1) ω} ∪ P.IsAbsSumExistsPred4) := by
      rw [coreArithmeticDef_646, S.X.matrix_lt_lem_96, CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs16, ← S.X.C.measurable_eq_fld _ _ h_step_hyp_16080 matrixLinearDef_1242,
        ← S.X.C.measurable_eq_fld_2 _ _ (h_step_hyp_16080.inter matrixLinearDef_1242) h_step_hyp_18912]
    rw [h_step_hyp_62560]
    refine (S.Z.L.lift_le _ ((h_step_hyp_16080.inter matrixLinearDef_1242).union h_step_hyp_18912)).trans
      (S.Z.G.matrix_linear_eq_zero_lem_30 fun t ⟨ω, ⟨hE, hg⟩, hω⟩ _ => ?_)
    rcases hE with ⟨-, hγ⟩ | h_eq_hyp_4800
    · refine .inl ?_
      simp only [Set.mem_ofPred_eq, matrix_linear_prop_of_mvpoly_poly_lem_16, Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add] at hγ
      have key : ∑ β, ((w β.1.1 : ℝ) * (ω β).2 - 3) ≤ ∑ β, (w β.1.1 : ℝ) * convexMeasureDef_572 p t β :=
        Finset.sum_le_sum fun β _ => by
          have h0 : (0 : ℝ) ≤ w β.1.1 := (w β.1.1).2
          have h1 : (w β.1.1 : ℝ) ≤ 1 := by exact_mod_cast hw β.1.1
          have hc : (ω β).2 - 3 ≤ convexMeasureDef_572 p t β := by
            linarith [(convex_measure_le_lem_2808 _ hg β).2, (abs_le.1 (hω β)).2]
          nlinarith [mul_le_mul_of_nonneg_left hc h0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      change _ ≤ primeSumDef_6 p (fun l => (w l : ℝ)) t
      simp only [primeSumDef_6]
      nlinarith
    · exact .inr (hO h_eq_hyp_4800 hg hω)

end Arithmetic2.EffectiveAbcEngine
