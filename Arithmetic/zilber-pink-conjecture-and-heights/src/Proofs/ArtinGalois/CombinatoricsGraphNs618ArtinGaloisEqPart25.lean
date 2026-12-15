module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2184
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumMem1476
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegralMemPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart6

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_3058 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsSumExistsPred12 artinGaloisDef_1328 := by
  obtain ⟨c1, hc1, h_step_hyp_24042⟩ := ArtinGaloisNs2278.sum_le_lem_962 h
  refine ⟨2 * c1, fun artinGaloisDef_1328 prop_fld_2202 => ?_⟩
  intro k E p Hp hp hHp h1 h2
  obtain ⟨ε, hε⟩ := h_step_hyp_24042 E p Hp hp hHp h1 h2
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_step_hyp_14068 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have h_step_hyp_61424 : 0 ≤ ∑ v, h.height_2 (E.z v) + ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) +
      ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp := by
    have a : 0 ≤ ∑ v, h.height_2 (E.z v) := Finset.sum_nonneg fun v _ => h.sum_le_lem_770 (E.fin v)
    have b : 0 ≤ Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have c : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
    have : 0 ≤ ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) := mul_nonneg (by positivity) b
    have : 0 ≤ ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp := mul_nonneg (by positivity) c
    linarith
  have h_eq_hyp_322 : ((2 * E.PolynomialRingsNs1248 : ℕ) : ℝ) * ArtinGaloisNs2278.core_arithmetic_le_lem_1038 h c1 E Hp ≤ h.logSumDef artinGaloisDef_1328 E Hp := by
    unfold ArtinGaloisNs2278.core_arithmetic_le_lem_1038 ConvexMeasureReductionNs.logSumDef
    set X := ∑ v, h.height_2 (E.z v) + ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) +
      ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp
    have hc : 2 * c1 ≤ artinGaloisDef_1328 := prop_fld_2202
    have hn : (0 : ℝ) ≤ ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * X := mul_nonneg (by positivity) h_step_hyp_61424
    have hcast : ((2 * E.PolynomialRingsNs1248 : ℕ) : ℝ) = 2 * (E.PolynomialRingsNs1248 : ℝ) := by push_cast; ring
    rw [hcast]
    have h3 : 2 * (E.PolynomialRingsNs1248 : ℝ) * (c1 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * X) ≤ 2 * c1 * (((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * X) := by
      have := mul_nonneg (mul_nonneg hc1 (by positivity : (0 : ℝ) ≤ (E.PolynomialRingsNs1248 : ℝ) + 1)) h_step_hyp_61424
      nlinarith
    calc 2 * (E.PolynomialRingsNs1248 : ℝ) * (c1 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * X) ≤ 2 * c1 * (((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * X) := h3
      _ ≤ artinGaloisDef_1328 * (((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * X) := mul_le_mul_of_nonneg_right hc hn
      _ = artinGaloisDef_1328 * ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * X := by ring
  have hP : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have e1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have e2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  refine ⟨ArtinGaloisNs2278.artin_galois_prop_lem_2184 h E p hp, ?_, ?_⟩
  · rw [ArtinGaloisNs2278.sum_mem_lem_1476 h E hP]
    refine le_trans ?_ h_eq_hyp_322
    calc ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), -h.sumDef_304 ((E.matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L))).step (E.PolynomialRingsNs1248 - j))
        ≤ ∑ _j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ArtinGaloisNs2278.core_arithmetic_le_lem_1038 h c1 E Hp :=
          Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.1
      _ = ((2 * E.PolynomialRingsNs1248 : ℕ) : ℝ) * ArtinGaloisNs2278.core_arithmetic_le_lem_1038 h c1 E Hp := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · refine ⟨fun q => ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ε j q,
      fun q => Finset.sum_nonneg fun j hj => (hε j (Finset.mem_range.1 hj)).1 q, fun s => ?_,
      fun q E' hE hq => ?_⟩
    · refine le_trans ?_ h_eq_hyp_322
      calc ∑ q ∈ s, (∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ε j q) * h.galoisLogCardDef q
          = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ∑ q ∈ s, ε j q * h.galoisLogCardDef q := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
        _ ≤ ∑ _j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ArtinGaloisNs2278.core_arithmetic_le_lem_1038 h c1 E Hp :=
            Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.1 s
        _ = ((2 * E.PolynomialRingsNs1248 : ℕ) : ℝ) * ArtinGaloisNs2278.core_arithmetic_le_lem_1038 h c1 E Hp := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · refine le_trans (ArtinGaloisNs2278.sum_le_lem_1304 h E p q E' hE hq) ?_
      have h_step_hyp_53540 : (0 : ℝ) ≤ 4 * E.PolynomialRingsNs1248 := by positivity
      refine mul_le_mul_of_nonneg_left ?_ h_step_hyp_53540
      exact Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.2 q E' hE hq

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field
