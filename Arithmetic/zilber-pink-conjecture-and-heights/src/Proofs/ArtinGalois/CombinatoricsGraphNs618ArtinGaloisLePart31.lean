module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticEqPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLeLog
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

def IsArtinGaloisLePred36 (Ps : Finset (CoreArithmeticNs226 L)) (x : CoreArithmeticNs226 L → w.W.M.F) : w.ConvexMeasureNs :=
  ⟨Ps, fun p => (w.norm_iff_lem p).nu_2 (x p), fun p => ((w.norm_iff_lem p).abs_eq_zero_lem_218 (x p) 0).2.1⟩

theorem artin_galois_prop_lem_2884 {N : ℕ} (hN : 1 ≤ N) (Ps : Finset (CoreArithmeticNs226 L)) (ν : w.ConvexMeasureNs) (hν : ν.supp = Ps)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (γ ϱ : CoreArithmeticNs226 L → ℝ) (h_lt_hyp_1714 : ∀ p ∈ Ps, 0 ≤ ϱ p)
    (b y : Fin N → w.W.M.F) (hy : ∀ i, w.IsRat (y i) R D)
    (hyb : dist (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ b) ≤ √N * ε')
    (hb : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ b) ≤ √N * ζ)
    (x : CoreArithmeticNs226 L → w.W.M.F) (hx0 : ∀ p, ConvexMeasureConeNs14 (x p))
    (hxb : ∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.norm_iff_lem p).b (y i) ((w.norm_iff_lem p).nu_2 (x p)))
    (hxn : ∀ p ∈ Ps, norm_integral_eq_of_measurable_lem (x p) ≤ 3 * N * ϱ p)
    (h_step_hyp_49714 : ∀ p ∈ Ps, dist ((w.norm_iff_lem p).nu_2 (x p)) (ν.n p) ≤ ϱ p) :
    let S : ℝ := N * (R + 2)
    let matrix_linear_le_lem_536 : ℝ := N * w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (N * D + matrix_linear_le_lem_536) ∧
      dist v (core_arithmetic_prop_lem_1546 Finset.univ b) ≤ √N * ε' + 4 * N * δ ∧
      w.logSumDef_14 ν v ≤ N * D - ∑ p ∈ Ps, w.galoisLogCardDef p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ p) + matrix_linear_le_lem_536 := by
  intro S matrix_linear_le_lem_536
  obtain ⟨v, h_mem_hyp_3984, h_eq_hyp_6104, h_ideal_eq_hyp_44⟩ := sum_le_of_log_card_lem w (s := (Finset.univ : Finset (Fin N))) (N := N) (by simp) y
    (fun i _ => (hy i).mean) (R := R) (δ := δ) (S := S) (E := 4 * N * δ) (fun _ => D) (fun _ => 0)
    (fun i _ => ⟨y i, hy i, by simp⟩) hδ hδ1 hR rfl (by simp)
  have h_sum_hyp_326 : ∑ _i ∈ (Finset.univ : Finset (Fin N)), D = N * D := by simp
  refine ⟨v, ?_, ?_, ?_⟩
  · simpa [h_sum_hyp_326] using h_mem_hyp_3984
  · calc dist v (core_arithmetic_prop_lem_1546 Finset.univ b)
        ≤ dist v (core_arithmetic_prop_lem_1546 Finset.univ y) + dist (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ b) := dist_triangle _ _ _
      _ ≤ 4 * N * δ + √N * ε' := add_le_add h_eq_hyp_6104 hyb
      _ = √N * ε' + 4 * N * δ := by ring
  · have h_eq_hyp_8526 : norm_integral_eq_of_measurable_lem v ≤ √N * ε' + 4 * N * δ + √N * ζ := by
      have h1 : dist v 0 ≤ dist v (core_arithmetic_prop_lem_1546 Finset.univ b) + dist (core_arithmetic_prop_lem_1546 Finset.univ b) 0 := dist_triangle _ _ _
      have h2 : dist v (core_arithmetic_prop_lem_1546 Finset.univ b) ≤ dist v (core_arithmetic_prop_lem_1546 Finset.univ y) + dist (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ b) :=
        dist_triangle _ _ _
      show dist v 0 ≤ _
      have hb' : dist (core_arithmetic_prop_lem_1546 Finset.univ b) 0 ≤ √N * ζ := hb
      linarith
    have h1 := h_ideal_eq_hyp_44 (IsArtinGaloisLePred36 w Ps x)
    have abs_sum_le_lem_246 : v.integrable_integral_eq_of_tendsto_lem = 0 := h_mem_hyp_3984.mean
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have prop_fld_1244 : 0 ≤ δ := hδ.le
    have hP : ∀ P ∈ Ps,
        w.galoisLogCardDef P * (w.norm_iff_lem P).b v ((w.norm_iff_lem P).nu_2 (x P)) - w.galoisLogCardDef P * (w.norm_iff_lem P).b v (ν.n P)
          - ∑ i, w.galoisLogCardDef P * (w.norm_iff_lem P).b (y i) ((w.norm_iff_lem P).nu_2 (x P))
          + 4 * N * δ * (w.galoisLogCardDef P * norm_integral_eq_of_measurable_lem (x P))
        ≤ -(w.galoisLogCardDef P * (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ w.galoisLogCardDef P := div_nonneg (Real.log_nonneg (by exact_mod_cast (P.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      have hlip := abs_le_lem_266 (w.norm_iff_lem P) abs_sum_le_lem_246 ((w.norm_iff_lem P).abs_eq_zero_lem_218 (x P) 0).2.1 (ν.convex_measure_eq_lem_7024 P)
      have h_lt_hyp_82 := h_lt_hyp_1714 P hPs
      have hac : (w.norm_iff_lem P).b v ((w.norm_iff_lem P).nu_2 (x P)) - (w.norm_iff_lem P).b v (ν.n P)
          ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P := by
        have := (abs_le.mp hlip).2
        have h3 : norm_integral_eq_of_measurable_lem v * dist ((w.norm_iff_lem P).nu_2 (x P)) (ν.n P) ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P :=
          mul_le_mul h_eq_hyp_8526 (h_step_hyp_49714 P hPs) dist_nonneg (le_trans (convex_measure_eq_zero_lem_728 v) h_eq_hyp_8526)
        linarith
      have core_arithmetic_eq_lem_9086 : (N : ℝ) * (γ P - ε' * ϱ P) ≤ ∑ i, (w.norm_iff_lem P).b (y i) ((w.norm_iff_lem P).nu_2 (x P)) := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hxb P hPs i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        linarith
      have hxs : 4 * N * δ * norm_integral_eq_of_measurable_lem (x P) ≤ 4 * N * δ * (3 * N * ϱ P) :=
        mul_le_mul_of_nonneg_left (hxn P hPs) (by positivity)
      have hsq : √N * (ε' + ζ) = √N * ε' + √N * ζ := by ring
      have hNN : (N : ℝ) * δ * ϱ P ≤ N ^ 2 * δ * ϱ P := by
        have : (N : ℝ) ≤ N ^ 2 := by nlinarith
        have h0 : 0 ≤ δ * ϱ P := mul_nonneg prop_fld_1244 h_lt_hyp_82
        nlinarith
      have h_step_hyp_47926 : (w.norm_iff_lem P).b v ((w.norm_iff_lem P).nu_2 (x P)) - (w.norm_iff_lem P).b v (ν.n P)
          - ∑ i, (w.norm_iff_lem P).b (y i) ((w.norm_iff_lem P).nu_2 (x P)) + 4 * N * δ * norm_integral_eq_of_measurable_lem (x P)
          + (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) ≤ 0 := by
        nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hl h_step_hyp_47926
      rw [← Finset.mul_sum]
      linarith [this]
    have hsum := Finset.sum_le_sum hP
    simp only [ConvexMeasureReductionNs.logSumDef_14, zmodDef_96, ConvexMeasureReductionNs.logSumDef_12, IsArtinGaloisLePred36] at h1
    rw [ConvexMeasureReductionNs.logSumDef_14, hν]
    have h_le_hyp_3500 : ∀ P, dist ((w.norm_iff_lem P).nu_2 (x P)) Chain2.o = norm_integral_eq_of_measurable_lem (x P) := fun P => by
      rw [(w.norm_iff_lem P).abs_eq_zero_lem_38 (x P), core_arithmetic_eq_zero_lem_808 (hx0 P).integrable_integral_eq_of_tendsto_lem]
    simp only [h_le_hyp_3500] at h1
    have hswap : ∑ i : Fin N, (D - ∑ P ∈ Ps, w.galoisLogCardDef P * (w.norm_iff_lem P).b (y i) ((w.norm_iff_lem P).nu_2 (x P)))
        = N * D - ∑ P ∈ Ps, ∑ i, w.galoisLogCardDef P * (w.norm_iff_lem P).b (y i) ((w.norm_iff_lem P).nu_2 (x P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp
    rw [hswap] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib] at hsum
    linarith


end AnalyticZeroFree.Field.Quantitative
