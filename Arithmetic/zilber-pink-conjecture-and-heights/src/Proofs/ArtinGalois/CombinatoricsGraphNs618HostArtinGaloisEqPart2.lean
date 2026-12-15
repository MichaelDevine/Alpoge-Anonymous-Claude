module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArithArtinGaloisEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_7050 (ν : h.ConvexMeasureNs) (y : h.W.M.F) : h.logSumDef_14 ν y = h.height_2 y - zmodDef_96 ν y := rfl

theorem artin_galois_eq_lem_1624 (y : h.W.M.F) : h.height_2 y.matrix_linear_eq_lem_3254 = h.height_2 y := by
  have e := h.convex_measure_exists_lem_176 1 (-y.integrable_integral_eq_of_tendsto_lem) y
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254]
  exact e

private theorem artin_galois_le_lem_804 : mass_2 (h.W.M.Sub Unit) = 1 := by
  rw [ConvexMeasureNs826.sum_mem_lem_2074]
  exact h.W.mass

private theorem log_le_lem_1314 (p : CoreArithmeticNs226 L) : 0 ≤ h.galoisLogCardDef p := by
  unfold Ext.galoisLogCardDef
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

variable {h}

theorem artin_galois_eq_lem_9982 (ν : h.ConvexMeasureNs) (y : h.W.M.F) : zmodDef_96 ν y.matrix_linear_eq_lem_3254 = zmodDef_96 ν y := by
  unfold zmodDef_96
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := (h.norm_iff_lem p).convex_measure_eq_lem_1024 1 (-y.integrable_integral_eq_of_tendsto_lem) y (ν.n p)
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, e]

variable (h) in
theorem artin_galois_le_lem_3676 (ν : h.ConvexMeasureNs) (y : h.W.M.F) : h.logSumDef_14 ν y.matrix_linear_eq_lem_3254 = h.logSumDef_14 ν y := by
  rw [artin_galois_eq_lem_7050, artin_galois_eq_lem_7050, artin_galois_eq_lem_1624, artin_galois_eq_lem_9982]

theorem artin_galois_le_lem_3294 (ν : h.ConvexMeasureNs) : 0 ≤ h.logSumDef_12 ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (log_le_lem_1314 h p) dist_nonneg

theorem abs_le_lem_2020 (ν : h.ConvexMeasureNs) (y y' : h.W.M.F) :
    |zmodDef_96 ν y - zmodDef_96 ν y'| ≤ dist y y' * h.logSumDef_12 ν := by
  unfold zmodDef_96 ConvexMeasureReductionNs.logSumDef_12
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw : 0 ≤ h.galoisLogCardDef p := log_le_lem_1314 h p
  have key := ((h.norm_iff_lem p).abs_eq_zero_lem_218 y y').2.2.2.2 (ν.n p) Chain2.o (ν.convex_measure_eq_lem_7024 p) (h.norm_iff_lem p).convex_measure_eq_zero_lem_570
  simp only [(h.norm_iff_lem p).convex_measure_eq_zero_lem_268, sub_zero] at key
  have hc : dist y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 ≤ dist y y' := FilteredRingGrading.abs_le_lem_1176 (artin_galois_le_lem_804 h) y y'
  calc |h.galoisLogCardDef p * (h.norm_iff_lem p).b y (ν.n p) - h.galoisLogCardDef p * (h.norm_iff_lem p).b y' (ν.n p)|
      = h.galoisLogCardDef p * |(h.norm_iff_lem p).b y (ν.n p) - (h.norm_iff_lem p).b y' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.galoisLogCardDef p * (dist y y' * dist (ν.n p) Chain2.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) hw
    _ = dist y y' * (h.galoisLogCardDef p * dist (ν.n p) Chain2.o) := by ring

theorem abs_sum_mem_lem_52 (y : h.W.M.F) : dist y.matrix_linear_eq_lem_3254 y = |y.integrable_integral_eq_of_tendsto_lem| := by
  rw [dist_comm]
  exact Heights.CoreArithmeticNs1618.abs_le_lem_2408 (artin_galois_le_lem_804 h) y

theorem artin_galois_eq_zero_lem_582 {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) : (core_arithmetic_prop_lem_1546 s p).integrable_integral_eq_of_tendsto_lem = ∑ i ∈ s, (p i).integrable_integral_eq_of_tendsto_lem := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = (l.map FilteredRingGrading.integrable_integral_eq_of_tendsto_lem).sum := by
    intro l
    induction l with
    | nil => simpa using FilteredRingGrading.convex_measure_eq_zero_lem_854
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, FilteredRingGrading.convex_measure_eq_lem_1062, ih]
  unfold core_arithmetic_prop_lem_1546
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem mvpoly_poly_eq_lem_1076 (p : CoreArithmeticNs226 L) (n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X) : (h.norm_iff_lem p).b 0 n = 0 := by
  have e := (h.norm_iff_lem p).convex_measure_eq_lem_1024 0 0 (0 : h.W.M.F) n
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, FilteredRingGrading.convex_measure_eq_lem_2798, NNReal.coe_zero, zero_mul] at e
  exact e

variable (h) in
theorem galois_abs_exists_lem (ν : h.ConvexMeasureNs) : h.logSumDef_14 ν 0 = 0 := by
  rw [artin_galois_eq_lem_7050, h.log_height_eq_zero_lem_44]
  simp [zmodDef_96, mvpoly_poly_eq_lem_1076]

end Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem abs_le_lem_552 {x : w.W.M.F} {R B e δ : ℝ} (hx : w.ConvexMeasureNs14 x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.W.M.F, w.ConvexMeasureReductionNs2 q ∧ ConvexMeasureNs1194 q δ (R + 2) ∧ w.height_2 q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, h_eq_hyp_8354⟩ := hy.convex_measure_prop_lem hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], h_eq_hyp_8354⟩

theorem log_le_lem_264 {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.W.M.F, l.length ≤ N → (∀ q ∈ l, w.ConvexMeasureReductionNs2 q ∧ ConvexMeasureNs1194 q δ (R + 2)) →
      w.ConvexMeasureReductionNs2 (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → ConvexMeasureNs1194 (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : w.ConvexMeasureNs, w.logSumDef_14 ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.logSumDef_14 ν)).sum + l.length * (w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨Ext.IsRat.mvpoly_poly_eq_lem_20.fin, fun h => absurd rfl h, fun ν => ?_⟩
    simp [galois_abs_exists_lem]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have val_fld_3972 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hc : (0 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
    have hK : 0 ≤ w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (mul_nonneg hc (by linarith)) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    by_cases hnil : l = []
    · subst hnil
      refine ⟨by simpa using hx.1, fun _ => by simpa using hx.2, fun ν => ?_⟩
      simp only [List.foldr_cons, List.foldr_nil, convex_measure_eq_lem_2852, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.length_cons, List.length_nil]
      push_cast
      linarith
    · have hm := hl.2.1 hnil
      have h_le_hyp_13474 : (l.length : ℝ) * (R + 2) ≤ S := by
        rw [hS]
        have : (l.length : ℝ) ≤ N := by exact_mod_cast (by omega : l.length ≤ N)
        nlinarith
      refine ⟨w.abs_le_lem_2318 hx.1 hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := ConvexMeasureNs1194.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.val_fld_6436.box x (l.foldr (· ⊞₂ ·) 0) δ S hδ (by linarith) hx.1 hl.1 (ConvexMeasureNs1194.mono' hx.2 val_fld_3972)
          (ConvexMeasureNs1194.mono' hm h_le_hyp_13474) ν ∅ (by simp)
        simp only [Finset.sum_empty, add_zero] at h
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end AnalyticZeroFree.Field.Quantitative
