module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29
import Proofs.ConvexMeasure.CombinatoricsGraphNs618BasicConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

private theorem card_lt_lem_12 : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem card_sum_le_of_prime_lem {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (y : w.W.M.F) : w.zmodZmodDef P y = w.primeDef_126 (w.convexMeasureDef_482 P hP) y := by
  unfold CombinatoricsGraphNs232.zmodZmodDef
  rw [dif_pos hP]
  rfl

private theorem artin_galois_lt_of_card_sum_lem {ω : ConvexMeasureNs10} (hω : w.ArtinGaloisNs846 ω) (f : CoreArithmeticNs226 L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hK : 0 < K) (hB : ∀ T : Finset (CoreArithmeticNs226 L), ∑ q ∈ T, f q * w.galoisLogCardDef q ≤ B) :
    ω.ConvexMeasureNs2124 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, f (w.convexMeasureDef_482 P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.IsMultiplicativeSpectrumPoint then f (w.convexMeasureDef_482 P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := card_lt_lem_12 w
  have hT := hB (ω.S.attach.image fun P => w.convexMeasureDef_482 P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : CoreArithmeticNs226 L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.convexMeasureDef_482 P.1 (hω P.2)) * w.galoisLogCardDef (w.convexMeasureDef_482 P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), AnalyticZeroFree.Field.Ext.galoisLogCardDef, CombinatoricsGraphNs232.convexMeasureDef_482]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

theorem card_le_lem_90 {x x' : w.W.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.ConvexMeasureNs14 x R B e)
    (hx' : w.ConvexMeasureNs14 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.W.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.ConvexMeasureReductionNs2 (y ⊞₂ z) ∧
      ConvexMeasureExactNs (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.height_2 (y ⊞₂ z) ≤ B + B' + w.artinGaloisDef_1328 * S * (2 * S / δ) ∧
      ∀ (ω : ConvexMeasureNs10), w.ArtinGaloisNs846 ω → ∀ (K : ℝ), 0 < K →
        ω.ConvexMeasureNs2124 ((Fintype.card w.D : ℝ) * (B + B' + w.artinGaloisDef_1328 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
          dist (w.zmodZmodDef P (y ⊞₂ z)) (w.zmodZmodDef P y ⊞₂ w.zmodZmodDef P z) ^ 2 ≤ 8 * S * K ∧
            dist y z ^ 2 ≤ dist (w.zmodZmodDef P y) (w.zmodZmodDef P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, h_norm_lt_hyp_44⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, h_step_hyp_26672⟩ :=
    AnalyticZeroFree.Field.ConvexMeasureReductionNs.log_prime_sum_exists_lem w.toConvexMeasureReductionNs w.val_fld_6436.box hy₀ hz₀ hδ hS hS'
  have h_step_hyp_14068 : 0 ≤ R := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExactNs.tensor_liouville_le_lem_6 hy₀.range (AnalyticZeroFree.Field.ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 w.toExt)
  have hS0 : 0 < S := by linarith
  have hc : 0 ≤ w.artinGaloisDef_1328 * S := mul_nonneg (by linarith [w.val_fld_6436.hundred]) hS0.le
  have hq : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have diff_on_diff_exists_lem_8 : Real.log (2 * S / δ) ≤ 2 * S / δ := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
  have hH : B + B' + w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) ≤ B + B' + w.artinGaloisDef_1328 * S * (2 * S / δ) := by
    linarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hc]
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5.trans hH, ?_⟩
  intro ω hω K hK
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (artin_galois_lt_of_card_sum_lem w hω f core_arithmetic_eq_zero_lem_46 hK fun T => (matrix_eq_lem_1888 T).trans hH) le_rfl ?_
  intro P h_step_hyp_36616 hP
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω h_step_hyp_36616
  have hSK : 8 * S * f (w.convexMeasureDef_482 P hSp) ≤ 8 * S * K :=
    mul_le_mul_of_nonneg_left (hP hSp).le (by linarith)
  obtain ⟨hr1, norm_le_lem_480⟩ := h_step_hyp_26672 (w.convexMeasureDef_482 P hSp)
  simp only [card_sum_le_of_prime_lem w hSp]
  exact ⟨hr1.trans hSK, norm_le_lem_480.trans (add_le_add le_rfl hSK)⟩

theorem artin_galois_le_of_prime_lem_32 (P : Nat.Primes) (x x' : w.W.M.F) : dist (w.zmodZmodDef P x) (w.zmodZmodDef P x') ≤ dist x x' := by
  unfold CombinatoricsGraphNs232.zmodZmodDef
  split_ifs with hP
  · exact AnalyticZeroFree.Field.ConvexMeasureReductionNs.convex_measure_le_lem_2554 w.toConvexMeasureReductionNs _ x x'
  · simp

theorem sqrt_le_of_card_lem {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.ConvexMeasureNs14 x R B e)
    (hx' : w.ConvexMeasureNs14 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) (h : ω.ConvexMeasureNs2124 ε fun P => dist (w.zmodZmodDef P x) (w.zmodZmodDef P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.artinGaloisDef_1328 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  have h_step_hyp_14068 : 0 ≤ R := by
    obtain ⟨y₀, hy₀, -⟩ := hx
    exact PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExactNs.tensor_liouville_le_lem_6 hy₀.range (AnalyticZeroFree.Field.ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 w.toExt)
  have hS0 : 0 ≤ S := by linarith
  obtain ⟨y, z, hyx, hzx, -, -, -, core_arithmetic_eq_lem_7230⟩ := w.card_le_lem_90 hx hx' hδ hS hS'
  obtain ⟨P, -, hP1, -, hP2⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω h (core_arithmetic_eq_lem_7230 ω hω K hK)) hε
  have hr1 := w.artin_galois_le_of_prime_lem_32 P y x
  have norm_le_lem_480 := w.artin_galois_le_of_prime_lem_32 P x' z
  have h_deg_eq_hyp : dist (w.zmodZmodDef P y) (w.zmodZmodDef P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.zmodZmodDef P y) (w.zmodZmodDef P x) (w.zmodZmodDef P x') (w.zmodZmodDef P z)
    rw [dist_comm x' z] at norm_le_lem_480
    linarith
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have det_eq_lem_132 : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.zmodZmodDef P y) (w.zmodZmodDef P z) := dist_nonneg
  have core_arithmetic_exists_lem_828 : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.zmodZmodDef P y) (w.zmodZmodDef P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem ConvexMeasureNs14.mono {x : w.W.M.F} {R R' B B' e e' : ℝ} (h : w.ConvexMeasureNs14 x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.ConvexMeasureNs14 x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hB⟩, hd.trans he⟩

theorem ConvexMeasureNs14.convex_measure_prop_lem_1040 {x x' : w.W.M.F} {R B e r : ℝ} (h : w.ConvexMeasureNs14 x R B e) (hx : dist x x' ≤ r) :
    w.ConvexMeasureNs14 x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
