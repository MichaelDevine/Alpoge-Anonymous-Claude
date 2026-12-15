module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
public import Proofs.ConvexMeasure.LiftConeConvexMeasure714Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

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

theorem artin_galois_eq_of_prime_lem_52 {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (y : w.W.M.F) : w.zmodZmodDef P y = w.primeDef_126 (w.convexMeasureDef_482 P hP) y := by
  simp [zmodZmodDef, convexMeasureDef_482, hP]

theorem prime_le_lem_62 (P : Nat.Primes) (y z : w.W.M.F) : dist (w.zmodZmodDef P y) (w.zmodZmodDef P z) ≤ dist y z := by
  by_cases hP : P ∈ w.IsMultiplicativeSpectrumPoint
  · simp only [zmodZmodDef, dif_pos hP]
    exact ConvexMeasureReductionNs.convex_measure_le_lem_2554 _ _ y z
  · simp only [zmodZmodDef, dif_neg hP, dist_self]
    exact dist_nonneg

theorem matrix_linear_eq_lem_886 (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) : w.zmodZmodDef P (t • y) = t • w.zmodZmodDef P y := by
  by_cases hP : P ∈ w.IsMultiplicativeSpectrumPoint
  · simp only [zmodZmodDef, dif_pos hP, ConvexMeasureReductionNs.primeDef_126]
    exact CoreArithmeticNs2216.convex_measure_eq_lem_6320 _ t y
  · simp only [zmodZmodDef, dif_neg hP]
    simp

theorem prime_eq_zero_lem_68 (P : Nat.Primes) (y : w.W.M.F) : w.zmodZmodDef P y.matrix_linear_eq_lem_3254 = (w.zmodZmodDef P y).matrix_linear_eq_lem_3254 := by
  by_cases hP : P ∈ w.IsMultiplicativeSpectrumPoint
  · simp only [zmodZmodDef, dif_pos hP, ConvexMeasureReductionNs.primeDef_126]
    exact CoreArithmeticNs2216.core_arithmetic_eq_zero_lem_838 _ y
  · simp only [zmodZmodDef, dif_neg hP]
    exact FilteredRingGrading.convex_measure_eq_zero_lem_720.symm

theorem core_arithmetic_eq_zero_lem_196 (P : Nat.Primes) : w.zmodZmodDef P 0 = 0 := by
  by_cases hP : P ∈ w.IsMultiplicativeSpectrumPoint
  · simp only [zmodZmodDef, dif_pos hP, ConvexMeasureReductionNs.primeDef_126]
    have h0 := CoreArithmeticNs2216.convex_measure_eq_lem_6320 (w.res ⟨⟨P, w.ι P hP⟩, w.prop_fld_1344 P hP⟩) 0 (0 : w.W.M.F)
    simpa only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] using h0
  · simp only [zmodZmodDef, dif_neg hP]

section h_step_hyp_24378
variable {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint)
include hP

theorem artin_galois_eq_lem_4642 (g : convexMeasureDef_312) (y : w.W.M.F) : w.zmodZmodDef P (g • y) = g • w.zmodZmodDef P y := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14, w.artin_galois_eq_of_prime_lem_52 hP, w.artin_galois_eq_of_prime_lem_52 hP]
  exact ConvexMeasureReductionNs.convex_measure_eq_lem_7158 _ _ g y

theorem convex_measure_eq_lem_1212 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : w.W.M.F) : w.zmodZmodDef P (w.W.matrix_linear_eq_lem_120 g y) = (w.A.res P).matrix_linear_eq_lem_120 g (w.zmodZmodDef P y) := by
  rw [w.artin_galois_eq_of_prime_lem_52 hP, w.artin_galois_eq_of_prime_lem_52 hP]
  exact ConvexMeasureReductionNs.convex_measure_eq_lem_7158 _ _ g y

theorem artin_galois_eq_lem_10470 (y : w.W.M.F) : (w.zmodZmodDef P y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem ∧ norm_integral_eq_of_measurable_lem (w.zmodZmodDef P y) = norm_integral_eq_of_measurable_lem y := by
  rw [w.artin_galois_eq_of_prime_lem_52 hP]
  exact ConvexMeasureReductionNs.convex_measure_eq_lem_1674 _ _ y

theorem artin_galois_eq_lem_8712 {y : w.W.M.F} {R : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : ConvexMeasureNs2026.ConvexMeasureNs836 (w.zmodZmodDef P y) R := by
  rw [w.artin_galois_eq_of_prime_lem_52 hP]
  exact CoreArithmeticNs2216.core_arithmetic_eq_lem_15428 _ h

theorem artin_galois_mem_lem_548 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.CombinatoricsGraphNs34) : w.zmodZmodDef P (w.W.F x) = (w.A.res P).F x := by
  rw [w.artin_galois_eq_of_prime_lem_52 hP]
  exact ConvexMeasureReductionNs.witt_subspace_eq_of_prime_lem_82 _ _ x hx

theorem artin_galois_eq_lem_9932 {Γ : Type} {Z : towerBound → Γ} (h : Loc Z) : w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z := by
  exact w.artin_galois_mem_lem_548 hP _ (MatrixLinearNs370.convex_measure_eq_lem_3392 h)

theorem artin_galois_eq_lem_8236 (I : Finset CombinatoricsGraphNs16) : w.zmodZmodDef P (convexMeasureDef_424 w.W I) = convexMeasureDef_424 (w.A.res P) I := by
  exact w.artin_galois_mem_lem_548 hP _ (MatrixLinearNs370.convex_measure_eq_lem_3806 I)

end h_step_hyp_24378

theorem IsRat.g {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) (g : convexMeasureDef_312) : w.IsRat (g • y) R B := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact h.matrix_linear_eq_lem_120 g

theorem card_lt_lem : 0 < Fintype.card w.D := by
  rw [← Module.finrank_eq_card_basis w.b]
  exact Module.finrank_pos

theorem finrank_card_le_lem_22 : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := by
  exact w.val_fld_6436.convex_measure_le_lem_1108

theorem finrank_card_le_lem_2 : Fintype.card w.D = Module.finrank ℚ L := by
  exact (Module.finrank_eq_card_basis w.b).symm

theorem card_le_lem_8 : 1 ≤ Fintype.card w.D := w.card_lt_lem

section ConvexMeasureNs2052
variable {ω : ConvexMeasureNs10} {S G : ℝ} (h : w.ConvexMeasureNs2052 ω S G)
include h

theorem ConvexMeasureNs2052.combinatoricsGraphDef_32 : AnalyticZeroFree.ConvexMeasureNs2052 ω S G := h.1

theorem ConvexMeasureNs2052.artin_galois_le_lem_506 : w.ArtinGaloisNs846 ω := h.2.1

theorem ConvexMeasureNs2052.artin_galois_le_lem_1856 : w.artinGaloisDef_1328 ≤ S := by
  have h1 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := le_trans (by norm_num) w.val_fld_6436.hundred
  exact le_trans (le_self_pow₀ h1 (by norm_num)) h.2.2

theorem ConvexMeasureNs2052.card_le_of_matrix_lem_2 : (Fintype.card w.D : ℝ) ≤ S := by
  exact le_trans w.finrank_card_le_lem_22 h.artin_galois_le_lem_1856

theorem ConvexMeasureNs2052.sqrt_card_le_lem_4 : (Fintype.card w.D : ℝ) * Real.sqrt S ≤ S / 2 := by
  have hc := w.val_fld_6436.hundred
  have hS : w.artinGaloisDef_1328 ^ 10 ≤ S := h.2.2
  have h_dvd_hyp_98 : (100 : ℝ) ^ 8 ≤ w.artinGaloisDef_1328 ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
  have h4 : 4 * w.artinGaloisDef_1328 ^ 2 ≤ S := by
    have : w.artinGaloisDef_1328 ^ 10 = w.artinGaloisDef_1328 ^ 8 * w.artinGaloisDef_1328 ^ 2 := by ring
    nlinarith [sq_nonneg w.artinGaloisDef_1328]
  have hS0 : 0 ≤ S := le_trans (by positivity) h4
  set s := Real.sqrt S with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg S
  have hss : s ^ 2 = S := Real.sq_sqrt hS0
  have h2 : 2 * w.artinGaloisDef_1328 ≤ s := by nlinarith
  have hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  nlinarith

end ConvexMeasureNs2052

section ArtinGaloisNs1154
variable {σ : Type} [Fintype σ] [DecidableEq σ] {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {q : σ → ℕ}

theorem ArtinGaloisNs1154.combinatoricsGraphDef_32 (h : w.ArtinGaloisNs1154 ω S n q) : AnalyticZeroFree.ArtinGaloisNs1154 ω S n q := by
  intro α
  refine ⟨?_, (h α).2⟩
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  exact le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hd) (h α).1

end ArtinGaloisNs1154

theorem artin_galois_lt_of_card_sum_lem_2 {ω : ConvexMeasureNs10} (hω : w.ArtinGaloisNs846 ω) (f : CoreArithmeticNs226 L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hB : ∀ T : Finset (CoreArithmeticNs226 L), ∑ q ∈ T, f q * w.galoisLogCardDef q ≤ B) (hK : 0 < K) :
    ω.ConvexMeasureNs2124 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, f (w.convexMeasureDef_482 P hP) < K := by
  classical
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_lt_lem
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.IsMultiplicativeSpectrumPoint then f (w.convexMeasureDef_482 P hP) else 0
  have hg : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · exact hf _
    · exact le_rfl
  let φ : {P // P ∈ ω.S} → CoreArithmeticNs226 L := fun P => w.convexMeasureDef_482 P.1 (hω P.2)
  have hinj : Set.InjOn φ (ω.S.attach : Set {P // P ∈ ω.S}) := by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun p : CoreArithmeticNs226 L => p.1.P) hPQ)
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) * (f (φ P) * w.galoisLogCardDef (φ P)) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [g, φ, dif_pos (hω P.2), Ext.galoisLogCardDef, convexMeasureDef_482]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ ω.S.attach.image φ, f q * w.galoisLogCardDef q := by
          rw [Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ (Fintype.card w.D : ℝ) * B := mul_le_mul_of_nonneg_left (hB _) core_arithmetic_exists_lem_828.le
  have hm := ω.core_arithmetic_lt_of_log_prime_lem g hg hK hsum
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := ω) (h := hm) (hε := le_rfl) (hQ := fun P _ hlt hP => ?_)
  simpa only [g, dif_pos hP] using hlt

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
