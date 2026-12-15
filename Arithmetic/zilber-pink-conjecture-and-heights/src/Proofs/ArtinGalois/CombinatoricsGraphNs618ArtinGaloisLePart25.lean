module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PolynomialRingsMvpoly
public import Proofs.ConvexMeasure.ArtinGaloisNs2682ConvexMeasureLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixEq2920Part2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.CoreArithmetic.TensorLiouvilleNs6CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2682
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

namespace ArtinGaloisNs2630

theorem artin_galois_le_lem_1968 (ν : h.ConvexMeasureNs) (p : CoreArithmeticNs226 L) {S S' : h.W.M.Sub Unit} (hS : h.W.ConvexMeasureNs104 S) (hS' : h.W.ConvexMeasureNs104 S') :
    (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 S) (ν.n p).pt.1 + (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 S') (ν.n p).pt.1 -
        ((h.core_arithmetic_eq_lem_17920 p).matrixPrimeDef_8 S S').toReal ≤
      (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 (S ⊔ S')) (ν.n p).pt.1 +
        (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 (S ⊓ S')) (ν.n p).pt.1 := by
  have hfin := ArtinGaloisNs2246.artin_galois_ne_lem_110 h S S' hS hS' p
  have h_step_hyp_35970 : (h.norm_iff_lem p).IsPolynomialRingsExistsPred102 (S ⊓ S') = (h.norm_iff_lem p).IsPolynomialRingsExistsPred102 S ⊓ (h.norm_iff_lem p).IsPolynomialRingsExistsPred102 S' := (h.core_arithmetic_eq_lem_17920 p).matrix_eq_lem_1782 S S'
  rw [h_step_hyp_35970]
  exact Closed2.convex_measure_le_lem_3402 ((h.core_arithmetic_eq_lem_17920 p).prop_fld_224 S).1 ((h.core_arithmetic_eq_lem_17920 p).prop_fld_224 S').1 ((h.core_arithmetic_eq_lem_17920 p).prop_fld_224 (S ⊔ S')).1
    (sup_le ((h.core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102.mono le_sup_left) ((h.core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102.mono le_sup_right)) hfin (ν.n p).pt.2

theorem artin_galois_le_lem_2538 (p : CoreArithmeticNs226 L) {S S' : h.W.M.Sub Unit} (hS : h.W.ConvexMeasureNs104 S) (hS' : h.W.ConvexMeasureNs104 S') :
    val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') ≤
      ((h.core_arithmetic_eq_lem_17920 p).matrixPrimeDef_8 S S').toReal := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hc := (h.res p).prop_fld_1956 (toCoreArithmeticNs16 (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1)) (S.convex_measure_eq_lem_4092 S')
  rw [ArtinGaloisNs2246.artin_galois_prop_lem_118, ArtinGaloisNs2246.matrix_eq_lem_2920, (h.res p).matrix_linear_eq_of_finrank_lem_2,
    ArtinGaloisNs2246.artin_galois_prop_lem_868, ArtinGaloisNs2246.matrix_eq_lem_2920, ← ArtinGaloisNs2246.matrix_eq_of_ideal_prime_lem_2] at hc
  have ht := ENNReal.toReal_mono (ArtinGaloisNs2246.artin_galois_ne_lem_110 h S S' hS hS' p) hc
  rw [ConvexMeasureNs826.core_arithmetic_eq_lem_10086] at ht
  unfold ConvexMeasureNs2062.rel at ht
  rw [inf_eq_right.2 hA1] at ht
  exact ht

theorem artin_galois_le_lem_196 (p : CoreArithmeticNs226 L) (u : (h.A.res p.1.P).M.F) (lo : ℝ) (hlo : u.step lo = ⊤)
    (hhi : ∀ a, lo + 1 < a → u.step a = ⊥) {S S' : h.W.M.Sub Unit} (hS : h.W.ConvexMeasureNs104 S) (hS' : h.W.ConvexMeasureNs104 S') :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((h.res p).red S)) u + tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((h.res p).red S')) u - ((h.core_arithmetic_eq_lem_17920 p).matrixPrimeDef_8 S S').toReal ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((h.res p).red (S ⊔ S'))) u + tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((h.res p).red (S ⊓ S'))) u := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hA2 : (h.res p).red (S ⊓ S') ≤ (h.res p).red S ⊓ (h.res p).red S' :=
    le_inf ((h.res p).red.mono inf_le_left) ((h.res p).red.mono inf_le_right)
  obtain ⟨matrix_linear_le_lem_2040, -⟩ := convex_measure_le_lem_754 u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA1
  obtain ⟨-, polynomial_rings_le_lem_1078⟩ := convex_measure_le_lem_754 u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA2
  have matrix_linear_le_lem_2338 := FilteredRingGrading.convex_measure_le_lem_316 u ((h.res p).red S) ((h.res p).red S')
  have m1 := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 ((h.res p).red S) ((h.res p).red S')
  have log_sum_prod_exists_lem : val ((h.res p).red (S ⊔ S')) + val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red S) + val ((h.res p).red S') := by
    simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, (h.res p).convex_measure_eq_lem_6836]
    exact ConvexMeasureNs826.convex_measure_eq_lem_6674 S S'
  have hγ := artin_galois_le_lem_2538 h p hS hS'
  have hd : val ((h.res p).red S ⊓ (h.res p).red S') - val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') := by linarith
  rw [hd] at polynomial_rings_le_lem_1078
  have e : (lo + 1) * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) =
      lo * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) +
        (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) := by ring
  linarith

end ArtinGaloisNs2630

theorem artin_galois_le_lem_298 (ν : h.ConvexMeasureNs) (s : Finset (CoreArithmeticNs226 L)) (u : ∀ p : CoreArithmeticNs226 L, (h.A.res p.1.P).M.F)
    (hs : ∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) (lo : CoreArithmeticNs226 L → ℝ)
    (hlo : ∀ p, (u p).step (lo p) = ⊤) (hhi : ∀ p a, lo p + 1 < a → (u p).step a = ⊥)
    (h_eq_hyp_8354 : ∀ p, (u p).integrable_integral_eq_of_tendsto_lem = 0) {S S' : h.W.M.Sub Unit} (hS : h.W.ConvexMeasureNs104 S) (hS' : h.W.ConvexMeasureNs104 S') :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s u S + polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s u S' - 4 ≤ polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s u (S ⊔ S') + polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s u (S ⊓ S') := by
  classical
  have hw : ∀ p : CoreArithmeticNs226 L, 0 ≤ h.galoisLogCardDef p := fun p => by
    show 0 ≤ Real.log (p.1.P : ℕ) / Fintype.card h.D
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hdisj : Disjoint ν.supp s := by
    rw [Finset.disjoint_left]
    intro p hp hps
    exact hs p hps p hp rfl
  have IsPolyCoeffNatDegLePred6 := ConvexMeasureReductionNs.card_sum_le_lem_8 h S S' hS hS' (ν.supp ∪ s)
  rw [Finset.sum_union hdisj] at IsPolyCoeffNatDegLePred6
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at IsPolyCoeffNatDegLePred6
  have h1 : ∑ p ∈ ν.supp, (h.galoisLogCardDef p * (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 S) (ν.n p).pt.1 +
        h.galoisLogCardDef p * (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 S') (ν.n p).pt.1) ≤
      ∑ p ∈ ν.supp, (h.galoisLogCardDef p * (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 (S ⊔ S')) (ν.n p).pt.1 +
        h.galoisLogCardDef p * (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 (S ⊓ S')) (ν.n p).pt.1 +
        h.galoisLogCardDef p * ((h.core_arithmetic_eq_lem_17920 p).matrixPrimeDef_8 S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (ArtinGaloisNs2630.artin_galois_le_lem_1968 h ν p hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  have h2 : ∑ p ∈ s, (h.galoisLogCardDef p * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((h.res p).red S)) (u p) +
        h.galoisLogCardDef p * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((h.res p).red S')) (u p)) ≤
      ∑ p ∈ s, (h.galoisLogCardDef p * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((h.res p).red (S ⊔ S'))) (u p) +
        h.galoisLogCardDef p * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((h.res p).red (S ⊓ S'))) (u p) +
        h.galoisLogCardDef p * ((h.core_arithmetic_eq_lem_17920 p).matrixPrimeDef_8 S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (ArtinGaloisNs2630.artin_galois_le_lem_196 h p (u p) (lo p) (hlo p) (hhi p) hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  simp only [Finset.sum_add_distrib] at h1 h2
  unfold polynomial_rings_prop_of_mvpoly_poly_lem_412
  linarith

end AnalyticZeroFree.Field.ArtinGaloisNs2682
