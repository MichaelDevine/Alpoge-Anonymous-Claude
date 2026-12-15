module

public import Proofs.ConvexMeasure.FieldIntegrableEq136
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart12
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart59
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1972Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCutIntegrableEq96
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem convex_measure_eq_of_matrix_lem_24 {K : Type} [CommRing K] {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A : M.Sub ι) (L : M.Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (A ⊓ L.tensorLiouvilleDef_10 t) = ConvexMeasureNs826.matrixLinearDef_900 A - ConvexMeasureNs826.matrixLinearDef_900 (A.map t) + ConvexMeasureNs826.matrixLinearDef_900 (A.map t ⊓ L) := by
  have h1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t (A ⊓ L.tensorLiouvilleDef_10 t)
  have h2 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t A
  rw [CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14] at h1
  have h3 : A ⊓ L.tensorLiouvilleDef_10 t ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ = A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (CoreArithmeticNs170.Sub.matrix_le_lem_8 t bot_le)]
  rw [h3] at h1
  linarith

theorem convex_measure_le_of_matrix_det_lem_16 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (matrixMatrixDef_86 g q e) ≤ 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q := by
  have hF : IsUnit (matrixDef_736 g e).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 hg e)
  have h1 : (matrixDef_736 g e)⁻¹ * matrixDef_736 g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : matrixDef_736 g e * (matrixDef_736 g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold matrixMatrixDef_86
  rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 g e)).map (trunc K q e)) e

theorem det_ne_zero_of_matrix_lem_48 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem convex_measure_le_of_matrix_lem_36 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : M.Sub κ)
    (L : M.Sub κ') : Z.red (A ⊓ L.tensorLiouvilleDef_10 (toF t)) ≤ Z.red A ⊓ (Z.red L).tensorLiouvilleDef_10 (t.map ι) := by
  refine le_inf (Z.red.mono inf_le_left) ((CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 _).le_iff_le.1 ?_)
  refine (Z.convex_measure_le_of_matrix_lem_34 t _).trans (Z.red.mono ?_)
  exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans ((CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 _).l_u_le L)

theorem convex_measure_le_of_matrix_det_lem_18 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (PrimeZmodPrimeStruct P)} (hgx : g.map ι = matrixDef_26 x) {z : M.F} {n : ℕ} (hz : ConvexMeasureNs836 z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    𝔟.matrixDef_630 (toF g) z n ≤ (Z.coreArithmeticDef_2102 𝔟).matrixDef_630 (matrixDef_26 x) (Z.primeDef_126 z) n + Z.nat_deg_exists_lem 𝔟 x q := by
  have h_eq_hyp_4166 := det_ne_zero_of_matrix_lem_48 (𝔽 := 𝔽) hg
  obtain ⟨-, hrk, -, -⟩ := Z.core_arithmetic_le_lem_3686 h
  have hL : Z.red (matrixDef_52 z n) = matrixDef_52 (Z.primeDef_126 z) n := (Z.core_arithmetic_eq_lem_10366 z n).symm
  have key : ∀ e, ConvexMeasureNs826.matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (toF g) (2 * n) ⊓ matrixDef_52 z n) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (toF g) (2 * n)) +
        ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2102 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 x) (2 * n) ⊓ matrixDef_52 (Z.primeDef_126 z) n) -
        ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2066 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 x) (2 * n) e)) := by
    intro e
    set t : Matrix (Fin (2 * n)) (Fin e) O := trunc O (2 * n) e * matrixDef_736 g.adjugate e with ht
    have hj : matrixMatrixDef_86 (toF (𝔽 := 𝔽) g) (2 * n) e = toF t := core_arithmetic_prop_of_matrix_det_lem_10 hg (2 * n) e
    have h_step_hyp_15650 : matrixMatrixDef_86 (matrixDef_26 x) (2 * n) e = t.map ι := by
      rw [← hgx]; exact core_arithmetic_eq_of_matrix_det_lem_18 ι hg (2 * n) e
    have e1 := convex_measure_eq_of_matrix_lem_24 (toF (𝔽 := 𝔽) t) (𝔟.b e) (matrixDef_52 z n)
    have e2 : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e ⊓ (matrixDef_52 z n).tensorLiouvilleDef_10 (toF t)) ≤
        ConvexMeasureNs826.matrixLinearDef_900 (M := R) (Z.red (𝔟.b e) ⊓ (matrixDef_52 (Z.primeDef_126 z) n).tensorLiouvilleDef_10 (t.map ι)) := by
      rw [← Z.convex_measure_eq_lem_6836 (𝔟.b e ⊓ (matrixDef_52 z n).tensorLiouvilleDef_10 (toF t)), ← hL]
      exact ConvexMeasureNs826.core_arithmetic_le_lem_1328 (Z.convex_measure_le_of_matrix_lem_36 t _ _)
    have matrix_linear_eq_lem_9940 := convex_measure_eq_of_matrix_lem_24 (t.map ι) (Z.red (𝔟.b e)) (matrixDef_52 (Z.primeDef_126 z) n)
    have hsub : (Z.red (𝔟.b e)).map (t.map ι) ≤ (Z.coreArithmeticDef_2102 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 x) (2 * n) := by
      rw [← h_step_hyp_15650]
      exact (le_iSup (fun e => (Z.coreArithmeticDef_2066 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 x) (2 * n) e)) e).trans
        (Z.convex_measure_le_of_zmod_lem_164 h x (2 * n))
    have matrix_linear_eq_lem_662 : ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.red (𝔟.b e)).map (t.map ι) ⊓ matrixDef_52 (Z.primeDef_126 z) n) ≤
        ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2102 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 x) (2 * n) ⊓ matrixDef_52 (Z.primeDef_126 z) n) :=
      ConvexMeasureNs826.core_arithmetic_le_lem_1328 (inf_le_inf_right _ hsub)
    have matrix_linear_eq_lem_8308 := Z.convex_measure_eq_lem_6836 (𝔟.b e)
    have hX : (𝔟.b e).map (toF t) ≤ 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (toF g) (2 * n) := by
      rw [← hj]; exact convex_measure_le_of_matrix_det_lem_16 𝔟 h_eq_hyp_4166 (2 * n) e
    have hm := ConvexMeasureNs826.convex_measure_eq_lem_6674 ((𝔟.b e).map (toF t)) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (toF g) (2 * n) ⊓ matrixDef_52 z n)
    have h7 : (𝔟.b e).map (toF t) ⊓ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (toF g) (2 * n) ⊓ matrixDef_52 z n) =
        (𝔟.b e).map (toF t) ⊓ matrixDef_52 z n := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have h_dvd_hyp_98 : ConvexMeasureNs826.matrixLinearDef_900 ((𝔟.b e).map (toF t) ⊔ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (toF g) (2 * n) ⊓ matrixDef_52 z n)) ≤
        ConvexMeasureNs826.matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (toF g) (2 * n)) := ConvexMeasureNs826.core_arithmetic_le_lem_1328 (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.red (𝔟.b e)).map (matrixMatrixDef_86 (matrixDef_26 x) (2 * n) e))
    rw [h_step_hyp_15650]
    linarith
  have hlim := (Z.tendsto_eq_of_zmod_lem_4 𝔟 x (2 * n)).const_sub
    (ConvexMeasureNs826.matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (toF g) (2 * n)) +
      ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2102 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 x) (2 * n) ⊓ matrixDef_52 (Z.primeDef_126 z) n))
  have matrix_eq_zero_lem_168 := ge_of_tendsto' hlim key
  have h_eq_hyp_4362 := MatrixLinearNs1896.convex_measure_eq_lem_3672 𝔟 h_eq_hyp_4166 (2 * n)
  have hom : Z.nat_deg_exists_lem 𝔟 x (2 * n) ≤ Z.nat_deg_exists_lem 𝔟 x q := Z.det_mono_ne_zero_lem h x hq
  unfold MatrixLinearNs1896.matrixDef_630
  unfold nat_deg_exists_lem at hom
  rw [hrk]
  unfold nat_deg_exists_lem
  push_cast at h_eq_hyp_4362 hom ⊢
  linarith

theorem convex_measure_le_of_matrix_det_lem_12 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (PrimeZmodPrimeStruct P)} (hgx : g.map ι = matrixDef_26 x) {z : M.F} {n : ℕ} (hz : ConvexMeasureNs836 z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrixDef_630 (toF g) z n ≤ (Z.coreArithmeticDef_1148 c).matrixDef_630 (matrixDef_26 x) (Z.primeDef_126 z) n + Z.CoreArithmeticNs28 c x q := by
  have h_eq_hyp_4166 := det_ne_zero_of_matrix_lem_48 (𝔽 := 𝔽) hg
  have hdx : (matrixDef_26 x).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have hz' := Z.core_arithmetic_eq_lem_15428 hz
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).matrixDef_630 (toF g) z n - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0 :=
    ConvexMeasureNs168.integrable_supp_integral_eq_lem c (fun 𝔟 => 𝔟.matrixDef_630 (toF g) z n)
      (by rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 h_eq_hyp_4166 hz, ConvexMeasureNs2080.convex_measure_eq_zero_lem_618])
      (by rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 h_eq_hyp_4166 hz, FilteredRingGrading.convex_measure_eq_lem_2104])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.coreArithmeticDef_1148 c).step a).matrixDef_630 (matrixDef_26 x) (Z.primeDef_126 z) n - if a < 0 then (Z.primeDef_126 z).integrable_integral_eq_of_tendsto_lem else 0 :=
    ConvexMeasureNs168.integrable_supp_integral_eq_lem (Z.coreArithmeticDef_1148 c) (fun 𝔟 => 𝔟.matrixDef_630 (matrixDef_26 x) (Z.primeDef_126 z) n)
      (by rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hdx hz', ConvexMeasureNs2080.convex_measure_eq_zero_lem_618])
      (by rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hdx hz', FilteredRingGrading.convex_measure_eq_lem_2104])
  have hO := Z.integrable_eq_of_zmod_lem c x q
  have hm : (Z.primeDef_126 z).integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem := (Z.convex_measure_eq_lem_1674 z).1
  have matrix_linear_exists_lem_288 : ∀ a, ((c.step a).matrixDef_630 (toF g) z n - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) ≤
      (((Z.coreArithmeticDef_1148 c).step a).matrixDef_630 (matrixDef_26 x) (Z.primeDef_126 z) n - if a < 0 then (Z.primeDef_126 z).integrable_integral_eq_of_tendsto_lem else 0) +
        Z.nat_deg_exists_lem (c.step a) x q := by
    intro a
    have hs := Z.convex_measure_le_of_matrix_det_lem_18 (c.deg a) hg hgx hz hq
    have hst : (Z.coreArithmeticDef_1148 c).step a = Z.coreArithmeticDef_2102 (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.matrixDef_630 (toF g) z n = ∫ a, ((c.step a).matrixDef_630 (toF g) z n - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) := rfl
    _ ≤ ∫ a, ((((Z.coreArithmeticDef_1148 c).step a).matrixDef_630 (matrixDef_26 x) (Z.primeDef_126 z) n -
          if a < 0 then (Z.primeDef_126 z).integrable_integral_eq_of_tendsto_lem else 0) + Z.nat_deg_exists_lem (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) matrix_linear_exists_lem_288
    _ = (Z.coreArithmeticDef_1148 c).matrixDef_630 (matrixDef_26 x) (Z.primeDef_126 z) n + Z.CoreArithmeticNs28 c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
