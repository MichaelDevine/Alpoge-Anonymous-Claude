module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPolySum
public import Proofs.ArtinGalois.CombinatoricsGraphNs618DetEqMatrix
import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsMatrixMatrixEqPred14 {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (x : K × K) : K :=
  f (g 0 0) * x.1 + f (g 0 1) * x.2

theorem convex_measure_eq_of_matrix_lem_70 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) (f : 𝓞 L →+* K)
    {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hg : ∀ v, D.g v = (submoduleZmodDef_2 v).map f) (v : Fin k) (x : K × K) :
    D.matrix_linear_prop_of_mvpoly_poly_lem_16 v x = IsMatrixMatrixEqPred14 f (submoduleZmodDef_2 v) x := by
  simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, IsMatrixMatrixEqPred14, hg]

def matrixDetDef_88 (w : CombinatoricsGraphNs232 L) {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) (hfin : ∀ v, w.ConvexMeasureReductionNs2 (y v)) (Hn : ℕ) (h_le_hyp_10888 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ Hn) : w.ArtinGaloisNs1830 k :=
  { matrixDetDef_40 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy with
    submoduleZmodDef_2 := submoduleZmodDef_2
    cast := fun _ => rfl
    one := diff_det_eq_of_matrix_lem_6
    fin := hfin
    H := Hn
    one_le := h_le_hyp_10888
    bound := hH }

theorem convex_measure_eq_of_matrix_det_lem_4 (w : CombinatoricsGraphNs232 L) {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) : ((matrixDetDef_40 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy).PolynomialRingsNs1248 : ℝ) = k * R := by
  simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, matrixDetDef_40]

theorem convex_measure_prop_of_matrix_det_lem_16 (w : CombinatoricsGraphNs232 L) {k : ℕ} {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, IsMatrixMatrixEqPred14 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z (nd v)) R) {s : OnePoint L} (hs : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * (p.2 : L) = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * (p.1 : L)) :
    coreArithmeticDef_210 nd z R s = (matrixDetDef_40 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz).convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L)) := by
  classical
  unfold coreArithmeticDef_210
  exact convex_measure_prop_of_matrix_det_lem w diff_det_eq_of_matrix_lem_6 hap hp hoff hnd (fun u => by simp) z hz hs

theorem convex_measure_prop_of_matrix_det_lem_10 (w : CombinatoricsGraphNs232 L) {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) {Hn : ℕ} (h_le_hyp_10888 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ Hn) {p : 𝓞 L × 𝓞 L} (hp : IsCoprime p.1 p.2)
    (hp₁ : NumberField.house (p.1 : L) ≤ Hn) (hp₂ : NumberField.house (p.2 : L) ≤ Hn)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, IsMatrixMatrixEqPred14 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.ConvexMeasureReductionNs2 (z (nd v))) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z (nd v)) R)
    (s : OnePoint L) (hs : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * (p.2 : L) = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * (p.1 : L)) :
    w.ConvexMeasureReductionNs2 (coreArithmeticDef_210 nd z R s) ∧ ConvexMeasureExactNs (coreArithmeticDef_210 nd z R s) (k * R) ∧
      (coreArithmeticDef_210 nd z R s).integrable_integral_eq_of_tendsto_lem = ∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem ∧
      ∃ IsSumPrimeExistsPred2 : CoreArithmeticNs226 L → ℝ, (∀ q, 0 ≤ IsSumPrimeExistsPred2 q) ∧
        (∀ T : Finset (CoreArithmeticNs226 L), ∑ q ∈ T, IsSumPrimeExistsPred2 q * w.galoisLogCardDef q ≤
          2 * k * R * (∑ v, w.height_2 (z (nd v)) + w.artinGaloisDef_1328 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ q : CoreArithmeticNs226 L,
          (Pairwise fun v v' => q.1.ι (submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0) ≠ 0) →
          (∀ v, q.1.ι (submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2) ≠ 0) →
          ∀ matrix_linear_eq_zero_lem_434 : Fin k → OnePoint (PrimeZmodPrimeStruct q.1.P), (∀ v, IsMatrixMatrixEqPred14 q.1.ι (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (matrix_linear_eq_zero_lem_434 v)) = 0) →
          ∀ z' : OnePoint (PrimeZmodPrimeStruct q.1.P) → (w.A.res q.1.P).M.F, (∀ v, z' (matrix_linear_eq_zero_lem_434 v) = w.primeDef_126 q (z (nd v))) →
          ∀ s' : OnePoint (PrimeZmodPrimeStruct q.1.P), (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s').1 * q.1.ι p.2 = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s').2 * q.1.ι p.1 →
            dist (w.primeDef_126 q (coreArithmeticDef_210 nd z R s)) (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 z' R s') ^ 2 ≤ 4 * k * R * IsSumPrimeExistsPred2 q := by
  classical
  set D := matrixDetDef_40 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz with hD
  set E := matrixDetDef_88 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz hfin Hn h_le_hyp_10888 hH with hE
  have hF := convex_measure_prop_of_matrix_det_lem_16 w diff_det_eq_of_matrix_lem_6 hap hp hoff hnd z hz hs
  have e1 : (E.PolynomialRingsNs1248 : ℝ) = k * R := convex_measure_eq_of_matrix_det_lem_4 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have matrix_linear_eq_lem_9940 : (∑ v, w.height_2 (E.z v)) = ∑ v, w.height_2 (z (nd v)) := rfl
  have h_step_hyp_20062 : D.MatrixLinearNs2764 ((p.1 : L), (p.2 : L)) := convex_measure_prop_of_matrix_det_lem_2 w diff_det_eq_of_matrix_lem_6 hap hp hoff _ R hz
  have h_step_hyp_15780 : coreArithmeticDef_210 nd z R s = D.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) := by
    unfold coreArithmeticDef_210
    exact convex_measure_eq_lem_220 D _ z R nd (fun u => by simp)
      (fun v => by rw [convex_measure_eq_of_matrix_lem_70 D (algebraMap (𝓞 L) L) (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  have hp0 : p ≠ 0 := fun h0 => by
    have h1 : p.1 = 0 := congrArg Prod.fst h0
    have h2 : p.2 = 0 := congrArg Prod.snd h0
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    have hN : w.ConvexMeasureReductionNs2 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L))) := (w.val_fld_6436.node E p Hn hp0 h_le_hyp_10888 hp₁ hp₂).1
    rwa [ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 D h_step_hyp_20062] at hN
  · rw [h_step_hyp_15780, ← e1]
    exact matrix_linear_le_lem_470 (ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 D (coprime_abs_ne_zero_lem_2 s))
  · rw [h_step_hyp_15780]
    exact ConvexMeasureNs2026.Data2.sum_eq_lem_2154 D (coprime_abs_ne_zero_lem_2 s)
  · obtain ⟨IsSumPrimeExistsPred2, h0, hS, h_step_hyp_26672⟩ := w.val_fld_6436.goodReduction E
    refine ⟨IsSumPrimeExistsPred2, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, matrix_linear_eq_lem_9940]
      ring_nf
    · intro q h_step_hyp_55850 h_step_hyp_19256 matrix_linear_eq_zero_lem_434 h_step_hyp_410 z' hz' s' hs'
      let E' : ConvexMeasureNs2026.Data2 (w.A.res q.1.P).M k :=
        { g := fun v => (submoduleZmodDef_2 v).map q.1.ι
          det := fun v => by
            rw [det_eq_of_matrix_lem_76 _ _ (diff_det_eq_of_matrix_lem_6 v)]
            exact one_ne_zero
          IsMatrixLePred24 := fun v v' hvv' => artin_galois_prop_lem_1294 _ (h_step_hyp_55850 hvv')
          z := fun v => w.primeDef_126 q (z (nd v))
          R := fun _ => R
          int := fun v => (w.res q).core_arithmetic_eq_lem_15428 (hz v) }
      have h_exp_le_hyp_114 : E.ArtinGaloisNs1788 q E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
      have hp' : (q.1.ι p.1, q.1.ι p.2) ≠ 0 := by
        intro h0
        have hc := hp.map q.1.ι
        rw [show q.1.ι p.1 = 0 from congrArg Prod.fst h0, show q.1.ι p.2 = 0 from congrArg Prod.snd h0] at hc
        exact not_isCoprime_zero_zero hc
      have h_step_hyp_20590 : E'.MatrixLinearNs2764 (q.1.ι p.1, q.1.ι p.2) := by
        refine ⟨hp', fun v => ?_⟩
        rw [convex_measure_eq_of_matrix_lem_70 E' q.1.ι (fun _ => rfl)]
        have h1 := h_step_hyp_19256 v
        rw [map_add, map_mul, map_mul] at h1
        exact h1
      have hb := (h_step_hyp_26672 q E' h_exp_le_hyp_114).2 p h_step_hyp_20590
      have hF' : coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 z' R s' = E'.convex_measure_eq_lem_120 (q.1.ι p.1, q.1.ι p.2) := by
        unfold coreArithmeticDef_210
        rw [convex_measure_eq_lem_220 E' _ z' R matrix_linear_eq_zero_lem_434 (fun u => by simp)
          (fun v => by rw [convex_measure_eq_of_matrix_lem_70 E' q.1.ι (fun _ => rfl)]; exact h_step_hyp_410 v)
          (fun v => (hz' v).symm) (fun v => le_rfl) s']
        exact convex_measure_eq_lem_3272 E' (coprime_abs_ne_zero_lem_2 s') h_step_hyp_20590 hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.PolynomialRingsNs1248 : ℝ) * IsSumPrimeExistsPred2 q := hb
        _ = 4 * k * R * IsSumPrimeExistsPred2 q := by rw [e1]; ring

theorem convex_measure_prop_of_matrix_det_lem_18 (w : CombinatoricsGraphNs232 L) {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) {Hn : ℕ} (h_le_hyp_10888 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * (p.1 : 𝓞 L) + submoduleZmodDef_2 v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, IsMatrixMatrixEqPred14 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.ConvexMeasureReductionNs2 (z (nd v))) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z (nd v)) R)
    (s : OnePoint L) (hs : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * (p.2 : L) = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * (p.1 : L)) :
    w.height_2 (coreArithmeticDef_210 nd z R s) ≤ ∑ v, w.height_2 (z (nd v)) +
      w.artinGaloisDef_1328 * ((k : ℝ) * R) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * R + 1)) + ht p) := by
  have hc1 : (((p.1 : 𝓞 L)) : L) = (p.1 : L) := map_intCast (algebraMap (𝓞 L) L) p.1
  have norm_le_lem_26 : (((p.2 : 𝓞 L)) : L) = (p.2 : L) := map_intCast (algebraMap (𝓞 L) L) p.2
  set E := matrixDetDef_88 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz hfin Hn h_le_hyp_10888 hH with hE
  have hF : coreArithmeticDef_210 nd z R s = E.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L)) := by
    rw [convex_measure_prop_of_matrix_det_lem_16 (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w diff_det_eq_of_matrix_lem_6 hap hp.intCast hoff hnd z hz
      (by simpa [hc1, norm_le_lem_26] using hs)]
    simp only [hc1, norm_le_lem_26]
    rfl
  have h_step_hyp_20062 : E.MatrixLinearNs2764 ((p.1 : L), (p.2 : L)) := by
    have h := convex_measure_prop_of_matrix_det_lem_2 (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w diff_det_eq_of_matrix_lem_6 hap hp.intCast hoff (fun v => z (nd v)) R hz
    simp only [hc1, norm_le_lem_26] at h
    exact h
  have e1 : (E.PolynomialRingsNs1248 : ℝ) = k * R := convex_measure_eq_of_matrix_det_lem_4 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have matrix_linear_eq_lem_9940 : (∑ v, w.height_2 (E.z v)) = ∑ v, w.height_2 (z (nd v)) := rfl
  rw [hF]
  refine (((w.val_fld_6436.schemes_curves_eq_lem_2522 E).2 p hp h_step_hyp_20062).2).trans (le_of_eq ?_)
  rw [e1, e2, matrix_linear_eq_lem_9940]

theorem artin_galois_prop_of_matrix_det_lem_22 (w : CombinatoricsGraphNs232 L) {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) {Hn : ℕ} (h_le_hyp_10888 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ Hn) (u : 𝓞 L)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * u + submoduleZmodDef_2 v 0 1 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, IsMatrixMatrixEqPred14 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.ConvexMeasureReductionNs2 (z (nd v))) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z (nd v)) R)
    (s : OnePoint L) (hs : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * (u : L)) :
    w.height_2 (coreArithmeticDef_210 nd z R s) ≤ ∑ v, w.height_2 (z (nd v)) +
      w.artinGaloisDef_1328 * ((k : ℝ) * R) ^ 2 * Real.log (2 * (Hn + NumberField.house (u : L)) * ((k : ℝ) * R + 1)) := by
  have h1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
  have h_ne_zero_hyp_154 : ∀ v, submoduleZmodDef_2 v 0 0 * u + submoduleZmodDef_2 v 0 1 * 1 ≠ 0 := fun v => by simpa using hoff v
  set E := matrixDetDef_88 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz hfin Hn h_le_hyp_10888 hH with hE
  have hF : coreArithmeticDef_210 nd z R s = E.convex_measure_eq_lem_120 ((u : L), 1) := by
    rw [convex_measure_prop_of_matrix_det_lem_16 (p := (u, 1)) w diff_det_eq_of_matrix_lem_6 hap isCoprime_one_right h_ne_zero_hyp_154 hnd z hz (by simpa [h1] using hs)]
    simp only [h1]
    rfl
  have h_step_hyp_20062 : E.MatrixLinearNs2764 ((u : L), 1) := by
    have h := convex_measure_prop_of_matrix_det_lem_2 (p := (u, 1)) w diff_det_eq_of_matrix_lem_6 hap isCoprime_one_right h_ne_zero_hyp_154 (fun v => z (nd v)) R hz
    simp only [h1] at h
    exact h
  have e1 : (E.PolynomialRingsNs1248 : ℝ) = k * R := convex_measure_eq_of_matrix_det_lem_4 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have matrix_linear_eq_lem_9940 : (∑ v, w.height_2 (E.z v)) = ∑ v, w.height_2 (z (nd v)) := rfl
  rw [hF]
  refine (((w.val_fld_6436.schemes_curves_eq_lem_2522 E).1 u h_step_hyp_20062).2).trans (le_of_eq ?_)
  rw [e1, e2, matrix_linear_eq_lem_9940]

end AnalyticZeroFree.Field.Quantitative
