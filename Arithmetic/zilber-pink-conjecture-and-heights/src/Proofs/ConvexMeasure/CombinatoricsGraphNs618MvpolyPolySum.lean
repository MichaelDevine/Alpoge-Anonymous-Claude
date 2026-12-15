module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}

def mvpolyPolySumDef_34 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) (x : K × K) : K :=
  (g 0 0 : K) * x.1 + (g 0 1 : K) * x.2

open Classical in
def coreArithmeticDef_210 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (nd : Fin k → OnePoint K)
    (z : OnePoint K → M.F) (R : ℕ) (s : OnePoint K) : M.F :=
  cardDef_78 (Finset.univ.image nd) z R s

theorem convex_measure_eq_of_matrix_lem_70 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k)
    {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hg : ∀ v, D.g v = matrixMatrixDef_262 K (submoduleZmodDef_2 v)) (v : Fin k) (x : K × K) :
    D.matrix_linear_prop_of_mvpoly_poly_lem_16 v x = mvpolyPolySumDef_34 (submoduleZmodDef_2 v) x := by
  simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, mvpolyPolySumDef_34, hg, convex_measure_eq_of_matrix_lem_14]

def matrixDetDef_88 {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) (hfin : ∀ v, A.ConvexMeasureReductionNs2 (y v)) (Hn : ℕ) (hH : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ Hn) :
    MatrixLinearNs110.WittSubspaceNs624 A k :=
  { matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy with submoduleZmodDef_2 := submoduleZmodDef_2, cast := fun _ => rfl, one := diff_det_eq_of_matrix_lem_6, fin := hfin, H := Hn, bound := hH }

theorem convex_measure_eq_of_matrix_det_lem_4 {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) : ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy).PolynomialRingsNs1248 : ℝ) = k * R := by
  simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, matrixDetDef_40]

theorem convex_measure_prop_of_matrix_det_lem_16 {k : ℕ} {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z (nd v)) R) {s : OnePoint ℚ} (hs : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * p.2 = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * p.1) :
    coreArithmeticDef_210 nd z R s = (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz).convex_measure_eq_lem_120 (primeDef p) := by
  classical
  unfold coreArithmeticDef_210
  exact convex_measure_prop_of_matrix_det_lem diff_det_eq_of_matrix_lem_6 hap hp hoff hnd (fun u => by simp) z hz hs

theorem convex_measure_prop_of_matrix_det_lem_10 (hA : d.IsLogLePred30 2000) {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.ConvexMeasureReductionNs2 (z (nd v))) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * p.2 = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * p.1) :
    A.ConvexMeasureReductionNs2 (coreArithmeticDef_210 nd z R s) ∧ ConvexMeasureExactNs (coreArithmeticDef_210 nd z R s) (k * R) ∧
      (coreArithmeticDef_210 nd z R s).integrable_integral_eq_of_tendsto_lem = ∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem ∧
      ∃ IsSumPrimeExistsPred2 : Nat.Primes → ℝ, (∀ P, 0 ≤ IsSumPrimeExistsPred2 P) ∧
        (∀ T : Finset Nat.Primes, ∑ P ∈ T, IsSumPrimeExistsPred2 P * Real.log P ≤
          2 * k * R * (∑ v, d.D (z (nd v)) + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ P : Nat.Primes,
          (Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0) →
          (∀ v, ¬ ((P : ℕ) : ℤ) ∣ submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2) →
          ∀ matrix_linear_eq_zero_lem_434 : Fin k → OnePoint (PrimeZmodPrimeStruct P), (∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (matrix_linear_eq_zero_lem_434 v)) = 0) →
          ∀ z' : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F, (∀ v, z' (matrix_linear_eq_zero_lem_434 v) = A.primeDef_126 P (z (nd v))) →
          ∀ s' : OnePoint (PrimeZmodPrimeStruct P), (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s').1 * (p.2 : PrimeZmodPrimeStruct P) = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s').2 * (p.1 : PrimeZmodPrimeStruct P) →
            dist (A.primeDef_126 P (coreArithmeticDef_210 nd z R s)) (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 z' R s') ^ 2 ≤ 4 * k * R * IsSumPrimeExistsPred2 P := by
  classical
  set D := matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz with hD
  set E := matrixDetDef_88 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := convex_measure_prop_of_matrix_det_lem_16 diff_det_eq_of_matrix_lem_6 hap hp hoff hnd z hz hs
  have e1 : (E.PolynomialRingsNs1248 : ℝ) = k * R := convex_measure_eq_of_matrix_det_lem_4 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have matrix_linear_eq_lem_9940 : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  have h_step_hyp_15780 : coreArithmeticDef_210 nd z R s = D.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) := by
    unfold coreArithmeticDef_210
    exact convex_measure_eq_lem_220 D _ z R nd (fun u => by simp) (fun v => by rw [convex_measure_eq_of_matrix_lem_70 D (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact MatrixLinearNs110.witt_subspace_eq_lem_3204 D hfin (primeDef p)
  · rw [h_step_hyp_15780, ← e1]
    exact matrix_linear_le_lem_470 (ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 D (coprime_abs_ne_zero_lem_2 s))
  · rw [h_step_hyp_15780]
    exact ConvexMeasureNs2026.Data2.sum_eq_lem_2154 D (coprime_abs_ne_zero_lem_2 s)
  · obtain ⟨IsSumPrimeExistsPred2, h0, hS, h_step_hyp_26672⟩ := hA.goodReduction E
    refine ⟨IsSumPrimeExistsPred2, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, matrix_linear_eq_lem_9940]
      ring_nf
    · intro P hP h_step_hyp_23500 matrix_linear_eq_zero_lem_434 h_step_hyp_410 z' hz' s' hs'
      obtain ⟨E', h_exp_le_hyp_114⟩ := MatrixLinearNs110.WittSubspaceNs624.convex_measure_exists_of_prime_lem_4 E P hP
      have hg' : ∀ v, E'.g v = matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (submoduleZmodDef_2 v) := h_exp_le_hyp_114.1
      have hp' : ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) ≠ 0 := convex_measure_ne_zero_of_coprime_lem (P : ℕ) P.2.ne_one hp
      have h_step_hyp_20590 : E'.MatrixLinearNs2764 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) := by
        refine ⟨hp', fun v => ?_⟩
        rw [convex_measure_eq_of_matrix_lem_70 E' hg']
        show (submoduleZmodDef_2 v 0 0 : PrimeZmodPrimeStruct P) * (p.1 : PrimeZmodPrimeStruct P) + (submoduleZmodDef_2 v 0 1 : PrimeZmodPrimeStruct P) * (p.2 : PrimeZmodPrimeStruct P) ≠ 0
        have h1 : ((submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 : ℤ) : PrimeZmodPrimeStruct P) ≠ 0 := by
          rw [Ne, CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) (P : ℕ)]
          exact h_step_hyp_23500 v
        push_cast at h1
        exact h1
      have hb := (h_step_hyp_26672 P E' h_exp_le_hyp_114).2 p h_step_hyp_20590
      have hF' : coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 z' R s' = E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) := by
        unfold coreArithmeticDef_210
        rw [convex_measure_eq_lem_220 E' _ z' R matrix_linear_eq_zero_lem_434 (fun u => by simp) (fun v => by rw [convex_measure_eq_of_matrix_lem_70 E' hg']; exact h_step_hyp_410 v)
          (fun v => by rw [h_exp_le_hyp_114.2.1 v, hz' v]; rfl) (fun v => by rw [h_exp_le_hyp_114.2.2]; exact le_rfl) s']
        exact convex_measure_eq_lem_3272 E' (coprime_abs_ne_zero_lem_2 s') h_step_hyp_20590 hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.PolynomialRingsNs1248 : ℝ) * IsSumPrimeExistsPred2 P := hb
        _ = 4 * k * R * IsSumPrimeExistsPred2 P := by rw [e1]; ring

theorem convex_measure_prop_of_matrix_det_lem_18 (hA : d.IsLogLePred30 2000) {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.ConvexMeasureReductionNs2 (z (nd v))) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * p.2 = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * p.1) :
    d.D (coreArithmeticDef_210 nd z R s) ≤ ∑ v, d.D (z (nd v)) + ((k : ℝ) * R) ^ 2 * ht p +
      2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) := by
  set E := matrixDetDef_88 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := convex_measure_prop_of_matrix_det_lem_16 diff_det_eq_of_matrix_lem_6 hap hp hoff hnd z hz hs
  have e1 : (E.PolynomialRingsNs1248 : ℝ) = k * R := convex_measure_eq_of_matrix_det_lem_4 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have matrix_linear_eq_lem_9940 : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  rw [hF]
  refine (hA.val_fld_4722 E p hp (convex_measure_prop_of_matrix_det_lem_2 diff_det_eq_of_matrix_lem_6 hap hp hoff _ R hz)).trans (le_of_eq ?_)
  rw [e1, e2, matrix_linear_eq_lem_9940]
  ring_nf

end AnalyticZeroFree
