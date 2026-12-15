module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs362ConvexMeasureEqPart3
public import Proofs.CoreArithmetic.ConvexMeasureNs606CoreArithmeticEq
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureNePart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.MatrixLinear.ConvexMeasureNs534ConvexMeasureNe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs606

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CombinatoricsGraphNs104
open PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_le_lem_3570 {K : Type} [Field K] {M : ConvexMeasureNs826 K} {y : M.F} {ρ R : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ)
    (hρ : ρ ≤ R) : ConvexMeasureNs2026.ConvexMeasureNs836 y R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hR : (ρ : ℝ) ≤ R := by exact_mod_cast hρ
  refine ⟨h1, ?_, ?_⟩
  · apply top_unique
    rw [← h2]
    exact y.anti (by linarith)
  · apply le_bot_iff.mp
    rw [← h3]
    exact y.anti (by linarith)

theorem convex_measure_eq_lem_2898 {K : Type} [Field K] {M : ConvexMeasureNs826 K} {y : M.F} {R : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y R) :
    ConvexMeasureNs2026.convex_measure_eq_lem_3002 R y = y := by
  unfold ConvexMeasureNs2026.convex_measure_eq_lem_3002
  rw [Heights.CoreArithmeticNs1618.convex_measure_le_lem_2782 h]
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.convex_measure_eq_lem_5548]
  simp only [zero_add, sub_zero, div_one, one_mul]
  exact (h.1 a).symm

theorem convex_measure_prop_lem_266 {K : Type} [Field K] {M : ConvexMeasureNs826 K} {ι : Type} (u : ι → M.F) {R : ℕ}
    (hu : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (u i) R) (l : List ι) :
    ConvexMeasureNs2026.ConvexMeasureNs836 ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using ConvexMeasureNs2096.convex_measure_iff_lem_104
  | cons a l ih =>
    have h := core_arithmetic_prop_lem_2384 (hu a) ih
    have e : (a :: l).length * R = R + l.length * R := by
      rw [List.length_cons]
      ring
    rw [e]
    exact h

theorem convex_measure_eq_lem_5608 {Γ : Type} {Z : towerBound → Γ} {y : w.A.M.F} (h : ConvexMeasureConeNs2 Z y) (t : ℝ≥0) (R : ℕ) :
    ConvexMeasureConeNs2 Z (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) := by
  intro g hg
  have e : g • ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (g • (t • y)) := by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14]
    exact ConvexMeasureNs534.artin_galois_prop_lem_1504 (w.A.act.hom g) (w.A.prop_fld_1460 g Unit) R (t • y)
  rw [e, smul_comm g t y, h g hg]

theorem artin_galois_prop_lem_182 {ι Γ : Type} (Z : towerBound → Γ) (u : ι → w.A.M.F) (l : List ι) (h : ∀ i ∈ l, ConvexMeasureConeNs2 Z (u i)) :
    ConvexMeasureConeNs2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  intro g hg
  induction l with
  | nil => exact convex_measure_eq_zero_lem_972 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [convex_measure_eq_lem_3814, h a List.mem_cons_self g hg, ih fun i hi => h i (List.mem_cons_of_mem a hi)]

theorem convex_measure_eq_lem_738 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    (A : ∀ α, towerBound → Γ' α) (hA : MatrixLinearNs1134 fun ω α => A α ω) (p : σ → Prop) [DecidablePred p] [Fintype {β // p β}] (a : σ)
    (ha : ¬ p a) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (A a) fun ω (β : {β // p β}) => A β ω) := by
  have hpi := (convex_measure_iff_lem_316 (E := A)).mp hA
  have h2 := convex_measure_eq_lem_4042 hA (Equiv.piEquivPiSubtypeProd p Γ')
  have h3 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (β : {β // p β}) => A β ω) fun ω (β : {β // ¬ p β}) => A β ω) := h2
  obtain ⟨val_fld_4958, -, hI⟩ := convex_measure_iff_lem_102.mp h3
  have hI' : Indep (A a) fun ω (β : {β // p β}) => A β ω := by
    refine (hI.mono (core_arithmetic_eq_lem_17244 _) ?_).symm
    intro ω ω' h
    exact congrFun h ⟨a, ha⟩
  exact convex_measure_iff_lem_102.mpr ⟨hpi.1 a, val_fld_4958, hI'⟩

theorem convex_measure_eq_of_matrix_det_lem_6 {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) (y : Fin k → w.A.M.F)
    (R₁ R₂ : ℕ) (h₁ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R₁) (h₂ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R₂) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R₁ h₁).matrixLinearDef_38.convex_measure_eq_lem_120 p = (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R₂ h₂).matrixLinearDef_38.convex_measure_eq_lem_120 p := by
  have hd := ConvexMeasureNs2026.sum_le_lem_754 (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R₁ h₁) (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R₂ h₂) rfl p hp
  have h0 : ∑ v, dist ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R₁ h₁).z v) ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R₂ h₂).z v) = 0 :=
    Finset.sum_eq_zero fun v _ => by
      show dist (y v) (y v) = 0
      exact dist_self _
  exact dist_le_zero.mp (hd.trans h0.le)

theorem core_arithmetic_le_lem_1752 {L : Type*} [CoreArithmeticExtendNs4 L] (x y : FilteredRingGrading L) : (x ⊞₂ y).matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 ⊞₂ y.matrix_linear_eq_lem_3254 := by
  unfold FilteredRingGrading.matrix_linear_eq_lem_3254
  rw [FilteredRingGrading.convex_measure_eq_lem_6664, convex_measure_eq_lem_5090 x (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem)), FilteredRingGrading.convex_measure_eq_lem_6664, FilteredRingGrading.convex_measure_eq_lem_364,
    FilteredRingGrading.convex_measure_eq_lem_1062, convex_measure_eq_lem_5090 y x]
  congr 1
  ring

theorem convex_measure_eq_lem_5364 {ι : Type} (c : ℝ≥0) (f : ι → w.A.M.F) (l : List ι) :
    (l.map fun i => c • (f i).matrix_linear_eq_lem_3254).foldr (· ⊞₂ ·) 0 = c • ((l.map f).foldr (· ⊞₂ ·) 0).matrix_linear_eq_lem_3254 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_720, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih, core_arithmetic_le_lem_1752, CoreArithmeticNs3666.convex_measure_eq_lem_5054]

end ArtinDedekindLSeries.ConvexMeasureNs606
