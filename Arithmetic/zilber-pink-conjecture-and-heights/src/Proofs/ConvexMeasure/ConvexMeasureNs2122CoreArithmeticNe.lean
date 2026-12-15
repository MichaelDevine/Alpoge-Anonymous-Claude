module

public import Proofs.ConvexMeasure.HeightsPrimeExistsPred2Part2
import Proofs.ConvexMeasure.HeightsSumMemDisjointPart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs2122PolynomialRingsLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqZeroPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights.ConvexMeasureNs2122
export _root_.PlacedTensorLiouville.Heights.ConvexMeasureNs2122 (witt_subspace_le_lem_1156)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights.ConvexMeasureNs2122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
export _root_.PlacedTensorLiouville.Heights (convex_measure_le_lem_2538)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (log_le_lem_1278 convex_measure_le_lem_2762 convex_measure_eq_lem_6696 convex_measure_le_lem_3820 convex_measure_eq_lem_470 convex_measure_eq_lem_3984)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_5534)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (hM : M.mass_2 = 1)

private theorem core_arithmetic_ne_lem_110 {a b : OnePoint K} (h : a ≠ b) :
    ConvexMeasureNs2026.matrixDef_26 a 0 0 * ConvexMeasureNs2026.matrixDef_26 b 0 1 ≠ ConvexMeasureNs2026.matrixDef_26 a 0 1 * ConvexMeasureNs2026.matrixDef_26 b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  all_goals first
    | exact absurd rfl h
    | (simp [ConvexMeasureNs2026.matrixDef_26]; done)
    | (intro e; apply h; simp_all [ConvexMeasureNs2026.matrixDef_26])

private def injDef_72 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) (ρ v)) : ConvexMeasureNs2026.Data2 M k where
  g v := ConvexMeasureNs2026.matrixDef_26 (N v)
  det v := by rw [ConvexMeasureNs2026.det_ne_zero_lem_108]; exact one_ne_zero
  IsMatrixLePred24 _ _ h := core_arithmetic_ne_lem_110 (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem inj_eq_lem_276 (D : ConvexMeasureNs2026.Data2 M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • ConvexMeasureNs2026.matrixDef_26 (N v) 0) : Function.Injective N := by
  intro v w hvw
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨d, hd⟩ := hg w
  have ev : ∀ j, D.g v 0 j = c * ConvexMeasureNs2026.matrixDef_26 (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hc j
  have primeSpectrumIdealPrimeSpectrumDef_10 : ∀ j, D.g w 0 j = d * ConvexMeasureNs2026.matrixDef_26 (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul, hvw] using congrFun hd j
  apply D.IsMatrixLePred24 coeff_ne_zero_of_val_lem
  rw [ev, ev, primeSpectrumIdealPrimeSpectrumDef_10, primeSpectrumIdealPrimeSpectrumDef_10]
  ring

theorem convex_measure_eq_lem_2928 (D : ConvexMeasureNs2026.Data2 M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • ConvexMeasureNs2026.matrixDef_26 (N v) 0)
    {s : K × K} (hs : s ≠ 0) : IsPrimeExistsPred2 hM N D.z s = (D.h hM).convex_measure_eq_lem_120 s := by
  have ex : ∃ E : ConvexMeasureNs2026.Data2 M k, (∀ v, E.g v = ConvexMeasureNs2026.matrixDef_26 (N v)) ∧ E.z = D.z :=
    ⟨injDef_72 (inj_eq_lem_276 D hg) D.int, fun _ => rfl, rfl⟩
  unfold IsPrimeExistsPred2
  rw [dite_cond_eq_true (eq_true ex)]
  obtain ⟨h_le_hyp_1368, h_abs_hyp_52⟩ := ex.choose_spec
  have key := ConvexMeasureNs2026.sum_eq_lem_1406 ex.choose D (Function.Embedding.refl _) 0
    (fun v => by obtain ⟨c, hc⟩ := hg v; exact ⟨c, by rw [h_le_hyp_1368 v]; exact hc⟩)
    (fun v => by rw [h_abs_hyp_52]; simp [FilteredRingGrading.convex_measure_eq_lem_2798])
    (fun w hw => (hw ⟨w, rfl⟩).elim) s 1 one_ne_zero
  simpa [FilteredRingGrading.convex_measure_eq_lem_2798] using key.symm

theorem card_eq_of_inj_zmod_lem {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) (ρ v)) : ∃ D : ConvexMeasureNs2026.Data2 M k, (∀ v, D.g v = ConvexMeasureNs2026.matrixDef_26 (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨injDef_72 hN hz, fun _ => rfl, rfl, rfl⟩
private theorem convex_measure_eq_of_inj_lem_44 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : IsPrimeExistsPred2 hM N z s = (injDef_72 hN hz).matrixLinearDef_38.convex_measure_eq_lem_120 s := by
  exact convex_measure_eq_lem_2928 hM (injDef_72 hN hz) N (fun _ => ⟨1, (one_smul K _).symm⟩) hs

private theorem convex_measure_eq_zero_lem_810 (D : ConvexMeasureNs2026.Data2 M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.matrixLinearDef_38.convex_measure_eq_lem_120 s = 0 := by
  let D₀ : ConvexMeasureNs2026.Data2 M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := ConvexMeasureNs2026.sum_eq_lem_1406 D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [ConvexMeasureNs2026.convex_measure_eq_zero_lem_1014 D₀ s hs, FilteredRingGrading.convex_measure_eq_lem_2798] using drop
theorem sum_le_of_inj_lem_18 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) (hz' : ∀ v, ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (IsPrimeExistsPred2 hM N z s) (IsPrimeExistsPred2 hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 hM N z s) ≤ ∑ v, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [convex_measure_eq_of_inj_lem_44 hM hN hz hs, convex_measure_eq_of_inj_lem_44 hM hN hz' hs]
  constructor
  · exact ConvexMeasureNs2026.sum_le_lem_754 (injDef_72 hN hz) (injDef_72 hN hz') rfl s hs
  · have key := ConvexMeasureNs2026.sum_le_lem_754 (injDef_72 hN hz) (injDef_72 (M := M) hN fun _ => ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20) rfl s hs
    rwa [convex_measure_eq_zero_lem_810 (M := M) (injDef_72 hN fun _ => ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20) (fun _ => rfl) hs] at key
theorem convex_measure_eq_of_inj_lem_20 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 hM N z s) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 hM N z s') := by
  choose ρ hz using hz
  rw [convex_measure_eq_of_inj_lem_44 hM hN hz hs, convex_measure_eq_of_inj_lem_44 hM hN hz hs', ← sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _),
    FilteredRingGrading.integral_eq_lem_364, FilteredRingGrading.integral_eq_lem_364, ConvexMeasureNs2026.CoreArithmeticNs2430.matrix_linear_le_lem_572 _ hs hs']
theorem inj_lt_lem_28 : Function.Injective (MatrixLinearNs1366 K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [MatrixLinearNs1366]
theorem convex_measure_iff_lem_66 (ρ : ℕ) (x : M.F) : ConvexMeasureNs2026.ConvexMeasureNs836 (matrixMatrixDef_14 ρ x) ρ := by
  refine .convex_measure_le_lem_4340 (fun a => ?_) (FilteredRingGrading.convex_measure_prop_lem_1338 _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [matrixMatrixDef_14, FilteredRingGrading.convex_measure_le_lem_2954, NNReal.coe_natCast, low, high, FilteredRingGrading.convex_measure_eq_lem_5548, sub_zero, div_one, Int.ceil_intCast]

open Classical in
private theorem inj_sum_mem_lem (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
open Classical in
private theorem sum_mem_lem_1212 {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := by
  exact Finset.sum_image fun _ _ _ _ h => hN h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem convex_measure_eq_of_inj_lem_26 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) (s : OnePoint K) : primeDef_4 p N z s = IsPrimeExistsPred2 hM N z (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) := by
  classical
  choose ρ hz using hz
  have polynomial_rings_eq_lem_3212 : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s ≠ 0 := by induction s using OnePoint.rec <;> simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have mvpoly_poly_abs_eq_lem_20 : ∀ v, (injDef_72 hN hz).matrix_linear_prop_of_mvpoly_poly_lem_16 v (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (N v)) = 0 := fun v => by
    show ConvexMeasureNs2026.matrixDef_26 (N v) 0 0 * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (N v)).1 + ConvexMeasureNs2026.matrixDef_26 (N v) 0 1 * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (N v)).2 = 0
    generalize N v = t
    induction t using OnePoint.rec <;> simp [ConvexMeasureNs2026.matrixDef_26, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have H := ConvexMeasureNs2026.Data2.convex_measure_lt_lem_356 (injDef_72 hN hz) (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 K p) (Finset.univ.image N)
    (Function.extend N z 0) N (fun v => by simp) mvpoly_poly_abs_eq_lem_20 fun v => (hN.extend_apply z 0 v).symm
  have e := (MatrixLinearNs370.convex_measure_eq_lem_3984 p (Finset.univ.image N) (Function.extend N z 0)).integral_le_lem H
  simp only [dist_self, Finset.sum_const_zero] at e
  rw [convex_measure_eq_of_inj_lem_44 hM hN hz polynomial_rings_eq_lem_3212, primeDef_4, ← MatrixLinearNs370.convex_measure_eq_lem_6696, dist_le_zero.1 e]
  simp only [ConvexMeasureNs2026.CoreArithmeticNs2430.convex_measure_eq_lem_1782, ConvexMeasureNs2026.ConvexMeasureNs412.matrix_linear_lt_lem_8]

theorem sum_le_of_inj_lem_14 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (primeDef_4 p N z s) (primeDef_4 p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 p N z s) ≤ ∑ v, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z v) := by
  have dist_le : ∀ z z' : Fin k → M.F,
      dist (primeDef_4 p N z s) (primeDef_4 p N z' s) ≤ ∑ v, dist (z v) (z' v) := fun z z' => by
    classical
    have IsSumZmodLePred8 := FilteredRingGrading.convex_measure_eq_lem_5148 (ConvexMeasureNs2026.ConvexMeasureNs1758.ev (Λ := ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M) s) (ConvexMeasureNs2026.ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 s)
      (ConvexMeasureNs2026.ConvexMeasureNs1758.convex_measure_eq_lem_468 s)
    have d := IsSumZmodLePred8.dist_le_mul (MatrixLinearNs370.submoduleDef p (Finset.univ.image N) (Function.extend N z 0))
      (MatrixLinearNs370.submoduleDef p (Finset.univ.image N) (Function.extend N z' 0))
    have H := (MatrixLinearNs370.convex_measure_eq_lem_3984 p (Finset.univ.image N) (Function.extend N z 0)).integral_le_lem
      (MatrixLinearNs370.convex_measure_eq_lem_3984 p (Finset.univ.image N) (Function.extend N z' 0))
    rw [sum_mem_lem_1212 hN] at H
    simp only [hN.extend_apply] at H
    rw [NNReal.coe_one, one_mul] at d
    rw [primeDef_4, primeDef_4, ← MatrixLinearNs370.convex_measure_eq_lem_6696, ← MatrixLinearNs370.convex_measure_eq_lem_6696]
    exact d.trans H
  refine ⟨dist_le z z', ?_⟩
  have zero : primeDef_4 p N (fun _ => (0 : M.F)) s = 0 := by
    have polynomial_rings_eq_lem_3212 : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s ≠ 0 := by induction s using OnePoint.rec <;> simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
    rw [convex_measure_eq_of_inj_lem_26 hM p hN (fun _ => ⟨0, ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20⟩) s,
      convex_measure_eq_of_inj_lem_44 hM hN (ρ := fun _ => 0) (fun _ => ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20) polynomial_rings_eq_lem_3212]
    exact convex_measure_eq_zero_lem_810 _ (fun _ => rfl) polynomial_rings_eq_lem_3212
  have := dist_le z fun _ => 0
  rwa [zero] at this

theorem convex_measure_eq_of_inj_lem_16 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 p N z s) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 p N z s') := MatrixLinearNs370.convex_measure_le_lem_3820 p _ _ s s'
theorem convex_measure_le_lem_2454 (x y z : M.F) : let h := primeDef_4 p (MatrixLinearNs1366 K) ![x, y, z] (0 : K)
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h ^ 2 ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 x h + CoreArithmeticNs3666.tensorLiouvilleDef_126 (y ⊞₂ z) h := by
  rw [primeDef_4, inj_sum_mem_lem]
  have inj := inj_lt_lem_28 (K := K)
  have main := convex_measure_le_lem_2538 p hM (MatrixLinearNs1366 K 0) (MatrixLinearNs1366 K 1) (MatrixLinearNs1366 K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (MatrixLinearNs1366 K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  exact main
omit hM in
theorem convex_measure_eq_of_inj_lem_32 (W : ConvexMeasureNs210 K) (g : SchemesCurvesNs400) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • primeDef_4 p N z s = primeDef_4 p N (fun v => g • z v) s := by
  classical
  refine (MatrixLinearNs370.convex_measure_prop_lem_1358 p _ _ s (W.act.hom g) (W.prop_fld_1460 g Unit)).symm.trans (MatrixLinearNs370.convex_measure_eq_zero_lem_892 p _ _ _ s fun v core_arithmetic_eq_lem_15176 => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
  simp only [hN.extend_apply]; rfl

omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : ConvexMeasureNs210 K) {Γ Δ : Type}
theorem convex_measure_eq_lem_7586 (l : ℝ≥0) {Z : towerBound → Γ} (h : Loc Z) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_462 W l Z) ^ 2 = l ^ 2 * MatrixLinearNs370.H Z := by
  rw [← MatrixLinearNs370.convex_measure_eq_lem_5852 (W := W) h, ← mul_pow, ← convex_measure_eq_lem_6884]
  rfl
theorem convex_measure_eq_lem_7326 (l l' : ℝ≥0) {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : MatrixLinearNs370.IsConvexMeasureEqPred184 Z' Z) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (convexMeasureDef_462 W l Z) (convexMeasureDef_462 W l' Z') = l * l' * MatrixLinearNs370.H Z' := by
  rw [← MatrixLinearNs370.convex_measure_eq_lem_470 (W := W) h h', ← convex_measure_le_lem_1476]
  rfl
theorem convex_measure_le_lem_496 (l : ℝ≥0) {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') : dist (convexMeasureDef_462 W l Z) (convexMeasureDef_462 W l Z') ≤
    l * (√(MatrixLinearNs370.H (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Z Z') - MatrixLinearNs370.H Z') + √(MatrixLinearNs370.H (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Z Z') - MatrixLinearNs370.H Z)) :=
  (CoreArithmeticNs3666.convex_measure_eq_zero_lem l _ _).trans_le (mul_le_mul_of_nonneg_left (MatrixLinearNs370.convex_measure_le_lem_2762 h h') l.coe_nonneg)
theorem convex_measure_le_lem_3772 (g : SchemesCurvesNs400) (l : ℝ≥0) {Z : towerBound → Γ} (h : Loc Z) : g • convexMeasureDef_462 W l Z = convexMeasureDef_462 W l (convex_measure_eq_lem_1760 g Z) :=
  (W.convex_measure_eq_lem_4068 g l _).trans (congrArg (l • ·) (MatrixLinearNs370.convex_measure_eq_lem_5350 g h))
private theorem convex_measure_eq_lem_5128 (l : ℝ≥0) {Z : towerBound → Γ} (h : Loc Z) :
    (convexMeasureDef_462 W l Z).schemes_curves_eq_lem_2 = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(MatrixLinearNs370.H Z) * z := by
  have law : (W.F (ConvexMeasureNs406.F (Setoid.ker Z))).schemes_curves_eq_lem_2 = _ := MatrixLinearNs370.convex_measure_eq_lem_5534 h
  rw [convexMeasureDef_462, FilteredRingGrading.abs_eq_lem_1474, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (MatrixLinearNs370.log_le_lem_1278 Z), MatrixLinearNs370.log_le_lem_1278 Z]
theorem convex_measure_le_lem_2548 (l : ℝ≥0) {Z : towerBound → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (convexMeasureDef_462 W l Z) (matrixMatrixDef_14 ρ (convexMeasureDef_462 W l Z)) ≤ 2 + 2 * (l ^ 2 * MatrixLinearNs370.H Z) / ρ := by
  have tail := ConvexMeasureNs2122.witt_subspace_le_lem_1156 (convex_measure_eq_lem_5128 W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos (convexMeasureDef_462 W l Z)
  have clip := (FilteredRingGrading.abs_integral_eq_lem_10 (ρ : ℝ≥0)).dist_le_mul (convexMeasureDef_462 W l Z) ((convexMeasureDef_462 W l Z).convex_measure_prop_lem 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (MatrixLinearNs370.log_le_lem_1278 Z), NNReal.coe_natCast] at tail
  rw [show PlacedTensorLiouville.mass_2 (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  refine (dist_triangle _ ((convexMeasureDef_462 W l Z).convex_measure_le_lem_8 ρ) _).trans ?_
  unfold matrixMatrixDef_14; linarith [clip.trans round]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
