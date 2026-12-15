module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {A : MatrixLinearNs110}

theorem convex_measure_ne_zero_lem_14 {K : Type} [Field K] {x y : K × K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.1 * y.2 = x.2 * y.1) : ∃ c : K, c ≠ 0 ∧ x = c • y := by
  by_cases h2 : y.2 = 0
  · have h1 : y.1 ≠ 0 := fun h1 => hy (Prod.ext h1 h2)
    have hx2 : x.2 = 0 := by
      have h' : x.2 * y.1 = 0 := by rw [← h, h2, mul_zero]
      exact (mul_eq_zero.1 h').resolve_right h1
    refine ⟨x.1 / y.1, fun hc => hx (Prod.ext ?_ hx2), Prod.ext ?_ ?_⟩
    · rcases div_eq_zero_iff.1 hc with h' | h'
      · exact h'
      · exact absurd h' h1
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [h2, mul_zero]
      exact hx2
  · refine ⟨x.2 / y.2, fun hc => hx ?_, Prod.ext ?_ ?_⟩
    · have hx2 : x.2 = 0 := by
        rcases div_eq_zero_iff.1 hc with h' | h'
        · exact h'
        · exact absurd h' h2
      have h' : x.1 * y.2 = 0 := by rw [h, hx2, zero_mul]
      exact Prod.ext ((mul_eq_zero.1 h').resolve_right h2) hx2
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h2]
      exact h
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_cancel₀ _ h2]

theorem coprime_abs_ne_zero_lem_2 {K : Type} [Field K] (s : OnePoint K) : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  | coe a => simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]

theorem convex_measure_ne_zero_of_coprime_lem {K : Type} [Field K] (P : ℕ) [CharP K P] (hP : P ≠ 1) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  have h1 : (p.1 : K) = 0 := congrArg Prod.fst h
  have h2 : (p.2 : K) = 0 := congrArg Prod.snd h
  rw [CharP.intCast_eq_zero_iff K P] at h1 h2
  obtain ⟨a, b, hab⟩ := hp
  have h3 : (P : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
  exact hP (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h3)

theorem convex_measure_eq_of_matrix_lem_14 {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] (t : Matrix m n ℤ) (i : m) (j : n) :
    matrixMatrixDef_262 K t i j = (t i j : K) := by
  simp [matrixMatrixDef_262]

theorem det_eq_of_matrix_lem_210 {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (h : t.det = 1) :
    (matrixMatrixDef_262 K t).det = 1 := by
  have e : matrixMatrixDef_262 K t = (Int.castRingHom K).mapMatrix t := by
    ext i j
    simp [convex_measure_eq_of_matrix_lem_14]
  rw [e, ← RingHom.map_det, h, map_one]

def matrixDetDef_40 {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) : ConvexMeasureNs2026.Data2 A.M k where
  g v := matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v)
  det v := by
    rw [det_eq_of_matrix_lem_210 _ (diff_det_eq_of_matrix_lem_6 v)]
    exact one_ne_zero
  IsMatrixLePred24 v w hvw := by
    simp only [convex_measure_eq_of_matrix_lem_14]
    exact_mod_cast sub_ne_zero.1 (hap hvw)
  z := y
  R _ := R
  int := hy

theorem convex_measure_eq_lem_786 {L : Type*} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) : x.convex_measure_eq_lem_126 0 = x :=
  FilteredRingGrading.ext (funext fun a => by simp)

theorem matrix_linear_le_lem_470 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {z : M.F} {R : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 z R) :
    ConvexMeasureExactNs z R := by
  refine ⟨h.2.1, fun a ha => ?_⟩
  rw [h.1 a]
  refine le_antisymm ?_ bot_le
  rw [← h.2.2]
  apply z.anti
  have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := h1
  exact_mod_cast h2

theorem convex_measure_eq_lem_3272 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) {x y : K × K}
    (hx : x ≠ 0) (hy : D.MatrixLinearNs2764 y) (h : x.1 * y.2 = x.2 * y.1) : D.matrixLinearDef_38.convex_measure_eq_lem_120 x = D.convex_measure_eq_lem_120 y := by
  obtain ⟨c, hc, rfl⟩ := convex_measure_ne_zero_lem_14 hx hy.1 h
  rw [ConvexMeasureNs2026.sum_eq_lem_1406 D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [convex_measure_eq_lem_786]) (fun w hw => absurd (Set.mem_range_self w) hw) y c hc]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, convex_measure_eq_lem_786]
  exact ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 D hy
theorem convex_measure_prop_of_matrix_det_lem_2 {k : ℕ} {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) (R : ℕ) (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) :
    (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy).MatrixLinearNs2764 (primeDef p) := by
  refine ⟨convex_measure_ne_zero_of_coprime_lem 0 zero_ne_one hp, fun v => ?_⟩
  show matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v) 0 0 * (p.1 : ℚ) + matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v) 0 1 * (p.2 : ℚ) ≠ 0
  rw [convex_measure_eq_of_matrix_lem_14, convex_measure_eq_of_matrix_lem_14]
  exact_mod_cast hoff v

theorem convex_measure_prop_of_matrix_det_lem {k : ℕ} {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, (submoduleZmodDef_2 v 0 0 : ℚ) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).1 + (submoduleZmodDef_2 v 0 1 : ℚ) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).2 = 0)
    {N : Finset (OnePoint ℚ)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z (nd v)) R) {s : OnePoint ℚ} (hs : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * p.2 = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * p.1) :
    cardDef_78 N z R s = (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz).convex_measure_eq_lem_120 (primeDef p) := by
  rw [convex_measure_eq_lem_220 (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v) 0 0 * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).1 + matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v) 0 1 * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).2 = 0
      rw [convex_measure_eq_of_matrix_lem_14, convex_measure_eq_of_matrix_lem_14]
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact convex_measure_eq_lem_3272 _ (coprime_abs_ne_zero_lem_2 s) (convex_measure_prop_of_matrix_det_lem_2 diff_det_eq_of_matrix_lem_6 hap hp hoff _ R hz) hs

end AnalyticZeroFree
