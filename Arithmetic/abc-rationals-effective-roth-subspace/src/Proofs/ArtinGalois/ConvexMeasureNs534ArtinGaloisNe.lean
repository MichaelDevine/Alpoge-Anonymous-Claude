module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart6

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k k' : ℕ}

theorem artin_galois_ne_lem_60 {v w : OnePoint K} (h : v ≠ w) :
    matrixDef_26 v 0 0 * matrixDef_26 w 0 1 ≠ matrixDef_26 v 0 1 * matrixDef_26 w 0 0 := by
  cases v <;> cases w <;> simp_all [matrixDef_26, eq_comm]

def matrix_linear_eq_lem_14106 (nd : Fin k ↪ OnePoint K) (y : Fin k → CoreArithmeticNs2402 M) (R : ℕ) : Data2 M k where
  g v := matrixDef_26 (nd v)
  det v := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  IsMatrixLePred24 _ _ h := artin_galois_ne_lem_60 (nd.injective.ne h)
  z v := convex_measure_eq_lem_3002 R (y v)
  R _ := R
  int _ := convex_measure_eq_lem_1544 R _

theorem artin_galois_eq_zero_lem_36 (nd : Fin k ↪ OnePoint K) (y : Fin k → CoreArithmeticNs2402 M) (R : ℕ) (v : Fin k) :
    (matrix_linear_eq_lem_14106 nd y R).matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0 := (matrix_linear_iff_lem_114 _ _).2 rfl

theorem artin_galois_eq_of_matrix_det_lem_4 {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  have cross : g 0 0 * g' 0 1 = g 0 1 * g' 0 0 := by
    rcases ne_or_eq p.1 0 with h₁ | h₁
    · exact mul_right_cancel₀ h₁ (by linear_combination g' 0 1 * h - g 0 1 * h')
    · have h₂ : p.2 ≠ 0 := fun h₂ => hp (Prod.ext h₁ h₂)
      exact mul_right_cancel₀ h₂ (by linear_combination g 0 0 * h' - g' 0 0 * h)
  rw [Matrix.det_fin_two] at hg
  rcases ne_or_eq (g 0 0) 0 with h₀ | h₀
  · refine ⟨g' 0 0 / g 0 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h₀]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination cross
  · have h₁ : g 0 1 ≠ 0 := fun h₁ => hg (by simp [h₀, h₁])
    refine ⟨g' 0 1 / g 0 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -cross
    · simp [h₁]

theorem inj_eq_lem_304 (D : Data2 M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0) :
    Function.Injective nd := fun v w e => by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨c, hc⟩ := artin_galois_eq_of_matrix_det_lem_4 (g' := D.g w) (D.det v) (convex_measure_ne_zero_lem_80 (nd v)) (hg v) (e ▸ hg w)
  refine D.IsMatrixLePred24 coeff_ne_zero_of_val_lem ?_
  simp only [hc, Pi.smul_apply, smul_eq_mul]
  ring

theorem artin_galois_eq_zero_lem_144 (R : ℕ) : convex_measure_eq_lem_3002 R (0 : M.F) = 0 := (ConvexMeasureNs836.mvpoly_poly_eq_lem_20.mono R.zero_le).convex_measure_eq_lem_3002

theorem artin_galois_le_lem_2826 (R : ℕ) {x y : M.F} (h : x ≤ y) : convex_measure_eq_lem_3002 R x ≤ convex_measure_eq_lem_3002 R y :=
  fun _ => FilteredRingGrading.convex_measure_ne_zero_lem_200 _ h _

theorem artin_galois_prop_lem_1504 {M' : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (R : ℕ) (x : M.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (convex_measure_eq_lem_3002 R x) = convex_measure_eq_lem_3002 R (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x) := by
  rw [convex_measure_eq_lem_3002, convex_measure_eq_lem_3002, ← ConvexMeasureNs826.convex_measure_eq_lem_4680]
  rfl

variable [Infinite K]

theorem artin_galois_eq_lem_6060 (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0) (hg' : ∀ v, D'.matrix_linear_prop_of_mvpoly_poly_lem_16 (e v) (IsConvexMeasureExistsPred2 (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.matrixLinearDef_38.convex_measure_eq_lem_120 (c • p) = D.matrixLinearDef_38.convex_measure_eq_lem_120 p := by
  simpa using sum_eq_lem_1406 D D' e 0 (fun v => artin_galois_eq_of_matrix_det_lem_4 (D.det v) (convex_measure_ne_zero_lem_80 _) (hg v) (hg' v))
    (fun v => by simp [hz]) h0 p c hc

def IsArtinGaloisEqZeroPred12 (nd : Fin k ↪ OnePoint K) (y : Fin k → CoreArithmeticNs2402 M) (R : ℕ) (s : OnePoint K) : CoreArithmeticNs2402 M := (matrix_linear_eq_lem_14106 nd y R).matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → CoreArithmeticNs2402 M) (R R' : ℕ) (s : OnePoint K)

theorem artin_galois_eq_lem_7720 (D : Data2 M k) (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0) (hz : ∀ v, D.z v = convex_measure_eq_lem_3002 R (y v)) :
    D.matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) = IsArtinGaloisEqZeroPred12 nd y R s := by
  simpa [IsArtinGaloisEqZeroPred12] using artin_galois_eq_lem_6060 (matrix_linear_eq_lem_14106 nd y R) D (.refl _) (artin_galois_eq_zero_lem_36 nd y R) hg hz (fun w hw => (hw ⟨w, rfl⟩).elim)
    (IsConvexMeasureExistsPred2 s) one_ne_zero

theorem artin_galois_eq_lem_9698 {matrix_linear_eq_zero_lem_434 : Fin k' ↪ OnePoint K} {y' : Fin k' → CoreArithmeticNs2402 M} (e : Fin k ↪ Fin k') (hn : ∀ v, matrix_linear_eq_zero_lem_434 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : IsArtinGaloisEqZeroPred12 matrix_linear_eq_zero_lem_434 y' R s = IsArtinGaloisEqZeroPred12 nd y R s := by
  simpa [IsArtinGaloisEqZeroPred12] using artin_galois_eq_lem_6060 (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y' R) e (artin_galois_eq_zero_lem_36 nd y R)
    (fun v => hn v ▸ artin_galois_eq_zero_lem_36 matrix_linear_eq_zero_lem_434 y' R (e v))
    (fun v => congrArg (convex_measure_eq_lem_3002 R) (hy v)) (fun w hw => (congrArg (convex_measure_eq_lem_3002 R) (h0 w hw)).trans (artin_galois_eq_zero_lem_144 R))
    (IsConvexMeasureExistsPred2 s) one_ne_zero

theorem sum_le_lem_440 : dist (IsArtinGaloisEqZeroPred12 nd y R s) (IsArtinGaloisEqZeroPred12 nd y' R' s) ≤ ∑ v, dist (convex_measure_eq_lem_3002 R (y v)) (convex_measure_eq_lem_3002 R' (y' v)) :=
  sum_le_lem_754 (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 nd y' R') rfl _ (convex_measure_ne_zero_lem_80 s)

theorem sum_le_lem_1270 (u : CoreArithmeticNs2402 M) : ∑ v, tensorLiouvilleDef_126 (convex_measure_eq_lem_3002 R (y v)) u ≤ tensorLiouvilleDef_126 (IsArtinGaloisEqZeroPred12 nd y R s) u :=
  nat_deg_exists_lem_2 (matrix_linear_eq_lem_14106 nd y R) _ (convex_measure_ne_zero_lem_80 s) u

theorem sum_eq_lem_378 : (IsArtinGaloisEqZeroPred12 nd y R s).integrable_integral_eq_of_tendsto_lem = ∑ v, (convex_measure_eq_lem_3002 R (y v)).integrable_integral_eq_of_tendsto_lem := (matrix_linear_eq_lem_14106 nd y R).sum_eq_lem_2154 (convex_measure_ne_zero_lem_80 s)

theorem artin_galois_le_lem_1108 (s' : OnePoint K) (a : ℝ) : val ((IsArtinGaloisEqZeroPred12 nd y R s).step a) = val ((IsArtinGaloisEqZeroPred12 nd y R s').step a) :=
  (MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ (convex_measure_ne_zero_lem_80 s)).trans (MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ (convex_measure_ne_zero_lem_80 s')).symm

theorem sum_le_lem_642 (h : ∀ v, y v ≤ y' v) : IsArtinGaloisEqZeroPred12 nd y R s ≤ IsArtinGaloisEqZeroPred12 nd y' R s := fun a =>
  MatrixLinearNs1896.mono_le_lem_2 (convex_measure_le_lem_2064 (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 nd y' R) rfl (fun v => artin_galois_le_lem_2826 R (h v)) a) _

theorem sum_eq_lem_188 (q : Fin k → ℤ) (h : ∀ v, convex_measure_eq_lem_3002 R' (y' v) = (convex_measure_eq_lem_3002 R (y v)).convex_measure_eq_lem_126 (q v)) :
    IsArtinGaloisEqZeroPred12 nd y' R' s = (IsArtinGaloisEqZeroPred12 nd y R s).convex_measure_eq_lem_126 (∑ v, q v : ℤ) := by
  simpa [IsArtinGaloisEqZeroPred12] using sum_eq_lem_1406 (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 nd y' R') (.refl _) q (fun v => ⟨1, (one_smul _ _).symm⟩) h
    (fun w hw => (hw ⟨w, rfl⟩).elim) (IsConvexMeasureExistsPred2 s) 1 one_ne_zero

theorem artin_galois_prop_lem_2286 {M' : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    IsArtinGaloisEqZeroPred12 nd (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y v)) R s = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (IsArtinGaloisEqZeroPred12 nd y R s) :=
  convex_measure_prop_lem_110 φ hφ (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 nd _ R) rfl (fun v => (artin_galois_prop_lem_1504 φ hφ R (y v)).symm) _

theorem artin_galois_eq_lem_4466 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → CoreArithmeticNs2402 M) :
    IsArtinGaloisEqZeroPred12 nd y R s = convex_measure_eq_lem_3002 R (y 0) ⊞₂ convex_measure_eq_lem_3002 R (y 1) := convex_measure_eq_lem_2422 (matrix_linear_eq_lem_14106 nd y R) _ (convex_measure_ne_zero_lem_80 s)

theorem artin_galois_eq_zero_lem_872 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → CoreArithmeticNs2402 M) : IsArtinGaloisEqZeroPred12 nd y R s = convex_measure_eq_lem_3002 R (y 0) :=
  convex_measure_eq_lem_6014 (matrix_linear_eq_lem_14106 nd y R) _ (convex_measure_ne_zero_lem_80 s)

theorem artin_galois_eq_zero_lem_188 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → CoreArithmeticNs2402 M) : IsArtinGaloisEqZeroPred12 nd y R s = 0 :=
  convex_measure_eq_zero_lem_1014 (matrix_linear_eq_lem_14106 nd y R) _ (convex_measure_ne_zero_lem_80 s)

omit [Infinite K] in
def move (D : Data2 M k) (γ : GL (Fin 2) K) : Data2 M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  IsMatrixLePred24 v w h e := by
    have hγ := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hγ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    exact D.IsMatrixLePred24 h (mul_right_cancel₀ hγ (by linear_combination e))
  z := D.z
  R := D.R
  int := D.int

theorem artin_galois_eq_lem_2592 [DecidableEq K] (γ : GL (Fin 2) K) {matrix_linear_eq_zero_lem_434 : Fin k ↪ OnePoint K} (h : ∀ v, matrix_linear_eq_zero_lem_434 v = γ • nd v) :
    IsArtinGaloisEqZeroPred12 matrix_linear_eq_zero_lem_434 y R (γ • s) = IsArtinGaloisEqZeroPred12 nd y R s := by
  rw [← artin_galois_eq_lem_7720 nd y R s (move (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y R) γ) (fun v => ?_) fun _ => rfl,
    convex_measure_eq_of_matrix_det_lem_16 (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y R) (move (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y R) γ) γ γ.det_ne_zero (fun _ => rfl) rfl]
  · obtain ⟨c, hc, e⟩ := convex_measure_eq_lem_1706 γ s
    rw [e]
    exact (artin_galois_eq_lem_6060 _ _ (.refl _) (artin_galois_eq_zero_lem_36 matrix_linear_eq_zero_lem_434 y R) (artin_galois_eq_zero_lem_36 matrix_linear_eq_zero_lem_434 y R) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) _ hc).symm
  · obtain ⟨c, -, e⟩ := convex_measure_eq_lem_1706 γ (nd v)
    have h₀ := artin_galois_eq_zero_lem_36 matrix_linear_eq_zero_lem_434 y R v
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    rw [← h] at h₁ h₂
    simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, move, Matrix.mul_apply, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h₀ h₁ h₂ ⊢
    linear_combination (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y R).g v 0 0 * h₁ + (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y R).g v 0 1 * h₂ + c * h₀

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem artin_galois_eq_lem_1696 (e : ℕ) (a : K) : (ConvexMeasureNs412.convexMeasureDef_12 K p).up e (a : OnePoint K) = (a ^ p ^ e : K) :=
  congrArg _ (iterate_frobenius p e a)

theorem artin_galois_eq_lem_3466 (e : ℕ) {matrix_linear_eq_zero_lem_434 : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (ConvexMeasureNs412.convexMeasureDef_12 K p).up e (matrix_linear_eq_zero_lem_434 v))
    (hz : ∀ v, convex_measure_eq_lem_3002 R' (y' v) = (p : ℝ≥0) ^ e • convex_measure_eq_lem_3002 R (y v)) :
    IsArtinGaloisEqZeroPred12 matrix_linear_eq_zero_lem_434 y' R' s = (p : ℝ≥0) ^ e • IsArtinGaloisEqZeroPred12 nd y R ((ConvexMeasureNs412.convexMeasureDef_12 K p).up e s) := by
  have ne : (0 : K) ^ p ^ e = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have matrix_linear_exists_lem_288 : IsConvexMeasureExistsPred2 ((ConvexMeasureNs412.convexMeasureDef_12 K p).up e s) = ((IsConvexMeasureExistsPred2 s).1 ^ p ^ e, (IsConvexMeasureExistsPred2 s).2 ^ p ^ e) := by
    cases s with
    | infty => simp [IsConvexMeasureExistsPred2, ConvexMeasureNs412.up, ne]
    | coe a => simp [artin_galois_eq_lem_1696, IsConvexMeasureExistsPred2]
  rw [IsArtinGaloisEqZeroPred12, IsArtinGaloisEqZeroPred12, matrix_linear_exists_lem_288]
  refine convexMeasureDef_12 p e (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y' R') _ (convex_measure_ne_zero_lem_80 s) (fun v a => ?_) hz
  simp only [matrix_linear_eq_lem_14106, h]
  cases matrix_linear_eq_zero_lem_434 v with
  | infty => fin_cases a <;> simp [matrixDef_26, ConvexMeasureNs412.up, ne]
  | coe b => fin_cases a <;> simp [artin_galois_eq_lem_1696, matrixDef_26, ← iterateFrobenius_def]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
