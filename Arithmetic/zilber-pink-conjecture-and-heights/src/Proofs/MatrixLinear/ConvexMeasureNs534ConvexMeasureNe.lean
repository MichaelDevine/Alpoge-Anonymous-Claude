module
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart40

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k k' : ℕ}

private theorem convex_measure_ne_zero_lem_80 (s : OnePoint K) : IsConvexMeasureExistsPred2 s ≠ 0 := by
  cases s <;> simp [IsConvexMeasureExistsPred2, Prod.ext_iff]

private theorem matrix_linear_eq_zero_lem_914 (s : OnePoint K) : matrixDef_26 s 0 0 * (IsConvexMeasureExistsPred2 s).1 + matrixDef_26 s 0 1 * (IsConvexMeasureExistsPred2 s).2 = 0 := by
  cases s <;> simp [matrixDef_26, IsConvexMeasureExistsPred2]

theorem artin_galois_ne_lem_60 {v w : OnePoint K} (h : v ≠ w) :
    matrixDef_26 v 0 0 * matrixDef_26 w 0 1 ≠ matrixDef_26 v 0 1 * matrixDef_26 w 0 0 := by
  cases v <;> cases w <;> simp_all [matrixDef_26, eq_comm]

def matrix_linear_eq_lem_14106 (nd : Fin k ↪ OnePoint K) (y : Fin k → CoreArithmeticNs2402 M) (R : ℕ) : Data2 M k where
  g v := matrixDef_26 (nd v)
  det v := by cases nd v <;> simp [matrixDef_26, Matrix.det_fin_two]
  IsMatrixLePred24 _ _ h := artin_galois_ne_lem_60 (nd.injective.ne h)
  z v := convex_measure_eq_lem_3002 R (y v)
  R _ := R
  int _ := convex_measure_eq_lem_1544 _ _

theorem artin_galois_eq_zero_lem_36 (nd : Fin k ↪ OnePoint K) (y : Fin k → CoreArithmeticNs2402 M) (R : ℕ) (v : Fin k) :
    (matrix_linear_eq_lem_14106 nd y R).matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0 := matrix_linear_eq_zero_lem_914 (nd v)

theorem artin_galois_eq_of_matrix_det_lem_4 {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  obtain ⟨p₁, p₂⟩ := p
  simp only at h h'
  rw [Matrix.det_fin_two] at hg
  have hx : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 = 0 := by
    by_contra hx
    refine hp (Prod.mk_eq_zero.2 ⟨mul_left_cancel₀ hx ?_, mul_left_cancel₀ hx ?_⟩)
    · linear_combination g' 0 1 * h - g 0 1 * h'
    · linear_combination g 0 0 * h' - g' 0 0 * h
  refine ⟨(g' 0 0 * g 1 1 - g' 0 1 * g 1 0) / (g 0 0 * g 1 1 - g 0 1 * g 1 0), funext fun j => ?_⟩
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hg]
  · linear_combination g 1 0 * hx
  · linear_combination g 1 1 * hx

theorem inj_eq_lem_304 (D : Data2 M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0) :
    Function.Injective nd := by
  refine fun v w hvw => by_contra fun coeff_ne_zero_of_val_lem => ?_
  obtain ⟨c, hc⟩ := artin_galois_eq_of_matrix_det_lem_4 (D.det v) (convex_measure_ne_zero_lem_80 (nd w)) (hvw ▸ hg v) (hg w)
  apply D.IsMatrixLePred24 coeff_ne_zero_of_val_lem
  simp [congrFun hc 0, congrFun hc 1]
  ring

theorem artin_galois_eq_zero_lem_144 (R : ℕ) : convex_measure_eq_lem_3002 R (0 : M.F) = 0 := (ConvexMeasureNs836.mvpoly_poly_eq_lem_20.mono (Nat.zero_le R)).convex_measure_eq_lem_3002

theorem artin_galois_le_lem_2826 (R : ℕ) {x y : M.F} (h : x ≤ y) : convex_measure_eq_lem_3002 R x ≤ convex_measure_eq_lem_3002 R y := fun a => by
  simp only [convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548]
  exact FilteredRingGrading.convex_measure_ne_zero_lem_200 _ h _

theorem artin_galois_prop_lem_1504 {M' : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (R : ℕ) (x : M.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (convex_measure_eq_lem_3002 R x) = convex_measure_eq_lem_3002 R (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x) := by
  rw [convex_measure_eq_lem_3002, convex_measure_eq_lem_3002, ← ConvexMeasureNs826.convex_measure_eq_lem_4680]
  exact FilteredRingGrading.ext (funext fun a => rfl)

variable [Infinite K]

theorem artin_galois_eq_lem_6060 (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0) (hg' : ∀ v, D'.matrix_linear_prop_of_mvpoly_poly_lem_16 (e v) (IsConvexMeasureExistsPred2 (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.matrixLinearDef_38.convex_measure_eq_lem_120 (c • p) = D.matrixLinearDef_38.convex_measure_eq_lem_120 p := by
  simpa using sum_eq_lem_1406 D D' e (fun _ => 0)
    (fun v => artin_galois_eq_of_matrix_det_lem_4 (D.det v) (convex_measure_ne_zero_lem_80 (nd v)) (hg v) (hg' v)) (fun v => by simp [hz v]) h0 p c hc

def IsArtinGaloisEqZeroPred12 (nd : Fin k ↪ OnePoint K) (y : Fin k → CoreArithmeticNs2402 M) (R : ℕ) (s : OnePoint K) : CoreArithmeticNs2402 M := (matrix_linear_eq_lem_14106 nd y R).matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → CoreArithmeticNs2402 M) (R R' : ℕ) (s : OnePoint K)

theorem artin_galois_eq_lem_7720 (D : Data2 M k) (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0) (hz : ∀ v, D.z v = convex_measure_eq_lem_3002 R (y v)) :
    D.matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) = IsArtinGaloisEqZeroPred12 nd y R s := by
  simpa [IsArtinGaloisEqZeroPred12] using artin_galois_eq_lem_6060 (matrix_linear_eq_lem_14106 nd y R) D (.refl _) (artin_galois_eq_zero_lem_36 nd y R) hg hz
    (fun w hw => absurd ⟨w, rfl⟩ hw) (IsConvexMeasureExistsPred2 s) one_ne_zero

theorem artin_galois_eq_lem_9698 {matrix_linear_eq_zero_lem_434 : Fin k' ↪ OnePoint K} {y' : Fin k' → CoreArithmeticNs2402 M} (e : Fin k ↪ Fin k') (hn : ∀ v, matrix_linear_eq_zero_lem_434 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : IsArtinGaloisEqZeroPred12 matrix_linear_eq_zero_lem_434 y' R s = IsArtinGaloisEqZeroPred12 nd y R s := by
  simpa [IsArtinGaloisEqZeroPred12] using artin_galois_eq_lem_6060 (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y' R) e (artin_galois_eq_zero_lem_36 nd y R)
    (fun v => hn v ▸ artin_galois_eq_zero_lem_36 matrix_linear_eq_zero_lem_434 y' R (e v)) (fun v => congrArg (convex_measure_eq_lem_3002 R) (hy v))
    (fun w hw => (congrArg (convex_measure_eq_lem_3002 R) (h0 w hw)).trans (artin_galois_eq_zero_lem_144 R)) (IsConvexMeasureExistsPred2 s) one_ne_zero

theorem sum_le_lem_440 : dist (IsArtinGaloisEqZeroPred12 nd y R s) (IsArtinGaloisEqZeroPred12 nd y' R' s) ≤ ∑ v, dist (convex_measure_eq_lem_3002 R (y v)) (convex_measure_eq_lem_3002 R' (y' v)) :=
  sum_le_lem_754 (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 nd y' R') rfl (IsConvexMeasureExistsPred2 s) (convex_measure_ne_zero_lem_80 s)

theorem sum_le_lem_1270 (u : CoreArithmeticNs2402 M) : ∑ v, tensorLiouvilleDef_126 (convex_measure_eq_lem_3002 R (y v)) u ≤ tensorLiouvilleDef_126 (IsArtinGaloisEqZeroPred12 nd y R s) u := ConvexMeasureNs2026.nat_deg_exists_lem_2 (matrix_linear_eq_lem_14106 nd y R) (IsConvexMeasureExistsPred2 s) (convex_measure_ne_zero_lem_80 s) u

theorem sum_eq_lem_378 : (IsArtinGaloisEqZeroPred12 nd y R s).integrable_integral_eq_of_tendsto_lem = ∑ v, (convex_measure_eq_lem_3002 R (y v)).integrable_integral_eq_of_tendsto_lem := (matrix_linear_eq_lem_14106 nd y R).sum_eq_lem_2154 (convex_measure_ne_zero_lem_80 s)

theorem artin_galois_le_lem_1108 (s' : OnePoint K) (a : ℝ) : val ((IsArtinGaloisEqZeroPred12 nd y R s).step a) = val ((IsArtinGaloisEqZeroPred12 nd y R s').step a) := by
  simp only [IsArtinGaloisEqZeroPred12, Data2.convex_measure_eq_lem_4358]
  exact (MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ (convex_measure_ne_zero_lem_80 s)).trans (MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ (convex_measure_ne_zero_lem_80 s')).symm

theorem sum_le_lem_642 (h : ∀ v, y v ≤ y' v) : IsArtinGaloisEqZeroPred12 nd y R s ≤ IsArtinGaloisEqZeroPred12 nd y' R s := fun a => by
  simp only [IsArtinGaloisEqZeroPred12, CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106]
  exact MatrixLinearNs1896.mono_le_lem_2 (convex_measure_le_lem_2064 (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 nd y' R) rfl (fun v => artin_galois_le_lem_2826 R (h v)) a) _

theorem sum_eq_lem_188 (q : Fin k → ℤ) (h : ∀ v, convex_measure_eq_lem_3002 R' (y' v) = (convex_measure_eq_lem_3002 R (y v)).convex_measure_eq_lem_126 (q v)) :
    IsArtinGaloisEqZeroPred12 nd y' R' s = (IsArtinGaloisEqZeroPred12 nd y R s).convex_measure_eq_lem_126 (∑ v, q v : ℤ) := by
  simpa [IsArtinGaloisEqZeroPred12] using sum_eq_lem_1406 (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 nd y' R') (.refl _) q (fun v => ⟨1, (one_smul K _).symm⟩) h
    (fun w hw => absurd ⟨w, rfl⟩ hw) (IsConvexMeasureExistsPred2 s) 1 one_ne_zero

theorem artin_galois_prop_lem_2286 {M' : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    IsArtinGaloisEqZeroPred12 nd (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y v)) R s = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (IsArtinGaloisEqZeroPred12 nd y R s) :=
  convex_measure_prop_lem_110 φ hφ (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 nd (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y v)) R) rfl
    (fun v => (artin_galois_prop_lem_1504 φ hφ R (y v)).symm) (IsConvexMeasureExistsPred2 s)

theorem artin_galois_eq_lem_4466 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → CoreArithmeticNs2402 M) :
    IsArtinGaloisEqZeroPred12 nd y R s = convex_measure_eq_lem_3002 R (y 0) ⊞₂ convex_measure_eq_lem_3002 R (y 1) :=
  convex_measure_eq_lem_2422 (matrix_linear_eq_lem_14106 nd y R) (IsConvexMeasureExistsPred2 s) (convex_measure_ne_zero_lem_80 s)

theorem artin_galois_eq_zero_lem_872 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → CoreArithmeticNs2402 M) : IsArtinGaloisEqZeroPred12 nd y R s = convex_measure_eq_lem_3002 R (y 0) := convex_measure_eq_lem_6014 (matrix_linear_eq_lem_14106 nd y R) (IsConvexMeasureExistsPred2 s) (convex_measure_ne_zero_lem_80 s)

theorem artin_galois_eq_zero_lem_188 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → CoreArithmeticNs2402 M) : IsArtinGaloisEqZeroPred12 nd y R s = 0 := convex_measure_eq_zero_lem_1014 (matrix_linear_eq_lem_14106 nd y R) (IsConvexMeasureExistsPred2 s) (convex_measure_ne_zero_lem_80 s)

omit [Infinite K] in
def move (D : Data2 M k) (γ : GL (Fin 2) K) : Data2 M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  IsMatrixLePred24 v w h e := D.IsMatrixLePred24 h <| by
    have hd := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hd
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hd)
    linear_combination e
  z := D.z
  R := D.R
  int := D.int

omit [Infinite K] in
private theorem convex_measure_eq_lem_1706 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (IsConvexMeasureExistsPred2 s).1 + γ 0 1 * (IsConvexMeasureExistsPred2 s).2,
      γ 1 0 * (IsConvexMeasureExistsPred2 s).1 + γ 1 1 * (IsConvexMeasureExistsPred2 s).2) =
      c • IsConvexMeasureExistsPred2 (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h₀ => hd (by simp [h₀, h]), by simp [h, IsConvexMeasureExistsPred2]⟩
    · refine ⟨γ 1 0, h, ?_⟩
      simp [h, IsConvexMeasureExistsPred2, mul_div_cancel₀]
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h₀ => hd ?_, by simp [h, IsConvexMeasureExistsPred2]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h₀
    · refine ⟨γ 1 0 * a + γ 1 1, h, ?_⟩
      simp [h, IsConvexMeasureExistsPred2, mul_div_cancel₀]

theorem artin_galois_eq_lem_2592 [DecidableEq K] (γ : GL (Fin 2) K) {matrix_linear_eq_zero_lem_434 : Fin k ↪ OnePoint K} (h : ∀ v, matrix_linear_eq_zero_lem_434 v = γ • nd v) :
    IsArtinGaloisEqZeroPred12 matrix_linear_eq_zero_lem_434 y R (γ • s) = IsArtinGaloisEqZeroPred12 nd y R s := by
  have hE : ∀ v, (move (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y R) γ).matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0 := by
    intro v
    obtain ⟨c, -, hc⟩ := convex_measure_eq_lem_1706 γ (nd v)
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc
    have core_arithmetic_eq_lem_15176 := matrix_linear_eq_zero_lem_914 (matrix_linear_eq_zero_lem_434 v)
    simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, move, matrix_linear_eq_lem_14106, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h v] at core_arithmetic_eq_lem_15176 ⊢
    linear_combination matrixDef_26 (γ • nd v) 0 0 * hc.1 + matrixDef_26 (γ • nd v) 0 1 * hc.2 + c * core_arithmetic_eq_lem_15176
  obtain ⟨c, hc₀, hc⟩ := convex_measure_eq_lem_1706 γ s
  have h₁ := convex_measure_eq_of_matrix_det_lem_16 (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y R) (move (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y R) γ) (↑γ) γ.det_ne_zero (fun _ => rfl) rfl (IsConvexMeasureExistsPred2 s)
  rw [hc] at h₁
  have h₂ := artin_galois_eq_lem_6060 (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y R) (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y R) (.refl _) (artin_galois_eq_zero_lem_36 matrix_linear_eq_zero_lem_434 y R)
    (artin_galois_eq_zero_lem_36 matrix_linear_eq_zero_lem_434 y R) (fun _ => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) (IsConvexMeasureExistsPred2 (γ • s)) hc₀
  rw [← artin_galois_eq_lem_7720 nd y R s _ hE (fun _ => rfl), h₁, h₂]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem artin_galois_eq_lem_1696 (e : ℕ) (a : K) : (ConvexMeasureNs412.convexMeasureDef_12 K p).up e (a : OnePoint K) = (a ^ p ^ e : K) := by
  simp [ConvexMeasureNs412.up, ConvexMeasureNs412.convexMeasureDef_12, coe_frobeniusEquiv, iterate_frobenius]

omit [Infinite K] in
private theorem matrix_linear_lt_lem_428 (e : ℕ) (s : OnePoint K) :
    ((IsConvexMeasureExistsPred2 s).1 ^ p ^ e, (IsConvexMeasureExistsPred2 s).2 ^ p ^ e) = IsConvexMeasureExistsPred2 ((ConvexMeasureNs412.convexMeasureDef_12 K p).up e s) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => simp [IsConvexMeasureExistsPred2, ConvexMeasureNs412.up, hp]
  | coe a => rw [artin_galois_eq_lem_1696]; simp [IsConvexMeasureExistsPred2]

omit [Infinite K] in
private theorem combinatorics_graph_lt_lem_378 (e : ℕ) (s : OnePoint K) (i : Fin 2) :
    matrixDef_26 ((ConvexMeasureNs412.convexMeasureDef_12 K p).up e s) 0 i = matrixDef_26 s 0 i ^ p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => fin_cases i <;> simp [matrixDef_26, ConvexMeasureNs412.up, zero_pow hq]
  | coe a =>
    rw [artin_galois_eq_lem_1696]
    fin_cases i
    · simp [matrixDef_26]
    · show -a ^ p ^ e = (-a) ^ p ^ e
      rw [neg_pow, neg_one_pow_char_pow, neg_one_mul]

theorem artin_galois_eq_lem_3466 (e : ℕ) {matrix_linear_eq_zero_lem_434 : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (ConvexMeasureNs412.convexMeasureDef_12 K p).up e (matrix_linear_eq_zero_lem_434 v))
    (hz : ∀ v, convex_measure_eq_lem_3002 R' (y' v) = (p : ℝ≥0) ^ e • convex_measure_eq_lem_3002 R (y v)) :
    IsArtinGaloisEqZeroPred12 matrix_linear_eq_zero_lem_434 y' R' s = (p : ℝ≥0) ^ e • IsArtinGaloisEqZeroPred12 nd y R ((ConvexMeasureNs412.convexMeasureDef_12 K p).up e s) := by
  unfold IsArtinGaloisEqZeroPred12
  rw [← matrix_linear_lt_lem_428]
  exact ConvexMeasureNs2026.convexMeasureDef_12 p e (matrix_linear_eq_lem_14106 nd y R) (matrix_linear_eq_lem_14106 matrix_linear_eq_zero_lem_434 y' R') (IsConvexMeasureExistsPred2 s) (convex_measure_ne_zero_lem_80 s)
    (fun v i => (congrArg (fun t => matrixDef_26 t 0 i) (h v)).trans (combinatorics_graph_lt_lem_378 p e (matrix_linear_eq_zero_lem_434 v) i)) hz

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
