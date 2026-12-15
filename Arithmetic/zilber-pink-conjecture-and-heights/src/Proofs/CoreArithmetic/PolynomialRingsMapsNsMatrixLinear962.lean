import Proofs.CombinatoricsGraph.EMatrixLinearNs1262
import Proofs.PolynomialRings.CoreArithmeticNs1418PolynomialRingsEq
import Proofs.MatrixLinear.CoreArithmeticNs484Ideal4
import Proofs.CoreArithmetic.CoreArithmeticNs2176MatrixEq2478

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace ArtinGaloisNs298.C.PolynomialRingsMapsNs
open MatrixLinearNs2372 CoreArithmeticNs1418 CoreArithmeticNs1418.CoreArithmeticNs484 Matrix Complex Finset
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10)
open OptimalSubvarieties (absDef_574 tau_2 submoduleDef_176 polynomial_rings_eq_lem_2610 matrixLinearDef_1370)
open CoreArithmeticNs2176 (matrix_eq_lem_2478)
variable {g r : ℕ}

def matrixLinearDef_962 (τ : ArtinGaloisNs1088 g) (z : Matrix (Fin g) (Fin r) ℂ) (w : ArtinGaloisNs1088 r) : ArtinGaloisNs1088 (g + r) :=
  (fromBlocks τ z zᵀ w).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem core_arithmetic_eq_of_matrix_lem_276 (τ : ArtinGaloisNs1088 g) (z : Matrix (Fin g) (Fin r) ℂ) (w : ArtinGaloisNs1088 r) :
    tau_2 (matrixLinearDef_962 τ z w) = τ ∧ submoduleDef_176 (matrixLinearDef_962 τ z w) = z ∧ IsFinrankHasSumSumExistsPred (matrixLinearDef_962 τ z w) = w :=
  ⟨by ext i j; simp [tau_2, matrixLinearDef_962], by ext i j; simp [submoduleDef_176, matrixLinearDef_962], by ext i j; simp [IsFinrankHasSumSumExistsPred, matrixLinearDef_962]⟩

theorem core_arithmetic_eq_lem_25068 {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) : matrixLinearDef_962 (tau_2 T) (submoduleDef_176 T) (IsFinrankHasSumSumExistsPred T) = T := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [matrixLinearDef_962, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  exacts [rfl, rfl, h.apply _ _, rfl]

theorem core_arithmetic_eq_of_matrix_lem_712 {X : Type} {P : (X → ℂ) → Prop} {τ : X → ArtinGaloisNs1088 g} {z : X → Matrix (Fin g) (Fin r) ℂ} {w : X → ArtinGaloisNs1088 r}
    (h1 : ∀ i j, P fun x => τ x i j) (h2 : ∀ i j, P fun x => z x i j) (h3 : ∀ i j, P fun x => w x i j) (i j : Fin (g + r)) :
    P fun x => matrixLinearDef_962 (τ x) (z x) (w x) i j := by
  simp only [matrixLinearDef_962, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  exacts [h1 _ _, h2 _ _, h2 _ _, h3 _ _]

theorem matrix_linear_eq_lem_5826 {u v : complexAnalyticDef_90 g} (e : sym u = sym v) : u = v :=
  funext fun p => (core_arithmetic_eq_lem_15258 _ p.2).symm.trans ((congrFun₂ e _ _).trans (core_arithmetic_eq_lem_15258 _ p.2))
theorem core_arithmetic_eq_lem_4058 (v : complexAnalyticDef_90 g) : (sym v).IsSymm := IsSymm.ext fun _ _ => abs_exists_lem_256 _ _ _
theorem matrix_abs_le_lem_34 (t : CoreArithmeticNs484.CoreArithmeticNs2664 g → ℝ) : sumDef_8 t ∈ ConvexMeasureNs1340 g := (core_arithmetic_le_lem_562 (Metric.mem_closedBall_self (by positivity))).1

theorem abs_le_of_matrix_lem_44 {A : Matrix (Fin g) (Fin g) ℝ} {B : Matrix (Fin g) (Fin r) ℝ} {a : ℝ} (hA : ∀ i j, |A i j| ≤ a)
    (hB : ∀ i j, |B i j| ≤ 1) (i : Fin g) (j : Fin r) : |(A * B) i j| ≤ g * a :=
  abs_sum_le_lem_106 univ ((abs_nonneg _).trans (hA i i)) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (hB k j)).trans (hA i k))

theorem IsSubmoduleMatrixMatrixIffPred {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g) {A : Matrix (Fin g) (Fin r) ℝ} {ε : ℝ} (h : ∀ i j, |((sym v).map im * A) i j| ≤ ε)
    (i : Fin g) (j : Fin r) : |A i j| ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * (g * ε) :=
  abs_le_of_matrix_lem_20 (Y := (sym v).map im) (m := fun i => A i j) (by linarith [(core_arithmetic_le_lem_370 g).2.2.2]) core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2.2.1 (fun i => h i j) i

abbrev coreArithmeticDef_1142 (g r : ℕ) := CoreArithmeticNs484.CoreArithmeticNs2664 g ⊕ ((Fin g × Fin r) ⊕ Fin g × Fin r) ⊕ CoreArithmeticNs484.CoreArithmeticNs2664 r
def absMeasurableDef (x : coreArithmeticDef_1142 g r → ℝ) : complexAnalyticDef_90 g := sumDef_8 (matrixLinearDef_800 (x ∘ .inl))
def polynomial_rings_exists_lem_10 (x : coreArithmeticDef_1142 g r → ℝ) : Matrix (Fin g) (Fin r) ℝ := of fun i j => 3 / 2 * idealDef_4 (x (.inr (.inl (.inr (i, j)))))
def IsAbsPropPred2 (x : coreArithmeticDef_1142 g r → ℝ) : Matrix (Fin g) (Fin r) ℂ :=
  of fun i j => ⟨(g + 2) ^ 2 * idealDef_4 (x (.inr (.inl (.inl (i, j))))), ((sym (absMeasurableDef x)).map im * polynomial_rings_exists_lem_10 x) i j⟩
def IsMvpolyPolyLtPred22 (x : coreArithmeticDef_1142 g r → ℝ) : complexAnalyticDef_90 r := fun p => ⟨(g + 2) ^ 2 * idealDef_4 (x (.inr (.inr (.inl p)))), x (.inr (.inr (.inr p)))⟩
def IsAbsLePred110 (x : coreArithmeticDef_1142 g r → ℝ) : ArtinGaloisNs1088 (g + r) := matrixLinearDef_962 (sym (absMeasurableDef x)) (IsAbsPropPred2 x) (sym (IsMvpolyPolyLtPred22 x))

theorem abs_le_lem_1900 (i j : Fin g) (x : coreArithmeticDef_1142 g r → ℝ) : |(sym (absMeasurableDef x) i j).re| ≤ 3 / 4 :=
  polynomial_rings_eq_lem_5628 (P := fun f => ∀ x, |(f x).re| ≤ 3 / 4) (w := absMeasurableDef) (fun p x => by
    simp only [absMeasurableDef, core_arithmetic_eq_lem_3148, matrix_linear_lt_lem_16]; exact abs_le_lem_982 (by norm_num) _) i j x

theorem artin_galois_eq_lem_2998 (x : coreArithmeticDef_1142 g r → ℝ) : MatrixLinearNs2108 (IsAbsLePred110 x) := by
  obtain ⟨e1, e2, -⟩ := core_arithmetic_eq_of_matrix_lem_276 (sym (absMeasurableDef x)) (IsAbsPropPred2 x) (sym (IsMvpolyPolyLtPred22 x))
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := g.cast_nonneg
  have a1 : ∀ i j (x : coreArithmeticDef_1142 g r → ℝ), |(IsAbsPropPred2 x i j).re| ≤ (g + 2 : ℝ) ^ 2 := fun i j x =>
    abs_le_lem_982 (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inl (.inl (i, j)))))
  have a2 := polynomial_rings_eq_lem_5628 (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (w := IsMvpolyPolyLtPred22 (g := g) (r := r)) fun p x =>
    abs_le_lem_982 (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inr (.inl p))))
  have a3 := core_arithmetic_eq_of_matrix_lem_712 (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (τ := fun x => sym (absMeasurableDef x)) (z := IsAbsPropPred2)
    (w := fun x => sym (IsMvpolyPolyLtPred22 x)) (fun i j x => (abs_le_lem_1900 i j x).trans (by nlinarith)) a1 a2
  have polynomial_rings_le_lem_1128 : (IsAbsPropPred2 x).map im = (sym (absMeasurableDef x)).map im * polynomial_rings_exists_lem_10 x := Matrix.ext fun _ _ => rfl
  have polynomial_rings_le_lem_1056 : (fromBlocks (sym (absMeasurableDef x)) (IsAbsPropPred2 x) (IsAbsPropPred2 x)ᵀ (sym (IsMvpolyPolyLtPred22 x))).IsSymm := .fromBlocks (core_arithmetic_eq_lem_4058 _) rfl (core_arithmetic_eq_lem_4058 _)
  refine ⟨polynomial_rings_le_lem_1056.submatrix _, ?_, fun i j => a3 i j x, polynomial_rings_exists_lem_10 x,
    fun i j => abs_le_lem_982 (by norm_num) (x (.inr (.inl (.inr (i, j))))), by rw [IsAbsLePred110, e1, e2, polynomial_rings_le_lem_1128]⟩
  rw [IsAbsLePred110, e1]
  refine ⟨core_arithmetic_eq_lem_4058 _, fun i j => abs_le_lem_1900 i j x, of fun a b => nu_2 a b (matrixLinearDef_800 (x ∘ .inl)), fun k => mvpoly_poly_det_exists_lem_2 k (matrixLinearDef_800 (x ∘ .inl)),
    (threeSiteGhzOrWittVar _).one, (threeSiteGhzOrWittVar _).zero, fun i j l => ?_, (core_arithmetic_eq_lem_25148 _).pos, (matrix_linear_eq_zero_lem_518 _).1, (matrix_linear_eq_zero_lem_518 _).2, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, matrix_linear_eq_lem_3586 l]; exact abs_le_lem_982 (by norm_num) _
  · rw [matrix_eq_lem_1838]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (abs_le_lem_706 (Metric.mem_closedBall_self le_rfl) i j))

theorem inj {x y : coreArithmeticDef_1142 g r → ℝ} (e : IsAbsLePred110 x = IsAbsLePred110 y) : x = y := by
  obtain ⟨a1, a2, a3⟩ := core_arithmetic_eq_of_matrix_lem_276 (sym (absMeasurableDef x)) (IsAbsPropPred2 x) (sym (IsMvpolyPolyLtPred22 x))
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := core_arithmetic_eq_of_matrix_lem_276 (sym (absMeasurableDef y)) (IsAbsPropPred2 y) (sym (IsMvpolyPolyLtPred22 y))
  have e1 : absMeasurableDef x = absMeasurableDef y := matrix_linear_eq_lem_5826 (a1.symm.trans ((congrArg tau_2 e).trans mvpoly_poly_eq_lem_1986))
  have e2 : IsAbsPropPred2 x = IsAbsPropPred2 y := a2.symm.trans ((congrArg submoduleDef_176 e).trans polynomial_rings_eq_lem_4406)
  have matrix_linear_eq_lem_9940 : IsMvpolyPolyLtPred22 x = IsMvpolyPolyLtPred22 y := matrix_linear_eq_lem_5826 (a3.symm.trans ((congrArg IsFinrankHasSumSumExistsPred e).trans polynomial_rings_eq_lem_3516))
  have c : (g + 2 : ℝ) ^ 2 ≠ 0 := by positivity
  funext l
  rcases l with l | (p | p) | p | p
  · exact congrFun (matrix_linear_eq_lem_10178 (matrix_linear_eq_lem_11226 (fun p => (core_arithmetic_eq_lem_3148 _ p).symm.trans ((congrArg re (congrFun e1 p)).trans (core_arithmetic_eq_lem_3148 _ p)))
      fun i j h => (core_arithmetic_le_lem_826 _ ⟨(i, j), h⟩).symm.trans ((congrArg im (congrFun e1 _)).trans (core_arithmetic_le_lem_826 _ ⟨(i, j), h⟩)))) l
  · exact abs_exists_lem_38 (mul_left_cancel₀ c (congrArg re (congrFun₂ e2 p.1 p.2)))
  · have k := IsSubmoduleMatrixMatrixIffPred (matrix_abs_le_lem_34 (matrixLinearDef_800 (y ∘ .inl))) (A := polynomial_rings_exists_lem_10 x - polynomial_rings_exists_lem_10 y) (ε := 0) (fun i j => by
      have : ((sym (absMeasurableDef x)).map im * polynomial_rings_exists_lem_10 x) i j = ((sym (absMeasurableDef y)).map im * polynomial_rings_exists_lem_10 y) i j := congrArg im (congrFun₂ e2 i j)
      rw [e1, absMeasurableDef] at this
      rw [Matrix.mul_sub, Matrix.sub_apply, this, sub_self, abs_zero]) p.1 p.2
    rw [mul_zero, mul_zero, abs_nonpos_iff, Matrix.sub_apply, sub_eq_zero] at k
    exact abs_exists_lem_38 (mul_left_cancel₀ (show (3 / 2 : ℝ) ≠ 0 by norm_num) k)
  · exact abs_exists_lem_38 (mul_left_cancel₀ c (congrArg re (congrFun matrix_linear_eq_lem_9940 p)))
  · exact congrArg im (congrFun matrix_linear_eq_lem_9940 p)

theorem cont_eq_lem_72 {L : List (MatrixLinearNs2726.CoreArithmeticNs2252 (coreArithmeticDef_1142 g r))} (hL : ∀ l, (fun x : coreArithmeticDef_1142 g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ L) (i j : Fin (g + r)) :
    CoreArithmeticNs2090 L (3 * g + 9) fun x => IsAbsLePred110 x i j := by
  have a := polynomial_rings_eq_lem_5628 (P := CoreArithmeticNs2090 L (3 * g + 2 + 2)) (w := absMeasurableDef) fun p =>
    ⟨by simp only [absMeasurableDef, core_arithmetic_eq_lem_3148, matrix_linear_lt_lem_16]; exact MatrixLinearNs2726.A.up (by omega) (submodule_mem_lem_254 hL _ (.inl (.inl p))),
      by simp only [absMeasurableDef, core_arithmetic_le_lem_826]; exact matrix_linear_mem_lem_700 hL _ _ _⟩
  refine core_arithmetic_eq_of_matrix_lem_712 (fun i j => core_arithmetic_mem_lem_1240 (a i j) (by omega)) (fun i j => ⟨MatrixLinearNs2726.A.up (by omega) (submodule_mem_lem_254 hL _ _), ?_⟩)
    (polynomial_rings_eq_lem_5628 (w := IsMvpolyPolyLtPred22) fun p => ⟨MatrixLinearNs2726.A.up (by omega) (submodule_mem_lem_254 hL _ _),
      MatrixLinearNs2726.A.up (by omega) ((pow_one (MatrixLinearNs2726.W L)).ge (MatrixLinearNs2726.A.matrix_linear_mem_of_submodule_matrix_lem_6 _))⟩) i j
  have e : (fun x => (IsAbsPropPred2 x i j).im) =
      ∑ k, (fun x => (sym (absMeasurableDef x) i k).im) * fun x : coreArithmeticDef_1142 g r → ℝ => 3 / 2 * idealDef_4 (x (.inr (.inl (.inr (k, j))))) :=
    funext fun x => by rw [Finset.sum_apply]; exact Matrix.mul_apply
  rw [e]
  exact sum_mem fun k _ => MatrixLinearNs2726.A.up (by omega) (MatrixLinearNs2726.A.matrix_linear_mem_lem_20 (a i k).2 (submodule_mem_lem_254 hL _ _))

theorem abs_le_lem_1114 {T : ArtinGaloisNs1088 (g + r)} (h : IsAbsLePred72 T) : (∀ i j, |(submoduleDef_176 T i j).re| ≤ g + 1) ∧ ∀ i j, |(IsFinrankHasSumSumExistsPred T i j).re| ≤ 1 + g * (g + 1) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have a : ∀ i j, |(submoduleDef_176 T i j).re| ≤ g + 1 := fun i j => by
    have linear_recurrence_eq_lem_486 : |(submoduleDef_176 T i j).re - ((tau_2 T).map re * (((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im)) i j| ≤ 1 := h2 (.inl i) j
    have linear_recurrence_eq_lem_500 := abs_le_of_matrix_lem_44 (A := (tau_2 T).map re) (B := ((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im) (a := 1)
      (fun i j => (h1.2.1 i j).trans (by norm_num)) (fun i j => (abs_neg _).ge.trans (h2 (.inr i) j)) i j
    linarith [abs_sub_abs_le_abs_sub (submoduleDef_176 T i j).re (((tau_2 T).map re * (((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im)) i j)]
  refine ⟨a, fun i j => ?_⟩
  have b : ∀ i j, |∑ k, polynomial_rings_eq_lem_2610 T (.inr k) i * (submoduleDef_176 T k j).re| ≤ g * (g + 1) := fun i j => abs_sum_le_lem_106 univ (by positivity) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (h2 _ _)).trans (a _ _))
  have e : matrixLinearDef_1370 T i j = IsFinrankHasSumSumExistsPred T i j + ((2⁻¹ : ℝ) : ℂ) *
      (∑ k, (polynomial_rings_eq_lem_2610 T (.inr k) i : ℂ) * submoduleDef_176 T k j + ∑ k, (polynomial_rings_eq_lem_2610 T (.inr k) j : ℂ) * submoduleDef_176 T k i) := by
    rw [ofReal_inv, ofReal_ofNat]
    simp only [matrixLinearDef_1370, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, mul_comm (submoduleDef_176 T _ i)]
    rfl
  have k := h3 i j
  simp only [e, add_re, re_ofReal_mul, re_sum, abs_le] at k
  rw [abs_le]
  constructor <;> linarith [k.1, k.2, (abs_le.1 (b i j)).1, (abs_le.1 (b i j)).2, (abs_le.1 (b j i)).1, (abs_le.1 (b j i)).2]

theorem surj_eq_lem {b : ℕ} (hb : absDef_436 3 (g + 8) ≤ b) {T : ArtinGaloisNs1088 (g + r)} (h : MatrixLinearExpansionNs b T) : ∃ x, IsAbsLePred110 x = T := by
  obtain ⟨⟨t1, t2⟩, S, hS, h⟩ := h
  obtain ⟨r1, r2⟩ := abs_le_lem_1114 hS
  obtain ⟨-, ⟨s1', s2, ν, d, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩, witt_subspace_eq_lem_2272, -⟩ := hS
  obtain ⟨-, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := core_arithmetic_le_lem_370 g
  have MatrixLinearNs996 : (0 : ℝ) < polynomial_rings_eq_lem_2 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ polynomial_rings_eq_lem_2 g := by nlinarith
  have abelianHeightsDef_598 : 4 * (g + 1 : ℝ) ≤ polynomial_rings_eq_lem_2 g := by nlinarith
  have e0 : 0 < 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 := by positivity
  have e2 : (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * ((polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4)) = 1 := by field_simp
  have matrix_linear_eq_lem_9940 : 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
    (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
  have matrix_linear_eq_lem_662 : polynomial_rings_eq_lem_2 g ^ 4 ≤ b := (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans
    ((E.combinatorics_graph_le_lem_1048 g).2.2.2.trans ((core_arithmetic_le_lem_1846 (by norm_num) _).trans hb))
  replace h := fun i j => (h i j).trans (one_div_le_one_div_of_le (pow_pos MatrixLinearNs996 4) (by exact_mod_cast matrix_linear_eq_lem_662))
  generalize 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 = ε at h e0 e2 matrix_linear_eq_lem_9940
  have linear_recurrence_eq_lem_476 : 0 < (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * ε := by positivity
  have hr : ∀ i j, |(T i j).re| ≤ |(S i j).re| + ε := fun i j => by
    linarith [abs_sub_abs_le_abs_sub (T i j).re (S i j).re, show |(T i j).re - (S i j).re| ≤ ε from (abs_re_le_norm _).trans (h i j)]
  have hi : ∀ i j, |(T i j).im - (S i j).im| ≤ ε := fun i j => (abs_im_le_norm (T i j - S i j)).trans (h i j)
  have u : CoreArithmeticNs466 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have convexMeasureDef_642 := core_arithmetic_eq_lem_20662 u polynomial_rings_le_lem_1128 fun i j _ => rfl
  obtain ⟨t0, -, polynomial_rings_eq_lem_4406, -⟩ := matrix_linear_exists_of_abs_lem_20 (Y := sumDef_444 ν d) (η := 0) 0 (fun _ => by simp) a1 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 (fun i => by linarith [polynomial_rings_le_lem_1128 i])
    fun i j h => by simp [convexMeasureDef_642 i j h]
  have dl : ∀ i, 8 * (polynomial_rings_eq_lem_2 g * ε) ≤ d i := fun i => by
    have := (core_arithmetic_eq_lem_25148 t0).one i
    simp only [polynomial_rings_eq_lem_4406, convexMeasureDef_642 i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ MatrixLinearNs996
    nlinarith [mul_le_mul_of_nonneg_right cN (polynomial_rings_le_lem_1128 i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 by nlinarith) linear_recurrence_eq_lem_476.le]
  have η := mul_le_mul_of_nonneg_right polynomial_rings_not_lem_24 e0.le
  have sp : sym (mvpolyPolySuppDef_10 (tau_2 T)) = tau_2 T := matrix_eq_lem_2478 t2.1
  obtain ⟨x1, c1, matrix_linear_eq_lem_12938⟩ := matrix_linear_exists_of_abs_lem_2 (Y := polynomialRingsDef_766 (mvpolyPolySuppDef_10 (tau_2 T))) (fun q => (mvpolyPolySuppDef_10 (tau_2 T) q).re)
    (fun q => (hr _ _).trans_lt (by linarith [show |(S (Fin.castAdd r q.1.1) (Fin.castAdd r q.1.2)).re| ≤ 1 / 2 from s2 _ _]))
    a1 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 dl fun i j h => (abs_le_lem_228 u dl (by positivity) e0.le (fun i j _ => by
      rw [polynomialRingsDef_766, sp, ← matrix_eq_lem_1838, ← a7]; exact hi _ _) (η.trans (by linarith [mul_pos MatrixLinearNs996 e0])) i j h).trans η
  have e := abs_le_lem_1964 c1 matrix_linear_eq_lem_12938
  have m1 := mul_nonsing_inv_cancel_left ((tau_2 T).map im) ((submoduleDef_176 T).map im) t2.2.det_pos.ne'.isUnit
  have m0 := mul_nonsing_inv_cancel_left ((tau_2 S).map im) ((submoduleDef_176 S).map im) s1'.2.det_pos.ne'.isUnit
  have log_sum_prod_exists_lem : ∀ i j, |(((tau_2 S).map im)⁻¹ * (submoduleDef_176 S).map im) i j| ≤ 1 := fun i j => (abs_neg _).ge.trans (witt_subspace_eq_lem_2272 (.inr i) j)
  generalize ((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im = α at m1
  generalize ((tau_2 S).map im)⁻¹ * (submoduleDef_176 S).map im = β at m0 log_sum_prod_exists_lem
  have abelian_heights_eq_lem_2914 := IsSubmoduleMatrixMatrixIffPred (e ▸ matrix_abs_le_lem_34 (matrixLinearDef_800 x1)) (A := α - β) (ε := ε + g * ε) fun i j => by
    rw [sp, show (tau_2 T).map im * (α - β) = (submoduleDef_176 T).map im - (submoduleDef_176 S).map im - ((tau_2 T).map im - (tau_2 S).map im) * β by
      rw [Matrix.mul_sub, Matrix.sub_mul, m1, m0]; abel]
    exact (abs_sub _ _).trans (add_le_add (hi _ _) (abs_le_of_matrix_lem_44 (fun _ _ => hi _ _) log_sum_prod_exists_lem i j))
  choose core_arithmetic_le_lem_5742 h2 using fun p : Fin g × Fin r => matrix_linear_exists_of_abs_lem (c := (g + 2) ^ 2) (u := (submoduleDef_176 T p.1 p.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r1 p.1 p.2) matrix_linear_eq_lem_9940.le) (by nlinarith)))
  choose core_arithmetic_le_lem_5916 h3 using fun p : Fin g × Fin r => matrix_linear_exists_of_abs_lem (c := 3 / 2) (u := α p.1 p.2) (by
    have q := mul_le_mul_of_nonneg_right (show 16 * (g * (g + 1)) ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 by nlinarith) linear_recurrence_eq_lem_476.le
    linarith [abs_sub_abs_le_abs_sub (α p.1 p.2) (β p.1 p.2), log_sum_prod_exists_lem p.1 p.2, show |α p.1 p.2 - β p.1 p.2| ≤ _ from abelian_heights_eq_lem_2914 p.1 p.2])
  choose core_arithmetic_le_lem_306 h4 using fun p : CoreArithmeticNs1322 r => matrix_linear_exists_of_abs_lem (c := (g + 2) ^ 2) (u := (IsFinrankHasSumSumExistsPred T p.1.1 p.1.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r2 p.1.1 p.1.2) matrix_linear_eq_lem_9940.le) (by nlinarith)))
  let x : coreArithmeticDef_1142 g r → ℝ := Sum.elim x1 (Sum.elim (Sum.elim core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916) (Sum.elim core_arithmetic_le_lem_306 fun p => (IsFinrankHasSumSumExistsPred T p.1.1 p.1.2).im))
  have f1 : sym (absMeasurableDef x) = tau_2 T := (congrArg sym e).trans sp
  have f2 : polynomial_rings_exists_lem_10 x = α := Matrix.ext fun i j => h3 (i, j)
  have linear_recurrence_eq_lem_228 : IsAbsPropPred2 x = submoduleDef_176 T := Matrix.ext fun i j => Complex.ext (h2 (i, j)) (by
    change ((sym (absMeasurableDef x)).map im * polynomial_rings_exists_lem_10 x) i j = _
    rw [f1, f2, m1]; rfl)
  have linear_recurrence_eq_lem_836 : IsMvpolyPolyLtPred22 x = mvpolyPolySuppDef_10 (IsFinrankHasSumSumExistsPred T) := funext fun p => Complex.ext (h4 p) rfl
  exact ⟨x, by rw [IsAbsLePred110, f1, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, matrix_eq_lem_2478 (p := IsFinrankHasSumSumExistsPred T) (t1.submatrix _), core_arithmetic_eq_lem_25068 t1]⟩

theorem complex_analytic_eq_lem_4 : PolynomialRingsMapsNs := fun g r => by
  have hL : ∀ l, (fun x : coreArithmeticDef_1142 g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ complexAnalyticDef_34 (coreArithmeticDef_1142 g r) := fun l =>
    List.mem_map_of_mem (f := fun l (x : coreArithmeticDef_1142 g r → ℝ) => (√(1 + x l * x l))⁻¹) (mem_toList.2 (mem_univ l))
  letI := Classical.decEq (coreArithmeticDef_1142 g r)
  refine ⟨coreArithmeticDef_1142 g r, inferInstance, this, IsAbsLePred110, ?_, matrix_linear_eq_lem_7716 hL fun f hf => (List.mem_map.1 hf).imp fun _ h => h.2,
    fun _ _ => inj, cont_eq_lem_72 hL, artin_galois_eq_lem_2998, fun b hb T => surj_eq_lem hb⟩
  have := card_le_lem_406 g
  have := card_le_lem_406 r
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end ArtinGaloisNs298.C.PolynomialRingsMapsNs
