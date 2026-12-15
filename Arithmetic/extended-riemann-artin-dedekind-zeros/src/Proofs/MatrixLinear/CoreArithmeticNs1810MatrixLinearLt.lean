module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1810CombinatoricsGraphEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3452ProdEqMatrix
public import Proofs.MatrixLinear.MatrixLinearNs1364SumIffSubmodule
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearNs62
public import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CoreArithmeticNs3950

variable {A : MatrixLinearNs110} {k : ℕ} (node : Fin k → ℤ)

def IsMatrixLinearLtPred42 (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * (2 * b)) × Fin k) :=
  coreArithmeticDef_1480 fun v (m : Fin (2 * (2 * b))) =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤

namespace MatrixLinearNs784

open CoreArithmeticNs3452

def matrixLinearDef_182 {N : ℕ} (c s : ℕ) (h : c + s = N) : (Fin c × Fin k) ⊕ (Fin s × Fin k) ≃ Fin N × Fin k where
  toFun := Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
    (fun p => (⟨p.1.val + c, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < c then .inl (⟨q.1.val, hq⟩, q.2)
    else .inr (⟨q.1.val - c, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro (⟨j, i⟩ | ⟨j, i⟩)
    · simp
    · simp
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < c
    · simp [hq]
    · simp [hq]
      omega

def matrixLinearDef_162 (b : ℕ) :
    ((Fin b × Fin k) ⊕ (Fin (2 * b) × Fin k)) ⊕ (Fin b × Fin k) ≃ Fin (2 * (2 * b)) × Fin k where
  toFun := Sum.elim (Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
      (fun p => (⟨p.1.val + b, by have := p.1.isLt; omega⟩, p.2)))
    (fun p => (⟨p.1.val + 3 * b, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < b then .inl (.inl (⟨q.1.val, hq⟩, q.2))
    else if hq' : q.1.val < 3 * b then .inl (.inr (⟨q.1.val - b, by omega⟩, q.2))
    else .inr (⟨q.1.val - 3 * b, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro ((⟨j, i⟩ | ⟨j, i⟩) | ⟨j, i⟩)
    · simp
    · have := j.isLt
      simp [show ¬ (j.val + b < b) by omega, show j.val + b < 3 * b by omega]
    · have := j.isLt
      simp [show ¬ (j.val + 3 * b < b) by omega, show ¬ (j.val + 3 * b < 3 * b) by omega]
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < b
    · simp [hq]
    · by_cases hq' : j < 3 * b
      · simp [hq, hq']
        omega
      · simp [hq, hq']
        omega

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

def sumDef_506 {N : ℕ} (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) : W :=
  ∑ p, (prod_eq_of_matrix_sum_lem node n v p.1 p.2 : ℚ) • x p

theorem matrix_linear_eq_zero_lem_690 {N : ℕ} (n : ℕ) (v : Fin k) : sumDef_506 node (0 : Fin N × Fin k → W) n v = 0 := by
  simp [sumDef_506]

theorem matrix_linear_eq_lem_788 (b : ℕ) (x : Fin (2 * b) × Fin k → W) (m : Fin (2 * b)) (v : Fin k) :
    arithmeticAction W (matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b)) x (m, v) = sumDef_506 node x m v := by
  rw [matrix_sum_iff_lem_12]
  rfl

theorem matrix_linear_prop_of_sum_lem_90 {N c s : ℕ} (h : c + s = N) (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) :
    sumDef_506 node x n v = sumDef_506 node (x ∘ matrixLinearDef_182 c s h ∘ Sum.inl) n v +
      ∑ p : Fin s × Fin k, (prod_eq_of_matrix_sum_lem node n v (p.1 + c) p.2 : ℚ) • x (matrixLinearDef_182 c s h (.inr p)) := by
  unfold sumDef_506
  rw [← (matrixLinearDef_182 (k := k) c s h).sum_comp, Fintype.sum_sum_type]
  rfl

theorem matrix_linear_prop_of_sum_lem_96 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) (n : ℕ) (v : Fin k) :
    sumDef_506 node x n v = sumDef_506 node (x ∘ matrixLinearDef_162 b ∘ Sum.inl ∘ Sum.inl) n v +
      ∑ p : Fin (2 * b) × Fin k, (prod_eq_of_matrix_sum_lem node n v (p.1 + b) p.2 : ℚ) • x (matrixLinearDef_162 b (.inl (.inr p))) +
      ∑ p : Fin b × Fin k, (prod_eq_of_matrix_sum_lem node n v (p.1 + 3 * b) p.2 : ℚ) • x (matrixLinearDef_162 b (.inr p)) := by
  unfold sumDef_506
  rw [← (matrixLinearDef_162 (k := k) b).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem sum_mem_lem_66 {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (prod_eq_of_matrix_sum_lem node n v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (poly_coeff_mem_of_mvpoly_lem node s q v : ℚ) • sumDef_506 node y (n - q) v := by
  simp_rw [sum_mem_lem_1614 node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold sumDef_506
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem sum_mem_lem_1036 {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (prod_eq_of_matrix_sum_lem node (n + s) v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (poly_coeff_mem_of_mvpoly_lem node s (s + q) v : ℚ) • sumDef_506 node y (n - q) v := by
  simp_rw [sum_mem_lem_370 node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold sumDef_506
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem matrix_linear_eq_zero_of_inj_lem (hinj : Function.Injective node) (b c s : ℕ) (h : c + s = 2 * b)
    (y : Fin s × Fin k → A.M.W) (hy : ∀ n < s, ∀ v, sumDef_506 node y n v = 0) : y = 0 := by
  let x : Fin (2 * b) × Fin k → A.M.W := Sum.elim 0 y ∘ (matrixLinearDef_182 c s h).symm
  have hx : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b)) x = arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b)) 0 := by
    rw [map_zero]
    funext mv
    rw [matrix_linear_eq_lem_788, matrix_linear_prop_of_sum_lem_90 node h, Pi.zero_apply]
    have hl : x ∘ matrixLinearDef_182 c s h ∘ Sum.inl = 0 := by
      funext p
      simp [x]
    have hr : ∀ p, x (matrixLinearDef_182 c s h (.inr p)) = y p := fun p => by simp [x]
    simp only [hl, hr, matrix_linear_eq_zero_lem_690, zero_add]
    rw [sum_mem_lem_66]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    by_cases hqc : q < c
    · rw [coeff_prod_eq_zero_lem node _ hqc, Int.cast_zero, zero_smul]
    · have := mv.1.isLt
      rw [hy _ (by omega), _root_.smul_zero]
  have h0 : x = 0 := MatrixLinearNs1942.inj_prop_of_matrix_lem_4 (matrix_det_inj_eq_lem_2 node hinj b) hx
  funext p
  have := congrFun h0 (matrixLinearDef_182 c s h (.inr p))
  simpa [x] using this

def IsMatrixLinearLtPred66 (z : A.M.F) (b m : ℕ) : A.M.Sub Unit :=
  if m < b then ⊥ else if m < 3 * b then z.step (2 * (b : ℝ) - m) else ⊤

theorem matrix_linear_lt_lem_416 (z : A.M.F) {b m : ℕ} (h : m < b) : IsMatrixLinearLtPred66 z b m = ⊥ := by
  simp [IsMatrixLinearLtPred66, h]

theorem matrix_linear_le_lem_376 (z : A.M.F) {b n : ℕ} (h : n < 2 * b) : IsMatrixLinearLtPred66 z b (n + b) = z.step ((b : ℝ) - n) := by
  rw [IsMatrixLinearLtPred66, if_neg (by omega), if_pos (by omega)]
  congr 1
  push_cast
  ring

theorem matrix_linear_eq_lem_8600 (z : A.M.F) {b m : ℕ} (h : 3 * b ≤ m) : IsMatrixLinearLtPred66 z b m = ⊤ := by
  rw [IsMatrixLinearLtPred66, if_neg (by omega), if_neg (by omega)]

theorem matrix_linear_iff_lem_170 (z : A.M.F) (hz : A.ConvexMeasureReductionNs2 z) (b m : ℕ) : A.ConvexMeasureNs104 (IsMatrixLinearLtPred66 z b m) := by
  unfold IsMatrixLinearLtPred66
  split_ifs
  · exact convex_measure_eq_lem_6724
  · exact hz.2 _
  · exact convex_measure_eq_lem_3958

theorem matrix_linear_iff_lem_888 (b : ℕ) (U : Fin k → Fin (2 * b) → A.M.Sub Unit)
    (x : Fin (2 * b) × Fin k → A.M.W) :
    x ∈ (pull node b (coreArithmeticDef_1480 U)).1 ↔
      ∀ v (m : Fin (2 * b)), (fun _ : Unit => sumDef_506 node x m v) ∈ (U v m).1 := by
  unfold pull coreArithmeticDef_1480
  simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, MatrixLinearNs2678.matrix_linear_iff_lem_502, matrix_linear_eq_lem_788]

def IsSubmoduleIffPred14 (z : A.M.F) (b n : ℕ) : Submodule ℚ A.M.W :=
  (z.step ((b : ℝ) - n)).1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)

theorem matrix_linear_iff_lem_124 (z : A.M.F) (b n : ℕ) (y : A.M.W) :
    y ∈ IsSubmoduleIffPred14 z b n ↔ (fun _ : Unit => y) ∈ (z.step ((b : ℝ) - n)).1 := Iff.rfl

theorem submodule_mono_le_lem_2 (z : A.M.F) (b : ℕ) : Monotone (IsSubmoduleIffPred14 z b) := fun n n' h =>
  Submodule.comap_mono (CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp (z.anti (by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    linarith)))

theorem matrix_linear_iff_lem_878 (b : ℕ) (z : Fin k → A.M.F) (y : Fin (2 * b) × Fin k → A.M.W) :
    y ∈ (pull node b (coreArithmeticDef_778 z b)).1 ↔ ∀ v, ∀ n < 2 * b, sumDef_506 node y n v ∈ IsSubmoduleIffPred14 (z v) b n := by
  rw [show coreArithmeticDef_778 z b = coreArithmeticDef_1480 fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) from rfl,
    matrix_linear_iff_lem_888]
  simp only [matrix_linear_iff_lem_124]
  exact forall_congr' fun v => Fin.forall_iff

theorem matrix_linear_iff_lem_338 (b : ℕ) (z : Fin k → A.M.F) (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (IsMatrixLinearLtPred42 z b)).1 ↔
      ∀ v, ∀ m < 2 * (2 * b), (fun _ : Unit => sumDef_506 node x m v) ∈ (IsMatrixLinearLtPred66 (z v) b m).1 := by
  rw [IsMatrixLinearLtPred42, matrix_linear_iff_lem_888]
  exact forall_congr' fun v => Fin.forall_iff

theorem matrix_linear_eq_lem_5556 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) {n : ℕ} (hn : n < b) (v : Fin k) :
    sumDef_506 node x n v = sumDef_506 node (x ∘ matrixLinearDef_162 b ∘ Sum.inl ∘ Sum.inl) n v := by
  have hm : ∑ p : Fin (2 * b) × Fin k, (prod_eq_of_matrix_sum_lem node n v (p.1 + b) p.2 : ℚ) •
      x (matrixLinearDef_162 b (.inl (.inr p))) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [coeff_eq_zero_lem_324 node v _ (by omega), Int.cast_zero, zero_smul]
  have hh : ∑ p : Fin b × Fin k, (prod_eq_of_matrix_sum_lem node n v (p.1 + 3 * b) p.2 : ℚ) • x (matrixLinearDef_162 b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [coeff_eq_zero_lem_324 node v _ (by omega), Int.cast_zero, zero_smul]
  rw [matrix_linear_prop_of_sum_lem_96, hm, hh, add_zero, add_zero]

theorem sum_mem_lem_618 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W)
    (hL : x ∘ matrixLinearDef_162 b ∘ Sum.inl ∘ Sum.inl = 0) {n : ℕ} (hn : n < 2 * b) (v : Fin k) :
    sumDef_506 node x (n + b) v = ∑ q ∈ Finset.range (n + 1),
      (poly_coeff_mem_of_mvpoly_lem node b (b + q) v : ℚ) • sumDef_506 node (x ∘ matrixLinearDef_162 b ∘ Sum.inl ∘ Sum.inr) (n - q) v := by
  have hh : ∑ p : Fin b × Fin k, (prod_eq_of_matrix_sum_lem node (n + b) v (p.1 + 3 * b) p.2 : ℚ) •
      x (matrixLinearDef_162 b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [coeff_eq_zero_lem_324 node v _ (by omega), Int.cast_zero, zero_smul]
  rw [matrix_linear_prop_of_sum_lem_96, hL, matrix_linear_eq_zero_lem_690, hh, zero_add, add_zero]
  exact sum_mem_lem_1036 node (x ∘ matrixLinearDef_162 b ∘ Sum.inl ∘ Sum.inr) n b v

theorem matrix_linear_iff_of_inj_lem_4 (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F)
    (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (IsMatrixLinearLtPred42 z b)).1 ↔
      x ∘ matrixLinearDef_162 b ∘ Sum.inl ∘ Sum.inl = 0 ∧
        x ∘ matrixLinearDef_162 b ∘ Sum.inl ∘ Sum.inr ∈ (pull node b (coreArithmeticDef_778 z b)).1 := by
  have hc : ∀ v, ((fun q => (poly_coeff_mem_of_mvpoly_lem node b (b + q) v : ℚ)) 0) ≠ 0 := fun v => by
    simpa using core_arithmetic_ne_zero_of_inj_lem_6 node hinj v b
  rw [matrix_linear_iff_lem_338, matrix_linear_iff_lem_878]
  constructor
  · intro hx
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n < b, ∀ v, sumDef_506 node (x ∘ matrixLinearDef_162 b ∘ Sum.inl ∘ Sum.inl) n v = 0 := by
      intro n hn v
      have := hx v n (by omega)
      rw [matrix_linear_lt_lem_416 _ hn, MatrixLinearNs2678.submodule_iff_lem_2] at this
      rw [← matrix_linear_eq_lem_5556 node b x hn]
      exact congrFun this ()
    have hL := matrix_linear_eq_zero_of_inj_lem node hinj b b b (by ring) _ polynomial_rings_le_of_mvpoly_poly_lem_152
    refine ⟨hL, fun v => ?_⟩
    refine (MatrixLinearNs1364.sum_iff_of_submodule_mono_lem (IsSubmoduleIffPred14 (z v) b) (submodule_mono_le_lem_2 (z v) b)
      (fun q => (poly_coeff_mem_of_mvpoly_lem node b (b + q) v : ℚ)) (hc v) _ _).mp ?_
    intro n hn
    have := hx v (n + b) (by omega)
    rw [matrix_linear_le_lem_376 _ hn, sum_mem_lem_618 node b x hL hn] at this
    exact this
  · rintro ⟨hL, hM⟩ v m hm
    rcases lt_or_ge m b with h1 | h1
    · rw [matrix_linear_lt_lem_416 _ h1, MatrixLinearNs2678.submodule_iff_lem_2, matrix_linear_eq_lem_5556 node b x h1, hL, matrix_linear_eq_zero_lem_690]
      rfl
    · rcases lt_or_ge m (3 * b) with h2 | h2
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + b := ⟨m - b, by omega⟩
        rw [matrix_linear_le_lem_376 _ (by omega), sum_mem_lem_618 node b x hL (by omega)]
        exact (MatrixLinearNs1364.sum_iff_of_submodule_mono_lem (IsSubmoduleIffPred14 (z v) b) (submodule_mono_le_lem_2 (z v) b)
      (fun q => (poly_coeff_mem_of_mvpoly_lem node b (b + q) v : ℚ)) (hc v) _ _).mpr
          (hM v) n (by omega)
      · rw [matrix_linear_eq_lem_8600 _ h2]
        exact Submodule.mem_top

theorem matrix_linear_eq_of_inj_lem_54 (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F) :
    pull node (2 * b) (IsMatrixLinearLtPred42 z b) =
      combinatoricsGraphDef_24 (matrixLinearDef_162 b) (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 (⊥ : A.M.Sub (Fin b × Fin k)) (pull node b (coreArithmeticDef_778 z b))) ⊤) := by
  refine (MatrixLinearNs1942.matrix_linear_eq_lem_12528 _ fun x => ?_).symm
  rw [matrix_linear_iff_of_inj_lem_4 node hinj, MatrixLinearNs2678.matrix_linear_iff_lem_132, MatrixLinearNs2678.matrix_linear_iff_lem_132, MatrixLinearNs2678.submodule_iff_lem_2]
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_212, Submodule.mem_top, and_true]
  rfl

theorem matrix_linear_prop_lem_380 (b : ℕ) {z : Fin k → A.M.F} (hz : ∀ v, A.ConvexMeasureReductionNs2 (z v)) :
    A.ConvexMeasureNs104 (pull node b (coreArithmeticDef_778 z b)) :=
  matrix_eq_lem_860 _ (convex_measure_prop_lem_1702 fun v => matrix_linear_prop_lem_1896 fun m => (hz v).2 _)

theorem matrix_linear_prop_of_sum_lem_40 (d : ConvexMeasureNs62 A) (b : ℕ) (z : A.M.F) :
    ∑ m : Fin (2 * (2 * b)), d.deg (IsMatrixLinearLtPred66 z b m) = ∑ n : Fin (2 * b), d.deg (z.step ((b : ℝ) - n)) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => d.deg (IsMatrixLinearLtPred66 z b m)),
    Fin.sum_univ_eq_sum_range (fun n => d.deg (z.step ((b : ℝ) - n))),
    show 2 * (2 * b) = b + (2 * b + b) by ring]
  simp only [Finset.sum_range_add]
  have h1 : ∑ m ∈ Finset.range b, d.deg (IsMatrixLinearLtPred66 z b m) = 0 :=
    Finset.sum_eq_zero fun m hm => by rw [matrix_linear_lt_lem_416 _ (Finset.mem_range.mp hm), d.matrix_linear_eq_zero_lem_1686]
  have h3 : ∑ m ∈ Finset.range b, d.deg (IsMatrixLinearLtPred66 z b (b + (2 * b + m))) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [matrix_linear_eq_lem_8600 _ (by omega), d.matrix_log_prime_eq_zero_lem]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [add_comm b n, matrix_linear_le_lem_376 _ (Finset.mem_range.mp hn)]

end MatrixLinearNs784

open MatrixLinearNs784 CoreArithmeticNs3452

theorem matrix_linear_eq_of_inj_lem_42 (d : ConvexMeasureNs62 A) (hinj : Function.Injective node) {b : ℕ} (hb : 1 ≤ b)
    {z : Fin k → A.M.F} (hz : ∀ v, A.ConvexMeasureReductionNs2 (z v)) :
    d.deg (pull node (2 * b) (IsMatrixLinearLtPred42 z b)) = d.deg (pull node b (coreArithmeticDef_778 z b)) ∧
      d.deg (IsMatrixLinearLtPred42 z b) = d.deg (coreArithmeticDef_778 z b) := by
  constructor
  · have hΓ := matrix_linear_prop_lem_380 node b hz
    rw [matrix_linear_eq_of_inj_lem_54 node hinj, d.reindex _ _ (convex_measure_eq_lem_7706 (convex_measure_eq_lem_7706 convex_measure_eq_lem_6724 hΓ) convex_measure_eq_lem_3958),
      d.convex_measure_eq_lem_4092 _ _ (convex_measure_eq_lem_7706 convex_measure_eq_lem_6724 hΓ) convex_measure_eq_lem_3958, d.convex_measure_eq_lem_4092 _ _ convex_measure_eq_lem_6724 hΓ, d.matrix_linear_eq_zero_lem_1686, d.matrix_log_prime_eq_zero_lem,
      zero_add, add_zero]
  · have hV : coreArithmeticDef_778 z b = coreArithmeticDef_1480 fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) := rfl
    have hD : IsMatrixLinearLtPred42 z b = coreArithmeticDef_1480 fun v (m : Fin (2 * (2 * b))) => IsMatrixLinearLtPred66 (z v) b m := rfl
    rw [hD, hV, coreArithmeticDef_1480, coreArithmeticDef_1480,
      d.sum_eq_lem_538 fun v => matrix_linear_prop_lem_1896 fun (m : Fin (2 * (2 * b))) => matrix_linear_iff_lem_170 (z v) (hz v) b m,
      d.sum_eq_lem_538 fun v => matrix_linear_prop_lem_1896 fun (m : Fin (2 * b)) => (hz v).2 _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [d.sum_eq_lem_778 fun (m : Fin (2 * (2 * b))) => matrix_linear_iff_lem_170 (z v) (hz v) b m,
      d.sum_eq_lem_778 fun (m : Fin (2 * b)) => (hz v).2 _]
    exact matrix_linear_prop_of_sum_lem_40 d b (z v)

theorem matrix_linear_eq_zero_of_inj_lem_2 (d : ConvexMeasureNs62 A) (hinj : Function.Injective node) :
    ArtinGaloisNs2456 node d 1 (coreArithmeticDef_1480 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) = 0 := by
  have hw : ∀ m : Fin (2 * 1), A.ConvexMeasureNs104 (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) := fun m => by
    split_ifs
    · exact convex_measure_eq_lem_6724
    · exact convex_measure_eq_lem_3958
  have IsPolyCoeffNatDegLePred6 : ∀ m : Fin (2 * 1), d.deg (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) = 0 := fun m => by
    split_ifs
    · exact d.matrix_linear_eq_zero_lem_1686
    · exact d.matrix_log_prime_eq_zero_lem
  have h1 : d.deg (coreArithmeticDef_1480 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤ :
      A.M.Sub (Fin (2 * 1) × Fin k)) = 0 := by
    rw [coreArithmeticDef_1480, d.sum_eq_lem_538 fun v => matrix_linear_prop_lem_1896 hw]
    exact Finset.sum_eq_zero fun v _ => by
      rw [d.sum_eq_lem_778 hw]
      exact Finset.sum_eq_zero fun m _ => IsPolyCoeffNatDegLePred6 m
  have hsplit : ∀ x : Fin (2 * 1) × Fin k → A.M.W, ∀ v,
      sumDef_506 node x 0 v = sumDef_506 node (x ∘ matrixLinearDef_182 1 1 rfl ∘ Sum.inl) 0 v := fun x v => by
    rw [matrix_linear_prop_of_sum_lem_90 node (c := 1) (s := 1) rfl x 0 v, Finset.sum_eq_zero, add_zero]
    intro p _
    rw [coeff_eq_zero_lem_324 node v _ (by omega), Int.cast_zero, zero_smul]
  have analyticMatrixDef : pull node 1 (coreArithmeticDef_1480 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) =
      combinatoricsGraphDef_24 (matrixLinearDef_182 1 1 rfl) (matrix_linear_prop_lem_1388 (⊥ : A.M.Sub (Fin 1 × Fin k)) ⊤) := by
    refine (MatrixLinearNs1942.matrix_linear_eq_lem_12528 _ fun x => ?_).symm
    rw [matrix_linear_iff_lem_888, MatrixLinearNs2678.matrix_linear_iff_lem_132, MatrixLinearNs2678.submodule_iff_lem_2]
    simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_212, Submodule.mem_top, and_true]
    constructor
    · intro hL v m
      by_cases hm : (m : ℕ) = 0
      · rw [if_pos hm, MatrixLinearNs2678.submodule_iff_lem_2, hm, hsplit]
        change (fun _ : Unit => sumDef_506 node ((fun i => x (matrixLinearDef_182 1 1 rfl i)) ∘ Sum.inl) 0 v) = 0
        rw [hL, matrix_linear_eq_zero_lem_690]
        rfl
      · rw [if_neg hm]
        exact Submodule.mem_top
    · intro hx
      refine matrix_linear_eq_zero_of_inj_lem node hinj 1 1 1 rfl _ fun n hn v => ?_
      obtain rfl : n = 0 := by omega
      have := hx v ⟨0, by norm_num⟩
      rw [if_pos rfl, MatrixLinearNs2678.submodule_iff_lem_2] at this
      exact (hsplit x v).symm.trans (congrFun this ())
  rw [ArtinGaloisNs2456, h1, analyticMatrixDef, d.reindex _ _ (convex_measure_eq_lem_7706 convex_measure_eq_lem_6724 convex_measure_eq_lem_3958), d.convex_measure_eq_lem_4092 _ _ convex_measure_eq_lem_6724 convex_measure_eq_lem_3958,
    d.matrix_linear_eq_zero_lem_1686, d.matrix_log_prime_eq_zero_lem]
  norm_num

end CoreArithmeticNs3950

end ArtinDedekindLSeries.CoreArithmeticNs1810
