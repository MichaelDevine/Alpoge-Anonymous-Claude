module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

def arithmeticAction {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def convex_measure_eq_lem_4092 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem matrix_sum_iff_lem_12 [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction W t x k = ∑ i, t k i • x i := rfl
theorem polynomial_rings_eq_lem_878 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    arithmeticAction W (s * t) = arithmeticAction W s ∘ₗ arithmeticAction W t := by
  ext1 x; funext m
  simp only [matrix_sum_iff_lem_12, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem core_arithmetic_eq_lem_6568 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W s (arithmeticAction W t x) = arithmeticAction W (s * t) x := by rw [polynomial_rings_eq_lem_878]; rfl
@[simp] theorem polynomial_rings_mem_lem_82 [Fintype ι] [DecidableEq ι] : arithmeticAction W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrix_sum_iff_lem_12, Matrix.one_apply]
@[simp] theorem matrix_eq_zero_lem_194 [Fintype ι] : arithmeticAction W (0 : Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrix_sum_iff_lem_12]
theorem matrix_eq_lem_1630 [Fintype ι] (s t : Matrix κ ι R) : arithmeticAction W (s + t) = arithmeticAction W s + arithmeticAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrix_sum_iff_lem_12, add_smul, Finset.sum_add_distrib]
theorem polynomial_rings_eq_lem_4328 [Fintype ι] (t : Matrix κ ι R) : arithmeticAction W (-t) = -arithmeticAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrix_sum_iff_lem_12]
theorem matrix_eq_lem_1436 [Fintype ι] (s t : Matrix κ ι R) : arithmeticAction W (s - t) = arithmeticAction W s - arithmeticAction W t := by
  rw [sub_eq_add_neg, matrix_eq_lem_1630, polynomial_rings_eq_lem_4328, sub_eq_add_neg]
theorem matrix_eq_zero_lem_30 [Fintype ι] (c : R) (t : Matrix κ ι R) : arithmeticAction W (c • t) = c • arithmeticAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrix_sum_iff_lem_12, Finset.smul_sum, mul_smul]
theorem matrix_eq_zero_lem_84 [Fintype ι] (x : ι → W) : arithmeticAction W (0 : Matrix κ ι R) x = 0 := by rw [matrix_eq_zero_lem_194]; rfl
theorem matrix_eq_zero_lem_80 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s + t) x = arithmeticAction W s x + arithmeticAction W t x := by
  rw [matrix_eq_lem_1630]; rfl
theorem polynomial_rings_eq_lem_5172 [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (-t) x = -arithmeticAction W t x := by rw [polynomial_rings_eq_lem_4328]; rfl
theorem matrix_eq_lem_788 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s - t) x = arithmeticAction W s x - arithmeticAction W t x := by
  rw [matrix_eq_lem_1436]; rfl
theorem convex_measure_eq_lem_5700 [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (c • t) x = c • arithmeticAction W t x := by
  rw [matrix_eq_zero_lem_30]; rfl
theorem core_arithmetic_eq_lem_248 [Fintype ι] [DecidableEq ι] (x : ι → W) : arithmeticAction W (1 : Matrix ι ι R) x = x := by rw [polynomial_rings_mem_lem_82]; rfl
theorem core_arithmetic_eq_lem_24950 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := (core_arithmetic_eq_lem_6568 s t x).symm
theorem matrix_eq_lem_2080 [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    arithmeticAction W (Matrix.fromRows s t) x = Sum.elim (arithmeticAction W s x) (arithmeticAction W t x) := by
  funext k; cases k <;> simp [matrix_sum_iff_lem_12]
theorem matrix_eq_lem_122 [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R) (x : ι ⊕ ι' → W) :
    arithmeticAction W (Matrix.fromCols s t) x = arithmeticAction W s (fun i => x (.inl i)) + arithmeticAction W t fun k => x (.inr k) := by
  funext k; simp [matrix_sum_iff_lem_12, Fintype.sum_sum_type]
theorem matrix_eq_lem_1444 [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R) (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : arithmeticAction W (Matrix.fromBlocks a b c d) x =
      Sum.elim (arithmeticAction W a (fun i => x (.inl i)) + arithmeticAction W b fun k => x (.inr k))
        (arithmeticAction W c (fun i => x (.inl i)) + arithmeticAction W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [matrix_sum_iff_lem_12, Fintype.sum_sum_type]
theorem matrix_linear_eq_of_matrix_lem_92 [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι) (x : ι' → W) :
    arithmeticAction W (t.submatrix f e) x = arithmeticAction W t (x ∘ e.symm) ∘ f := by
  funext k
  simp only [matrix_sum_iff_lem_12, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by simp

open Classical in
def IsCoreArithmeticExistsPred526 (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem matrix_linear_eq_lem_10712 [Fintype ι] (f : κ → ι) : arithmeticAction W (IsCoreArithmeticExistsPred526 R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single (f k) (fun i _ h => by simp [IsCoreArithmeticExistsPred526, h]) (by simp)]
  simp [IsCoreArithmeticExistsPred526, LinearMap.funLeft_apply]
theorem matrix_linear_eq_lem_7196 [Fintype ι] (f : κ → ι) (x : ι → W) : arithmeticAction W (IsCoreArithmeticExistsPred526 R f) x = x ∘ f := by
  rw [matrix_linear_eq_lem_10712]; rfl
theorem matrix_eq_lem_2946 [Fintype κ] (g : μ → κ) (f : κ → ι) : IsCoreArithmeticExistsPred526 R g * IsCoreArithmeticExistsPred526 R f = IsCoreArithmeticExistsPred526 R (f ∘ g) := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (g m) (fun i _ h => by simp [IsCoreArithmeticExistsPred526, h]) (by simp)]
  simp [IsCoreArithmeticExistsPred526]
theorem matrix_eq_lem_1206 [DecidableEq ι] : IsCoreArithmeticExistsPred526 R (id : ι → ι) = 1 := by
  ext i j; simp [IsCoreArithmeticExistsPred526, Matrix.one_apply, eq_comm]
theorem submodule_iff_lem_204 {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (IsCoreArithmeticExistsPred526 R f).map φ = IsCoreArithmeticExistsPred526 S f := by
  ext k i; simp [IsCoreArithmeticExistsPred526, apply_ite φ]
theorem matrix_linear_iff_of_submodule_lem_56 {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ convex_measure_eq_lem_4092 A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end PlacedTensorLiouville
