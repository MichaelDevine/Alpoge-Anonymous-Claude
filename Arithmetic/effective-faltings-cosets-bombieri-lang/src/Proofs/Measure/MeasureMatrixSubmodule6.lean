module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

def aux_sym_47 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def aux_sym_6126 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem aux_sym_9294 [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : aux_sym_47 W t x k = ∑ i, t k i • x i := rfl
theorem aux_eq_lem_2185 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    aux_sym_47 W (s * t) = aux_sym_47 W s ∘ₗ aux_sym_47 W t := by
  ext1 x; funext m
  simp only [aux_sym_9294, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem aux_sym_2966 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    aux_sym_47 W s (aux_sym_47 W t x) = aux_sym_47 W (s * t) x := by rw [aux_eq_lem_2185]; rfl
@[simp] theorem aux_eq_lem_2299 [Fintype ι] [DecidableEq ι] : aux_sym_47 W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [aux_sym_9294, Matrix.one_apply]
@[simp] theorem matrix_eq_zero_lem_16 [Fintype ι] : aux_sym_47 W (0 : Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [aux_sym_9294]
theorem eq_of_matrix_lem_489 [Fintype ι] (s t : Matrix κ ι R) : aux_sym_47 W (s + t) = aux_sym_47 W s + aux_sym_47 W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [aux_sym_9294, add_smul, Finset.sum_add_distrib]
theorem aux_eq_lem_9749 [Fintype ι] (t : Matrix κ ι R) : aux_sym_47 W (-t) = -aux_sym_47 W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [aux_sym_9294]
theorem eq_of_matrix_lem_432 [Fintype ι] (s t : Matrix κ ι R) : aux_sym_47 W (s - t) = aux_sym_47 W s - aux_sym_47 W t := by
  rw [sub_eq_add_neg, eq_of_matrix_lem_489, aux_eq_lem_9749, sub_eq_add_neg]
theorem eq_of_matrix_lem_88 [Fintype ι] (c : R) (t : Matrix κ ι R) : aux_sym_47 W (c • t) = c • aux_sym_47 W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [aux_sym_9294, Finset.smul_sum, mul_smul]
theorem aux_sym_2933 [Fintype ι] (x : ι → W) : aux_sym_47 W (0 : Matrix κ ι R) x = 0 := by rw [matrix_eq_zero_lem_16]; rfl
theorem aux_eq_lem_4112 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : aux_sym_47 W (s + t) x = aux_sym_47 W s x + aux_sym_47 W t x := by
  rw [eq_of_matrix_lem_489]; rfl
theorem aux_sym_7709 [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : aux_sym_47 W (-t) x = -aux_sym_47 W t x := by rw [aux_eq_lem_9749]; rfl
theorem eq_of_matrix_lem_242 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : aux_sym_47 W (s - t) x = aux_sym_47 W s x - aux_sym_47 W t x := by
  rw [eq_of_matrix_lem_432]; rfl
theorem aux_eq_lem_12521 [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) : aux_sym_47 W (c • t) x = c • aux_sym_47 W t x := by
  rw [eq_of_matrix_lem_88]; rfl
theorem aux_sym_324 [Fintype ι] [DecidableEq ι] (x : ι → W) : aux_sym_47 W (1 : Matrix ι ι R) x = x := by rw [aux_eq_lem_2299]; rfl
theorem aux_sym_10662 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    aux_sym_47 W (s * t) x = aux_sym_47 W s (aux_sym_47 W t x) := (aux_sym_2966 s t x).symm
theorem aux_sym_7577 [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    aux_sym_47 W (Matrix.fromRows s t) x = Sum.elim (aux_sym_47 W s x) (aux_sym_47 W t x) := by
  funext k; cases k <;> simp [aux_sym_9294]
theorem aux_sym_573 [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R) (x : ι ⊕ ι' → W) :
    aux_sym_47 W (Matrix.fromCols s t) x = aux_sym_47 W s (fun i => x (.inl i)) + aux_sym_47 W t fun k => x (.inr k) := by
  funext k; simp [aux_sym_9294, Fintype.sum_sum_type]
theorem aux_sym_5362 [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R) (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : aux_sym_47 W (Matrix.fromBlocks a b c d) x =
      Sum.elim (aux_sym_47 W a (fun i => x (.inl i)) + aux_sym_47 W b fun k => x (.inr k))
        (aux_sym_47 W c (fun i => x (.inl i)) + aux_sym_47 W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [aux_sym_9294, Fintype.sum_sum_type]
theorem aux_sym_831 [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι) (x : ι' → W) :
    aux_sym_47 W (t.submatrix f e) x = aux_sym_47 W t (x ∘ e.symm) ∘ f := by
  funext k
  simp only [aux_sym_9294, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by simp

open Classical in
def aux_sym_10991 (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem linear_map_eq_lem_49 [Fintype ι] (f : κ → ι) : aux_sym_47 W (aux_sym_10991 R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [aux_sym_9294, Finset.sum_eq_single (f k) (fun i _ h => by simp [aux_sym_10991, h]) (by simp)]
  simp [aux_sym_10991, LinearMap.funLeft_apply]
theorem aux_eq_lem_8387 [Fintype ι] (f : κ → ι) (x : ι → W) : aux_sym_47 W (aux_sym_10991 R f) x = x ∘ f := by
  rw [linear_map_eq_lem_49]; rfl
theorem aux_eq_lem_16193 [Fintype κ] (g : μ → κ) (f : κ → ι) : aux_sym_10991 R g * aux_sym_10991 R f = aux_sym_10991 R (f ∘ g) := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (g m) (fun i _ h => by simp [aux_sym_10991, h]) (by simp)]
  simp [aux_sym_10991]
theorem aux_eq_lem_6557 [DecidableEq ι] : aux_sym_10991 R (id : ι → ι) = 1 := by
  ext i j; simp [aux_sym_10991, Matrix.one_apply, eq_comm]
theorem aux_sym_10754 {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (aux_sym_10991 R f).map φ = aux_sym_10991 S f := by
  ext k i; simp [aux_sym_10991, apply_ite φ]
theorem iff_of_submodule_lem_21 {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ aux_sym_6126 A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end aux_sym_4249
