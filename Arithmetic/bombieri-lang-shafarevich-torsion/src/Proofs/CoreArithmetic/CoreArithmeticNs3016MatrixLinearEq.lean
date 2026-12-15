import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs3016
open Matrix

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem matrix_linear_eq_lem_3152 (L : TorsionPoints.WittSubspaceNs1120 Γ ι) (s : Γ) : (L.pow ι).ρ s = blockDiagonal fun _ => L.ρ s := rfl
theorem matrix_linear_eq_lem_11682 (L : TorsionPoints.WittSubspaceNs1120 Γ ι) : (L.pow ι).j = blockDiagonal fun _ => L.j := rfl

def ev (n : ℕ+) : TorsionPoints.CoreArithmeticNs2548 →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp TorsionPoints.CoreArithmeticNs2548.subtype

theorem matrix_eq_lem_658 (n : ℕ+) {κ μ : Type} (u : Matrix κ μ TorsionPoints.CoreArithmeticNs2548) : TorsionPoints.matrix_linear_exists_lem_470 n u = u.map (ev n) := rfl

theorem matrix_eq_lem_990 (n : ℕ+) (a b : Matrix ι ι TorsionPoints.CoreArithmeticNs2548) : TorsionPoints.matrix_linear_exists_lem_470 n (a * b) = TorsionPoints.matrix_linear_exists_lem_470 n a * TorsionPoints.matrix_linear_exists_lem_470 n b := by
  rw [matrix_eq_lem_658, matrix_eq_lem_658, matrix_eq_lem_658, Matrix.map_mul]

theorem matrix_eq_lem_774 (n : ℕ+) : TorsionPoints.matrix_linear_exists_lem_470 n (1 : Matrix ι ι TorsionPoints.CoreArithmeticNs2548) = 1 := by
  rw [matrix_eq_lem_658, Matrix.map_one _ (map_zero _) (map_one _)]

theorem core_arithmetic_eq_of_matrix_lem_228 (n : ℕ+) (a : Matrix ι ι TorsionPoints.CoreArithmeticNs2548) :
    TorsionPoints.matrix_linear_exists_lem_470 n (blockDiagonal fun _ : ι => a) = blockDiagonal fun _ : ι => TorsionPoints.matrix_linear_exists_lem_470 n a := by
  rw [matrix_eq_lem_658, matrix_eq_lem_658, blockDiagonal_map _ _ (map_zero _)]

section
variable {R : Type} [Ring R]

theorem core_arithmetic_eq_of_matrix_lem_416 (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (A * blockDiagonal fun _ : ι => D).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      A.submatrix (fun i => (i, k)) (fun i => (i, k')) * D := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem core_arithmetic_eq_of_matrix_lem_868 (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (blockDiagonal (fun _ : ι => D) * A).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      D * A.submatrix (fun i => (i, k)) (fun i => (i, k')) := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]
end

theorem core_arithmetic_mem_of_matrix_lem_16 (L : TorsionPoints.WittSubspaceNs1120 Γ ι) {u : Matrix (ι × ι) (ι × ι) ℤ}
    (hu : u ∈ TorsionPoints.Hom (L.pow ι) (L.pow ι) ⊤) (k k' : ι) :
    u.submatrix (fun i => (i, k)) (fun i => (i, k')) ∈ TorsionPoints.Hom L L ⊤ := by
  have hu' : _ ∧ _ := hu
  refine (show _ ∧ _ from ⟨?_, fun s _ => ?_⟩)
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k'))) hu'.1
    simp only [matrix_linear_eq_lem_11682, core_arithmetic_eq_of_matrix_lem_416, core_arithmetic_eq_of_matrix_lem_868] at h
    exact h
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k')))
      (hu'.2 s trivial)
    simp only [matrix_linear_eq_lem_3152, core_arithmetic_eq_of_matrix_lem_416, core_arithmetic_eq_of_matrix_lem_868] at h
    exact h

theorem matrix_linear_mem_lem_14 (L : TorsionPoints.WittSubspaceNs1120 Γ ι) (n : ℕ+) (φ : Matrix ι ι (ZMod n))
    (hφ : ∀ u ∈ TorsionPoints.Hom L L ⊤, φ * TorsionPoints.IsAbsPropPred2 (ZMod n) u = TorsionPoints.IsAbsPropPred2 (ZMod n) u * φ)
    {u : Matrix (ι × ι) (ι × ι) ℤ} (hu : u ∈ TorsionPoints.Hom (L.pow ι) (L.pow ι) ⊤) :
    blockDiagonal (fun _ : ι => φ) * TorsionPoints.IsAbsPropPred2 (ZMod n) u =
      TorsionPoints.IsAbsPropPred2 (ZMod n) u * blockDiagonal (fun _ : ι => φ) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  have h := congrFun (congrFun (hφ _ (core_arithmetic_mem_of_matrix_lem_16 L hu k k')) i) i'
  have e1 := congrFun (congrFun (core_arithmetic_eq_of_matrix_lem_868 (TorsionPoints.IsAbsPropPred2 (ZMod n) u) φ k k') i) i'
  have e2 := congrFun (congrFun (core_arithmetic_eq_of_matrix_lem_416 (TorsionPoints.IsAbsPropPred2 (ZMod n) u) φ k k') i) i'
  simp only [submatrix_apply] at e1 e2
  rw [e1, e2]
  exact h

def polynomial_rings_eq_lem_7108 (n : ℕ+) : (ι × ι → ZMod n) →+ Matrix ι ι (ZMod n) where
  toFun p := Matrix.of fun i k => p (i, k)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem matrix_zmod_eq_lem_46 (n : ℕ+) (p : ι × ι → ZMod n) (i k : ι) : polynomial_rings_eq_lem_7108 n p i k = p (i, k) := rfl

theorem core_arithmetic_eq_of_matrix_zmod_lem_28 (n : ℕ+) (D : Matrix ι ι (ZMod n)) (p : ι × ι → ZMod n) :
    polynomial_rings_eq_lem_7108 n (blockDiagonal (fun _ : ι => D) *ᵥ p) = D * polynomial_rings_eq_lem_7108 n p := by
  ext i k
  simp [matrix_zmod_eq_lem_46, mulVec, dotProduct, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem core_arithmetic_eq_zero_of_matrix_zmod_lem (n : ℕ+) (x : Matrix ι ι (ZMod n)) : -x = ((n : ℕ) - 1) • x := by
  have h : (n : ℕ) • x = 0 := by ext i j; simp
  rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← succ_nsmul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr n.ne_zero), h]

theorem core_arithmetic_eq_of_matrix_zmod_lem_32 (n : ℕ+) (a : Matrix ι ι (ZMod n)) (f : Γ → Matrix ι ι (ZMod n)) (l : List Γ) :
    a * (l.map f).sum = (l.map fun s => a * f s).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mul_add, ih]

def S (L : TorsionPoints.WittSubspaceNs1120 Γ ι) (n : ℕ+) : AddSubgroup (ι × ι → ZMod n) where
  carrier := {p | ∃ l : List Γ, polynomial_rings_eq_lem_7108 n p = (l.map fun s => TorsionPoints.matrix_linear_exists_lem_470 n (L.ρ s)).sum}
  zero_mem' := ⟨[], by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl⟩ ⟨l', hl'⟩
    exact ⟨l ++ l', by simp [map_add, hl, hl']⟩
  neg_mem' := by
    rintro a ⟨l, hl⟩
    refine ⟨(List.replicate ((n : ℕ) - 1) l).flatten, ?_⟩
    rw [map_neg, hl, core_arithmetic_eq_zero_of_matrix_zmod_lem]
    simp only [List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate]

theorem artin_galois_exists_of_submodule_lem (L : TorsionPoints.WittSubspaceNs1120 Γ ι) (n : ℕ+) : TorsionPoints.Stab (L.pow ι) n (S L n) := by
  rintro t p ⟨l, hl⟩
  refine ⟨l.map (t * ·), ?_⟩
  rw [matrix_linear_eq_lem_3152, core_arithmetic_eq_of_matrix_lem_228, core_arithmetic_eq_of_matrix_zmod_lem_28, hl, core_arithmetic_eq_of_matrix_zmod_lem_32, List.map_map]
  simp [Function.comp_def, map_mul, matrix_eq_lem_990]

theorem ideal_exists_of_prime_lem (L : TorsionPoints.WittSubspaceNs1120 Γ ι) (X : ℕ) (h : TorsionPoints.Sub (L.pow ι) X) : TorsionPoints.TensorLiouvilleNs146 L X := by
  intro n
  obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := h n (S L n) (artin_galois_exists_of_submodule_lem L n)
  refine ⟨N, hN, hNX, fun φ hφ => ?_⟩
  let v : ι × ι → ZMod n := fun p => (1 : Matrix ι ι (ZMod n)) p.1 p.2
  have hv1 : polynomial_rings_eq_lem_7108 n v = 1 := by ext i k; rfl
  have core_arithmetic_eq_lem_15176 : v ∈ S L n := ⟨[1], by rw [hv1]; simp [matrix_eq_lem_774]⟩
  obtain ⟨q, hq⟩ := h2 v core_arithmetic_eq_lem_15176
  have hc := matrix_linear_mem_lem_14 L n φ hφ hu
  have key : N • (blockDiagonal (fun _ : ι => φ) *ᵥ v) ∈ S L n := by
    rw [← mulVec_smul, ← hq, mulVec_mulVec, hc, ← mulVec_mulVec]
    exact h1 _
  obtain ⟨l, hl⟩ := key
  refine ⟨l, ?_⟩
  rw [← hl, map_nsmul, core_arithmetic_eq_of_matrix_zmod_lem_28, hv1, mul_one]

end TorsionPoints.P.CoreArithmeticNs3016

theorem TorsionPoints.P.IsAbsExistsPred156 : TorsionPoints.CoreArithmeticNs3016 := by
  intro Γ ι _ _ _ L X h
  exact TorsionPoints.P.CoreArithmeticNs3016.ideal_exists_of_prime_lem L X h
