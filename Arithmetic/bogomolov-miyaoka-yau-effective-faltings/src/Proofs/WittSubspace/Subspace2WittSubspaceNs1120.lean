module
public import Proofs.WittSubspace.Subspace2InfiniteNorm

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure WittSubspaceNs1120 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

def WittSubspaceNs1120.Regular2 (A : WittSubspaceNs1120 K n) : Prop :=
  (∀ w, (A.inf w).det ≠ 0) ∧ ∀ v ∈ A.T, (A.fin v).det ≠ 0

def WittSubspaceNs1120.infPlaceFinPlaceDef_6 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) : WittSubspaceNs1120 K n where
  T := T
  inf w := Matrix.of fun i j => L (h_eq_hyp_2504 w i) j
  fin v := Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j

def IsExpLePred6 {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁

def finPlaceDiscrLogDef (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|

def finPlaceIdealNormIdealDef (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def polynomial_rings_ne_zero_of_matrix_abs_lem (A : WittSubspaceNs1120 K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ finPlaceIdealNormIdealDef v ^ (-(a v i : ℤ))}

def infPlaceFinPlaceExpDef (A : WittSubspaceNs1120 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)

def infPlaceSubmoduleLogDef (A : WittSubspaceNs1120 K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (finPlaceIdealNormIdealDef v)

def complex_analytic_mem_lem (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

def WittSubspaceNs322 (A : WittSubspaceNs1120 K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a ∧ lam k = infPlaceFinPlaceExpDef A b (x k) ∧
    ∀ z ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a, z ∉ complex_analytic_mem_lem x k.val → lam k ≤ infPlaceFinPlaceExpDef A b z

def wittSubspaceDef_278 (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)

abbrev cardDef_36 (n s : ℕ) := {I : Finset (Fin n) // I.card = s}

def cardDef_70 (n s : ℕ) : cardDef_36 n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

def matrixDef_912 (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((cardDef_70 n s).symm I).1.orderEmbOfFin ((cardDef_70 n s).symm I).2

def matrixMatrixDef_300 {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (matrixDef_912 n s I) (matrixDef_912 n s J)).det

def finrankSubmoduleMatrixDef {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (matrixDef_912 n s I a)).det

def finrankSubmoduleSubmoduleDef (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)

def submoduleDef_6 (U : Submodule K (Fin n → K)) : ℝ := affineHeight (finrankSubmoduleMatrixDef (finrankSubmoduleSubmoduleDef U))

def submoduleDef_114 {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  finrankSubmoduleMatrixDef fun a => L (J a)

def submoduleDef_86 {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) where
  carrier := {matrix_linear_mem_lem_1432 | ∀ J : Fin k → Fin R, submoduleDef_114 L J ⬝ᵥ om = 0 → submoduleDef_114 L J ⬝ᵥ matrix_linear_mem_lem_1432 = 0}
  add_mem' := by
    intro p q hp hq J matrix_eq_zero_lem_168
    simp [dotProduct_add, hp J matrix_eq_zero_lem_168, hq J matrix_eq_zero_lem_168]
  zero_mem' := by
    intro J _
    simp
  smul_mem' := by
    intro t p hp J matrix_eq_zero_lem_168
    simp [dotProduct_smul, hp J matrix_eq_zero_lem_168]

def IsRigid {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ submoduleDef_86 L (finrankSubmoduleMatrixDef (finrankSubmoduleSubmoduleDef T)) = Submodule.span K {finrankSubmoduleMatrixDef (finrankSubmoduleSubmoduleDef T)}

end Arithmetic2.Roth.Subspace2
