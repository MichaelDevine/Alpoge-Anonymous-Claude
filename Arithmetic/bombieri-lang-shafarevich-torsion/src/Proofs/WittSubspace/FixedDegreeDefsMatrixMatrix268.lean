import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724
import Proofs.WittSubspace.Subspace2WittSubspace798

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open Arithmetic2.AllDegreesForm (finrankLogDef_14)
open Arithmetic2.Roth.Subspace2 (wittSubspaceDef_798)
open Fintype (card)
open scoped Classical

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s n : ℕ}

def matrixMatrixDef_268 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    Matrix ι (Fin j) F :=
  (V * C).submatrix id (Fin.castLE j.is_le)

def IsInfPlaceSubmoduleMatrixLePred (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F) : Prop :=
  ∀ k : Fin n, Pi.single k 1 ∈ coreArithmeticDef_724 M Φ ∧ ∀ a ∈ coreArithmeticDef_724 M Φ,
    a ∉ Submodule.span F ((fun k' => (Pi.single k' 1 : Fin n → F)) '' {k' | k' < k}) →
      infPlaceFinPlaceMatrixDef M (Pi.single k 1) ≤ infPlaceFinPlaceMatrixDef M a

def infPlaceAbsInfPlaceDef (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (r : Fin n), w ((G w *ᵥ z) r)

def infPlaceAbsDef : mixedEmbedding.index F → InfinitePlace F
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1

variable (F n) in
def wittSubspaceDef_674 : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, IsIntegral ℤ (a k)}
  add_mem' ha hb k := (ha k).add (hb k)
  zero_mem' _ := isIntegral_zero
  neg_mem' ha k := (ha k).neg

def finPlaceMatrixDef (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
    (T : Finset (FinitePlace F)) : Set (Fin n → F) :=
  {a | (∀ w ∈ T, ∀ l, w (((Φ w * M) *ᵥ a) l) ≤ 1) ∧ ∀ w ∉ T, ∀ k, w (a k) ≤ 1}
end Defs

def WittSubspaceNs180 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)),
  (∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = coreArithmeticDef_724 M Φ) ∧
    ∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = finPlaceMatrixDef M Φ T

def WittSubspaceNs212 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), CoreArithmeticNs1966 V Φ S → ∀ C, IsFinPlaceMatrixPropPred4 V Φ C →
  ∀ j : Fin (s + 1), CoreArithmeticNs1966 (matrixMatrixDef_268 V C j) Φ S ∧ IsInfPlaceSubmoduleMatrixLePred (matrixMatrixDef_268 V C j) Φ ∧
    ∀ k : Fin j, infPlaceFinPlaceMatrixDef (matrixMatrixDef_268 V C j) (Pi.single k 1) =
      infPlaceFinPlaceMatrixDef V (fun i => C i (Fin.castLE j.is_le k))

def InfPlaceFinPlaceMatrixStruct : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), CoreArithmeticNs1966 M Φ S → IsInfPlaceSubmoduleMatrixLePred M Φ →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) (τ : Fin n → ι), w (M.submatrix τ id).det ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k, Real.log (infPlaceFinPlaceMatrixDef M (Pi.single k 1)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * finrankLogDef_14 F)

def MatrixLinearNs632 : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι] (n : ℕ)
  (M : Matrix ι (Fin n) L), Function.Injective M.mulVec →
  ∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0

def CoreArithmeticNs3836 : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι]
  (w : AbsoluteValue L ℝ) (n : ℕ) (M : Matrix ι (Fin n) L),
  (∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0) → ∃ τ : Fin n → ι,
    (M.submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w (M.submatrix τ' id).det ≤ w (M.submatrix τ id).det) ∧
    ∀ l, ∃ c : Fin n → L, (∀ r, w (c r) ≤ 1) ∧ ∀ k, M l k = ∑ r, c r * M (τ r) k

def WittSubspaceNs364 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, infPlaceAbsDef p = w → |(Ψ *ᵥ wittSubspaceDef_798 F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def InfPlaceLinIndepSubmoduleStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (Λ : Set (Fin n → F))
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (x : Fin n → Fin n → F) (lam : Fin n → ℝ)
  (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
  0 < n → (∀ w, (G w).det ≠ 0) → LinearIndependent F x → Monotone lam → (∀ k, 0 ≤ lam k) →
  (∀ k, ∀ z ∈ Λ, z ∉ Submodule.span F (x '' {i | i < k}) → lam k ≤ infPlaceAbsInfPlaceDef G z) →
  (∀ y ∈ L, ∃ z ∈ Λ, y = wittSubspaceDef_798 F n z) →
  (∏ k, lam k / (2 * n * 2 ^ n)) ^ finrank ℚ F ≤
    (∏ w : InfinitePlace F, w (G w).det ^ w.mult) * ZLattice.covolume L

def FinPlaceSubmoduleMatrixStruct : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), CoreArithmeticNs1966 M Φ S → (∀ k, Pi.single k 1 ∈ coreArithmeticDef_724 M Φ) →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ coreArithmeticDef_724 M Φ, y = wittSubspaceDef_798 F n z) ∧
      ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)

def WittSubspaceNs532 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (Λ : AddSubgroup (Fin n → F)) (N : ℕ), 0 < N → wittSubspaceDef_674 F n ≤ Λ →
  (∀ a ∈ Λ, ∀ k, IsIntegral ℤ ((N : F) * a k)) →
  ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ Λ, y = wittSubspaceDef_798 F n z) ∧
    ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L *
      ((wittSubspaceDef_674 F n).addSubgroupOf Λ).index ≤
      Real.sqrt |(NumberField.discr F : ℝ)| ^ n

def FinPlaceMatrixDetStruct2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (G : AddSubgroup (Fin n → F)) (w : FinitePlace F) (o : ℝ),
  (G : Set (Fin n → F)) = finPlaceMatrixDef M Φ {w} → Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) →
  (∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o)) →
  Real.exp (-o) ≤ ((wittSubspaceDef_674 F n).addSubgroupOf G).index

def WittSubspaceNs942 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)) (w : FinitePlace F) (G₁ G₂ G₃ : AddSubgroup (Fin n → F)),
  w ∉ T → (∀ v ∈ insert w T, ∀ i l, v ((Φ v * M) i l) ≤ 1) →
  (G₁ : Set (Fin n → F)) = finPlaceMatrixDef M Φ T → (G₂ : Set (Fin n → F)) = finPlaceMatrixDef M Φ {w} →
  (G₃ : Set (Fin n → F)) = finPlaceMatrixDef M Φ (insert w T) →
  ((wittSubspaceDef_674 F n).addSubgroupOf G₃).index ≠ 0 →
  ((wittSubspaceDef_674 F n).addSubgroupOf G₁).index * ((wittSubspaceDef_674 F n).addSubgroupOf G₂).index ≤
    ((wittSubspaceDef_674 F n).addSubgroupOf G₃).index

def WittSubspaceNs456 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S T : Finset (FinitePlace F)) (G G' : AddSubgroup (Fin n → F)),
  CoreArithmeticNs1966 M Φ S → (∀ k, Pi.single k 1 ∈ coreArithmeticDef_724 M Φ) →
  (G : Set (Fin n → F)) = coreArithmeticDef_724 M Φ → (G' : Set (Fin n → F)) = finPlaceMatrixDef M Φ T →
  wittSubspaceDef_674 F n ≤ G' ∧ G' ≤ G ∧ ((wittSubspaceDef_674 F n).addSubgroupOf G).index ≠ 0

def DiscrFinrankLogStruct26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ), 0 < n → n ≤ m →
  n / 2 * Real.log |(NumberField.discr F : ℝ)| + finrank ℚ F * n * Real.log (2 * n * n * 2 ^ n) ≤
    finrank ℚ F * (2 * (m + 1) ^ 2 * finrankLogDef_14 F)

def CoreArithmeticNs3116 : Prop := WittSubspaceNs212 → InfPlaceFinPlaceMatrixStruct → WittSubspaceNs832
def MatrixLinearNs2820 : Prop := WittSubspaceNs758 → MatrixLinearNs632 → CoreArithmeticNs3836 → InfPlaceLinIndepSubmoduleStruct →
  FinPlaceSubmoduleMatrixStruct → DiscrFinrankLogStruct26 → InfPlaceFinPlaceMatrixStruct
def MatrixLinearBoxNs2 : Prop := WittSubspaceNs364 → InfPlaceLinIndepSubmoduleStruct
def WittSubspaceNs400 : Prop := WittSubspaceNs328 → WittSubspaceNs180 →
  WittSubspaceNs456 → FinPlaceMatrixDetStruct2 → WittSubspaceNs942 → WittSubspaceNs532 →
  FinPlaceSubmoduleMatrixStruct

end Arithmetic2.FixedDegree
