import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix268

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open Arithmetic2.Roth.Subspace2 (wittSubspaceDef_798)
open scoped Classical

section Defs
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (n) in
def finPlaceDef_6 (w : FinitePlace F) : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, w (a k) ≤ 1}
  add_mem' ha hb k := (FinitePlace.add_le w _ _).trans (max_le (ha k) (hb k))
  zero_mem' k := by simp
  neg_mem' ha k := by simpa using ha k

def finPlaceMatrixFinPlaceDef (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : AddSubgroup (Fin n → F) :=
  (finPlaceDef_6 n w).comap (Matrix.mulVecLin B).toAddMonoidHom

def infPlaceInfPlaceDef (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : ℕ :=
  ((finPlaceDef_6 n w).addSubgroupOf (finPlaceMatrixFinPlaceDef w B)).index

def IsMatrixDetFinPlaceLePred (w : FinitePlace F) (U : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i k, w (U i k) ≤ 1) ∧ w U.det = 1

def matrixMatrixDef_38 (d : F) (B : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons d 0 : Fin (n + 1) → F)
    (fun i => (Fin.cons 0 (B i) : Fin (n + 1) → F)))
end Defs

def FinPlaceStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (x : F), ∃ a : F, w (x - a) ≤ 1 ∧ ∀ v : FinitePlace F, v ≠ w → v a ≤ 1

def WittSubspaceNs984 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (d : F), d ≠ 0 → w d ≤ 1 → (infPlaceInfPlaceDef w !![d] : ℝ) = (w d)⁻¹

def WittSubspaceNs542 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (U B : Matrix (Fin n) (Fin n) F), IsMatrixDetFinPlaceLePred w U →
  infPlaceInfPlaceDef w (U * B) = infPlaceInfPlaceDef w B ∧ infPlaceInfPlaceDef w (B * U) = infPlaceInfPlaceDef w B

def WittSubspaceNs288 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (d : F) (B : Matrix (Fin n) (Fin n) F),
  infPlaceInfPlaceDef w (matrixMatrixDef_38 d B) = infPlaceInfPlaceDef w !![d] * infPlaceInfPlaceDef w B

def WittSubspaceNs638 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F), (∀ i k, w (B i k) ≤ 1) →
  ∃ (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (d : F) (B' : Matrix (Fin n) (Fin n) F),
    IsMatrixDetFinPlaceLePred w U ∧ IsMatrixDetFinPlaceLePred w V ∧ U * B * V = matrixMatrixDef_38 d B' ∧
      ∀ i k, w (B' i k) ≤ 1

def FinPlaceMatrixDetStruct8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F), B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (infPlaceInfPlaceDef w B : ℝ) = (w B.det)⁻¹

def FinPlaceMatrixDetStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (B : Matrix (Fin n) (Fin n) F) (w : FinitePlace F) (G : AddSubgroup (Fin n → F)),
  (G : Set (Fin n → F)) = {a | (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1} →
  B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (w B.det)⁻¹ ≤ ((wittSubspaceDef_674 F n).addSubgroupOf G).index

def FinPlaceMatrixDetStruct4 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (w : FinitePlace F), Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) → ∃ τ : Fin n → ι,
    ((Φ w * M).submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w ((Φ w * M).submatrix τ' id).det ≤ w ((Φ w * M).submatrix τ id).det) ∧
    finPlaceMatrixDef M Φ {w} =
      {a | (∀ r, w (((Φ w * M).submatrix τ id *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1}

def InfPlaceMatrixDetStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ((∀ w, (G w).det ≠ 0) → Ψ.det ≠ 0) ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, infPlaceAbsDef p = w → |(Ψ *ᵥ wittSubspaceDef_798 F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def IsWittSubspaceEqPred406 : Prop := InfPlaceMatrixDetStruct → InfPlaceLinIndepSubmoduleStruct
def WittSubspaceNs1186 : Prop := WittSubspaceNs984 → WittSubspaceNs542 → WittSubspaceNs288 →
  WittSubspaceNs638 → FinPlaceMatrixDetStruct8
def IsWittSubspaceEqPred1522 : Prop := FinPlaceStruct4 → FinPlaceMatrixDetStruct8 → FinPlaceMatrixDetStruct6
def WittSubspaceNs500 : Prop := MatrixLinearNs632 → CoreArithmeticNs3836 → FinPlaceMatrixDetStruct4
def IsWittSubspaceEqPred334 : Prop := FinPlaceMatrixDetStruct4 → FinPlaceMatrixDetStruct6 → FinPlaceMatrixDetStruct2

end Arithmetic2.FixedDegree
