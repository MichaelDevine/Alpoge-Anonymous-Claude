import Proofs.NumberField.NumberFieldPlaceMatrix2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open aux_sym_5167.AuxNs191.AuxNs380 (auxDef_10532)
open scoped Classical

section Defs
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (n) in
def placeDef_7 (w : FinitePlace F) : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, w (a k) ≤ 1}
  add_mem' ha hb k := (FinitePlace.add_le w _ _).trans (max_le (ha k) (hb k))
  zero_mem' k := by simp
  neg_mem' ha k := by simpa using ha k

def placeMatrixComapDef (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : AddSubgroup (Fin n → F) :=
  (placeDef_7 n w).comap (Matrix.mulVecLin B).toAddMonoidHom

def placeDef_12 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : ℕ :=
  ((placeDef_7 n w).addSubgroupOf (placeMatrixComapDef w B)).index

def placeMatrixDetDef_5 (w : FinitePlace F) (U : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i k, w (U i k) ≤ 1) ∧ w U.det = 1

def matrixDef_28 (d : F) (B : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons d 0 : Fin (n + 1) → F)
    (fun i => (Fin.cons 0 (B i) : Fin (n + 1) → F)))
end Defs

def numberFieldPlaceDef_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (x : F), ∃ a : F, w (x - a) ≤ 1 ∧ ∀ v : FinitePlace F, v ≠ w → v a ≤ 1

def AuxNs5587 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (d : F), d ≠ 0 → w d ≤ 1 → (placeDef_12 w !![d] : ℝ) = (w d)⁻¹

def AuxNs3313 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (U B : Matrix (Fin n) (Fin n) F), placeMatrixDetDef_5 w U →
  placeDef_12 w (U * B) = placeDef_12 w B ∧ placeDef_12 w (B * U) = placeDef_12 w B

def AuxNs1837 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (d : F) (B : Matrix (Fin n) (Fin n) F),
  placeDef_12 w (matrixDef_28 d B) = placeDef_12 w !![d] * placeDef_12 w B

def AuxNs3787 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F), (∀ i k, w (B i k) ≤ 1) →
  ∃ (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (d : F) (B' : Matrix (Fin n) (Fin n) F),
    placeMatrixDetDef_5 w U ∧ placeMatrixDetDef_5 w V ∧ U * B * V = matrixDef_28 d B' ∧
      ∀ i k, w (B' i k) ≤ 1

def numberFieldPlaceMatrixDef_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F), B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (placeDef_12 w B : ℝ) = (w B.det)⁻¹

def numberFieldPlaceMatrixDef_20 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (B : Matrix (Fin n) (Fin n) F) (w : FinitePlace F) (G : AddSubgroup (Fin n → F)),
  (G : Set (Fin n → F)) = {a | (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1} →
  B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (w B.det)⁻¹ ≤ ((auxDef_8717 F n).addSubgroupOf G).index

def numberFieldPlaceMatrixDef_19 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (w : FinitePlace F), Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) → ∃ τ : Fin n → ι,
    ((Φ w * M).submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w ((Φ w * M).submatrix τ' id).det ≤ w ((Φ w * M).submatrix τ id).det) ∧
    placeMatrixFinsetDef_2 M Φ {w} =
      {a | (∀ r, w (((Φ w * M).submatrix τ id *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1}

def numberFieldPlaceMatrixDef_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ((∀ w, (G w).det ≠ 0) → Ψ.det ≠ 0) ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, placeDef_15 p = w → |(Ψ *ᵥ auxDef_10532 F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def auxDef_3476 : Prop := numberFieldPlaceMatrixDef_12 → numberFieldPlaceMatrixDef_24
def AuxNs6784 : Prop := AuxNs5587 → AuxNs3313 → AuxNs1837 →
  AuxNs3787 → numberFieldPlaceMatrixDef_36
def auxDef_13511 : Prop := numberFieldPlaceDef_7 → numberFieldPlaceMatrixDef_36 → numberFieldPlaceMatrixDef_20
def AuxNs3061 : Prop := AuxNs1645 → AuxNs6600 → numberFieldPlaceMatrixDef_19
def auxDef_2858 : Prop := numberFieldPlaceMatrixDef_19 → numberFieldPlaceMatrixDef_20 → numberFieldPlaceMatrixDef_9

end aux_sym_5167.AuxNs1036
