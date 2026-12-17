import Proofs.NumberField.NumberFieldFinrankLog47
import Proofs.NumberField.NumberFieldMvpolyMatrix113
import Proofs.Convex.ConvexMeasureNumberField2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open aux_sym_5167.One (lead)
open aux_sym_5167.aux_sym_10058 (aux_sym_7889 AuxNs866)
open aux_sym_4157 (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

def auxDef_3356 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F) :
    Set (Fin s → F) :=
  {a | ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1}

def placeMatrixISupDef (V : Matrix ι (Fin s) F) (a : Fin s → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (l : ι), w ((V *ᵥ a) l)

def AuxNs3334 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) : Prop :=
  Function.Injective V.mulVec ∧ ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)

def placeMatrixDetDef_6 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) : Prop :=
  C.det ≠ 0 ∧ ∀ k, (fun i => C i k) ∈ auxDef_3356 V Φ ∧ ∀ a ∈ auxDef_3356 V Φ,
    a ∉ Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) →
      placeMatrixISupDef V (fun i => C i k) ≤ placeMatrixISupDef V a
end Defs

def AuxNs2021 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 V Φ S →
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ auxDef_3356 V Φ, ∀ k, IsIntegral ℤ ((N : F) * a k)

def numberFieldPlaceMatrixDef_37 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 V Φ S →
  ∀ R : ℝ, {a | a ∈ auxDef_3356 V Φ ∧ placeMatrixISupDef V a ≤ R}.Finite

def numberFieldPlaceMatrixDef_34 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 V Φ S → ∃ C, placeMatrixDetDef_6 V Φ C

def AuxNs4426 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (a : Fin s → F),
  (∀ (w : InfinitePlace F) l, w ((V *ᵥ a) l) ≤ placeMatrixISupDef V a) ∧
    (Function.Injective V.mulVec → a ≠ 0 → 0 < placeMatrixISupDef V a)

def numberFieldPlaceMatrixDef_35 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (C : Matrix (Fin s) (Fin s) F), placeMatrixDetDef_6 V Φ C →
  Monotone fun k => placeMatrixISupDef V (fun i => C i k)

def numberFieldPlaceMatrixDef : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 V Φ S → ∀ C, placeMatrixDetDef_6 V Φ C → ∀ k,
  placeMatrixISupDef V (fun i => C i k) ≤ Real.exp (∑ l, ∑ a, ht (V l a) + 2 * aux_sym_7889 F)

def AuxNs4773 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 V Φ S → ∀ C, placeMatrixDetDef_6 V Φ C →
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, Real.log (placeMatrixISupDef V (fun i => C i k)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * aux_sym_7889 F)

def AuxNs775 : Prop := AuxNs2021 → numberFieldPlaceMatrixDef_37
def AuxNs3289 : Prop := numberFieldPlaceMatrixDef_37 → numberFieldPlaceMatrixDef_34
def AuxNs5682 : Prop := AuxNs866 → numberFieldPlaceMatrixDef

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open aux_sym_5167.aux_sym_10058 (aux_sym_7889)
open aux_sym_5167.AuxNs191.AuxNs380 (auxDef_10532)
open Fintype (card)
open scoped Classical

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s n : ℕ}

def matrixDef_315 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    Matrix ι (Fin j) F :=
  (V * C).submatrix id (Fin.castLE j.is_le)

def placeMatrixSubmoduleDef (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F) : Prop :=
  ∀ k : Fin n, Pi.single k 1 ∈ auxDef_3356 M Φ ∧ ∀ a ∈ auxDef_3356 M Φ,
    a ∉ Submodule.span F ((fun k' => (Pi.single k' 1 : Fin n → F)) '' {k' | k' < k}) →
      placeMatrixISupDef M (Pi.single k 1) ≤ placeMatrixISupDef M a

def aux_sym_7746 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (r : Fin n), w ((G w *ᵥ z) r)

def placeDef_15 : mixedEmbedding.index F → InfinitePlace F
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1

variable (F n) in
def auxDef_8717 : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, IsIntegral ℤ (a k)}
  add_mem' ha hb k := (ha k).add (hb k)
  zero_mem' _ := isIntegral_zero
  neg_mem' ha k := (ha k).neg

def placeMatrixFinsetDef_2 (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
    (T : Finset (FinitePlace F)) : Set (Fin n → F) :=
  {a | (∀ w ∈ T, ∀ l, w (((Φ w * M) *ᵥ a) l) ≤ 1) ∧ ∀ w ∉ T, ∀ k, w (a k) ≤ 1}
end Defs

def AuxNs1205 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)),
  (∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = auxDef_3356 M Φ) ∧
    ∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = placeMatrixFinsetDef_2 M Φ T

def AuxNs1375 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 V Φ S → ∀ C, placeMatrixDetDef_6 V Φ C →
  ∀ j : Fin (s + 1), AuxNs3334 (matrixDef_315 V C j) Φ S ∧ placeMatrixSubmoduleDef (matrixDef_315 V C j) Φ ∧
    ∀ k : Fin j, placeMatrixISupDef (matrixDef_315 V C j) (Pi.single k 1) =
      placeMatrixISupDef V (fun i => C i (Fin.castLE j.is_le k))

def numberFieldPlaceMatrixDef_13 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 M Φ S → placeMatrixSubmoduleDef M Φ →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) (τ : Fin n → ι), w (M.submatrix τ id).det ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k, Real.log (placeMatrixISupDef M (Pi.single k 1)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * aux_sym_7889 F)

def AuxNs1645 : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι] (n : ℕ)
  (M : Matrix ι (Fin n) L), Function.Injective M.mulVec →
  ∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0

def AuxNs6600 : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι]
  (w : AbsoluteValue L ℝ) (n : ℕ) (M : Matrix ι (Fin n) L),
  (∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0) → ∃ τ : Fin n → ι,
    (M.submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w (M.submatrix τ' id).det ≤ w (M.submatrix τ id).det) ∧
    ∀ l, ∃ c : Fin n → L, (∀ r, w (c r) ≤ 1) ∧ ∀ k, M l k = ∑ r, c r * M (τ r) k

def AuxNs2218 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, placeDef_15 p = w → |(Ψ *ᵥ auxDef_10532 F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def numberFieldPlaceMatrixDef_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (Λ : Set (Fin n → F))
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (x : Fin n → Fin n → F) (lam : Fin n → ℝ)
  (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
  0 < n → (∀ w, (G w).det ≠ 0) → LinearIndependent F x → Monotone lam → (∀ k, 0 ≤ lam k) →
  (∀ k, ∀ z ∈ Λ, z ∉ Submodule.span F (x '' {i | i < k}) → lam k ≤ aux_sym_7746 G z) →
  (∀ y ∈ L, ∃ z ∈ Λ, y = auxDef_10532 F n z) →
  (∏ k, lam k / (2 * n * 2 ^ n)) ^ finrank ℚ F ≤
    (∏ w : InfinitePlace F, w (G w).det ^ w.mult) * ZLattice.covolume L

def numberFieldPlaceMatrixDef_29 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 M Φ S → (∀ k, Pi.single k 1 ∈ auxDef_3356 M Φ) →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ auxDef_3356 M Φ, y = auxDef_10532 F n z) ∧
      ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)

def AuxNs3228 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (Λ : AddSubgroup (Fin n → F)) (N : ℕ), 0 < N → auxDef_8717 F n ≤ Λ →
  (∀ a ∈ Λ, ∀ k, IsIntegral ℤ ((N : F) * a k)) →
  ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ Λ, y = auxDef_10532 F n z) ∧
    ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L *
      ((auxDef_8717 F n).addSubgroupOf Λ).index ≤
      Real.sqrt |(NumberField.discr F : ℝ)| ^ n

def numberFieldPlaceMatrixDef_9 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (G : AddSubgroup (Fin n → F)) (w : FinitePlace F) (o : ℝ),
  (G : Set (Fin n → F)) = placeMatrixFinsetDef_2 M Φ {w} → Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) →
  (∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o)) →
  Real.exp (-o) ≤ ((auxDef_8717 F n).addSubgroupOf G).index

def AuxNs5406 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)) (w : FinitePlace F) (G₁ G₂ G₃ : AddSubgroup (Fin n → F)),
  w ∉ T → (∀ v ∈ insert w T, ∀ i l, v ((Φ v * M) i l) ≤ 1) →
  (G₁ : Set (Fin n → F)) = placeMatrixFinsetDef_2 M Φ T → (G₂ : Set (Fin n → F)) = placeMatrixFinsetDef_2 M Φ {w} →
  (G₃ : Set (Fin n → F)) = placeMatrixFinsetDef_2 M Φ (insert w T) →
  ((auxDef_8717 F n).addSubgroupOf G₃).index ≠ 0 →
  ((auxDef_8717 F n).addSubgroupOf G₁).index * ((auxDef_8717 F n).addSubgroupOf G₂).index ≤
    ((auxDef_8717 F n).addSubgroupOf G₃).index

def AuxNs2742 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S T : Finset (FinitePlace F)) (G G' : AddSubgroup (Fin n → F)),
  AuxNs3334 M Φ S → (∀ k, Pi.single k 1 ∈ auxDef_3356 M Φ) →
  (G : Set (Fin n → F)) = auxDef_3356 M Φ → (G' : Set (Fin n → F)) = placeMatrixFinsetDef_2 M Φ T →
  auxDef_8717 F n ≤ G' ∧ G' ≤ G ∧ ((auxDef_8717 F n).addSubgroupOf G).index ≠ 0

def numberFieldFinrankLogDef_64 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ), 0 < n → n ≤ m →
  n / 2 * Real.log |(NumberField.discr F : ℝ)| + finrank ℚ F * n * Real.log (2 * n * n * 2 ^ n) ≤
    finrank ℚ F * (2 * (m + 1) ^ 2 * aux_sym_7889 F)

def AuxNs5341 : Prop := AuxNs1375 → numberFieldPlaceMatrixDef_13 → AuxNs4773
def AuxNs6618 : Prop := AuxNs4426 → AuxNs1645 → AuxNs6600 → numberFieldPlaceMatrixDef_24 →
  numberFieldPlaceMatrixDef_29 → numberFieldFinrankLogDef_64 → numberFieldPlaceMatrixDef_13
def AuxNs5141 : Prop := AuxNs2218 → numberFieldPlaceMatrixDef_24
def AuxNs2413 : Prop := AuxNs2021 → AuxNs1205 →
  AuxNs2742 → numberFieldPlaceMatrixDef_9 → AuxNs5406 → AuxNs3228 →
  numberFieldPlaceMatrixDef_29

end aux_sym_5167.AuxNs1036

end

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

end

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_21816 (hA : numberFieldPlaceDef_7) (hP : AuxNs5587)
    (hU : AuxNs3313) (hB : AuxNs1837) (hE : AuxNs3787)
    (h_step_15425 : AuxNs6784) (h_step_36126 : auxDef_13511) (hIM : AuxNs1645)
    (aux_sym_8794 : AuxNs6600) (h_step_47016 : AuxNs3061) (h_step_8232 : auxDef_2858) :
    numberFieldPlaceMatrixDef_9 :=
  h_step_8232 (h_step_47016 hIM aux_sym_8794) (h_step_36126 hA (h_step_15425 hP hU hB hE))

theorem aux_lem_17139 (hF : numberFieldPlaceMatrixDef_12) (hB : auxDef_3476) :
    AuxNs5141 :=
  fun _ => hB hF

end aux_sym_5167.AuxNs1036
