import Proofs.NumberField.NumberFieldPlaceMatrix15
import Proofs.Measure.MeasureNumberFieldPlace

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
