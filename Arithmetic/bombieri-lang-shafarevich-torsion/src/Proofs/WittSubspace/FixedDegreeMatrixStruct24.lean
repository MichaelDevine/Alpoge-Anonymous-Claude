import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix194

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open Arithmetic2.One (MatrixStruct32)
open AbcStatement (ht)
open Fintype (card)

def MatrixStruct24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → IsInfPlaceMatrixExpExistsPred x V X

def WittSubspaceNs1190 : Prop := IsCoreArithmeticLePred296 → WittSubspaceNs136 → IsSumLePred28 (artinGaloisDef_40 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → ArtinGaloisNs1958 𝓛 c x V A →
    (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (artinGaloisDef_40 0 2 g : ℝ) * (height_2 c + finrankLogDef_14 F) ≤ J → ¬ IsInfPlaceMatrixExpExistsPred x V (J / k) →
    ∃ l, J ≤ artinGaloisDef_40 0 2 g * ht (x l)

def InfPlaceFinPlaceFinrankStruct : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι)
  (κ₁ : FinitePlace F → WittSubspaceNs8 ι) (S : Finset (FinitePlace F)) (sh : φ → WittSubspaceNs8 ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S → (∀ w, sh (a w) = inf_place_fld_8 w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    infPlaceFinPlaceDef_2 (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def WittSubspaceNs464 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι)
  (κ₁ : FinitePlace F → WittSubspaceNs8 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def IsWittSubspaceEqPred102 : Prop := IsCoreArithmeticLePred296 → CombinatoricsGraphNs518 → WittSubspaceNs136 →
  IsSumLePred28 (artinGaloisDef_40 0 1) → MatrixStruct32 → ArtinGaloisNs58 → CoreArithmeticNs3280 → InfPlaceFinPlaceMatrixStruct2 (artinGaloisDef_40 0 2)

end Arithmetic2.FixedDegree
