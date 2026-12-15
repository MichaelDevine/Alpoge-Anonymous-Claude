import Proofs.WittSubspace.FixedDegreeWittSubspaceNs8

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.EffectiveForm WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.RelativeForm
open Arithmetic2.One (lead MatrixStruct32)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

def matrixMatrixDef_194 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l

def finPlaceMatrixDef_2 (κ : WittSubspaceNs8 ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1

def IsFinPlaceMatrixPropPred2 (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → IsIdealNormIdealMatrixExistsPred w x v

def IsFinPlaceMatrixPropPred6 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = matrixMatrixDef_194 x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (matrixMatrixDef_194 x V l b) + 2 * finrankLogDef_14 F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * finrankLogDef_14 F)

def IsInfPlaceFinPlacePropPred (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι)
    (κ₁ : FinitePlace F → WittSubspaceNs8 ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (inf_place_fld_8 w).IsLinearRecurrenceEqZeroPred W ∧ (inf_place_fld_8 w).real = true ∧ (inf_place_fld_8 w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(inf_place_fld_8 w).e l)) ≤ 1 ∧ w (u true ^ ((inf_place_fld_8 w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).IsLinearRecurrenceEqZeroPred W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (inf_place_fld_8 w).artin_galois_exists_lem_16 D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).artin_galois_exists_lem_16 D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def MatrixLinearNs1008 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.PolynomialRingsNs10 g → s + r ≤ g →
  ArtinGaloisNs1958 𝓛 c x V A → ∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def WittSubspaceNs910 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι)
  (κ₁ : FinitePlace F → WittSubspaceNs8 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S → IsFinPlaceMatrixPropPred2 x (fun w => finPlaceMatrixDef_2 (κ₁ w) (u false)) S

def FinPlaceMatrixStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  IsFinPlaceMatrixPropPred2 x Φ S → ¬ IsInfPlaceMatrixExpExistsPred x V (J / k) →
  ∃ ν L, IsFinPlaceMatrixPropPred6 x V Φ ν L ∧ ∀ a, J / k < L a

def CoreArithmeticNs3280 : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → WittSubspaceNs8 (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).IsLinearRecurrenceEqZeroPred W) ∧
      ∀ κ' : WittSubspaceNs8 (Fin s ⊕ Fin r), κ'.IsLinearRecurrenceEqZeroPred W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def WittSubspaceStruct300 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (artinGaloisDef_40 0 2 g : ℝ) * (height_2 c + finrankLogDef_14 F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * finrankLogDef_14 F ≤ J

def InfPlaceFinPlaceMatrixStruct2 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → WittSubspaceNs8 (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c x V A → G g * (height_2 c + finrankLogDef_14 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ IsInfPlaceMatrixExpExistsPred x V (J / k) → (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S → IsFinPlaceMatrixPropPred6 x V (fun w => finPlaceMatrixDef_2 (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : WittSubspaceNs422 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.CoreArithmeticNs2644 W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : CoreArithmeticNs64 s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.MatrixLinearNs364 z D W T e (G g) ∧ P.WittSubspaceNs36 z (· ≠ 0) ∧
      P.IsWittSubspaceEqPred6 z (ht · ≤ G g * J) ∧ (∀ i, primePrimeDef (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.wittSubspaceDef_20 z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.wittSubspaceDef_20 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ infPlaceFinPlaceDef_2 (z.β j) a b

def MatrixLinearNs336 : Prop := InfPlaceFinPlaceMatrixStruct6 → FinPlaceMatrixStruct2
def IsWittSubspaceEqPred864 : Prop := IsCoreArithmeticLePred296 → WittSubspaceStruct300
def IsWittSubspaceEqPred580 : Prop := IsCoreArithmeticLePred296 → CombinatoricsGraphNs518 → IsSumLePred28 (artinGaloisDef_40 0 1) → MatrixStruct32 →
  ArtinGaloisNs58 → CoreArithmeticNs3280 → InfPlaceFinPlaceMatrixStruct2 (artinGaloisDef_40 0 2)

end Arithmetic2.FixedDegree
