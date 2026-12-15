import Proofs.WittSubspace.FixedDegreeFactorsWittSubspaceFactors

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open Arithmetic2.One (lead MatrixStruct32)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht)
open Fintype (card)

section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}

def IsFinPlaceMatrixPropPred (d : WittSubspaceFactorsNs F s r) (k θ g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.PolynomialRingsNs10 g ∧ ArtinGaloisNs1958 𝓛 c d.x V A ∧ (artinGaloisDef_40 0 2 g : ℝ) * (height_2 c + finrankLogDef_14 F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ IsInfPlaceMatrixExpExistsPred d.x V (d.J / k) ∧
  (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  IsInfPlaceFinPlacePropPred d.K d.D d.W d.x d.J d.u d.inf_place_fld_8 d.κ₁ S ∧
  IsFinPlaceMatrixPropPred6 d.x V (fun w => finPlaceMatrixDef_2 (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = artinGaloisDef_40 0 2 g

def IsFinPlaceDetNeZeroPred (d : WittSubspaceFactorsNs F s r) (g : ℕ) (ch : WittSubspaceStruct172 s r φ) : Prop :=
  (∀ f, (ch.shape f).IsLinearRecurrenceEqZeroPred d.W) ∧
  (∀ κ, κ.IsLinearRecurrenceEqZeroPred d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.matrixDef_10 (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ artinGaloisDef_40 0 2 g * ht (d.x ch.l₁)

def logSumFinPlaceDef (d : WittSubspaceFactorsNs F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def WittSubspaceFactorsNs.wittSubspaceDef_534 (d : WittSubspaceFactorsNs F s r) [Fintype φ] (ch : WittSubspaceStruct172 s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_744 ch (d.finPlaceInfPlaceDef ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)))
end Hyp

def IsFinPlacePropPred4 (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    WittSubspaceFactorsNs F s r → ℕ → ℕ → ℕ → WittSubspaceStruct172 s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : WittSubspaceFactorsNs F s r)
    (k θ g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : WittSubspaceStruct172 s r φ), IsFinPlaceMatrixPropPred d k θ g 𝓛 c V A S → IsFinPlaceDetNeZeroPred d g ch → P F s r φ d k θ g ch S

def CoreArithmeticNs2782 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : WittSubspaceFactorsNs F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = matrixMatrixDef_194 d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.matrixDef_10 (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def IsWittSubspaceEqPred594 : Prop := IsCoreArithmeticLePred296 → IsSumLePred28 (artinGaloisDef_40 0 1) → IsFinPlacePropPred4
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.sum_exists_of_abs_lem ch).CoreArithmeticNs2644 d.W d.T θ (artinGaloisDef_40 0 2 g)

def MatrixLinearNs2766 : Prop := ArtinGaloisNs58 → IsFinPlacePropPred4
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.sum_exists_of_abs_lem ch).MatrixLinearNs364 (d.mvpolyPolyCoeffDef ch e) d.D d.W d.T e d.t

def IsWittSubspaceNeZeroPred40 : Prop := ArtinGaloisNs58 → IsFinPlacePropPred4
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.sum_exists_of_abs_lem ch).WittSubspaceNs36 (d.mvpolyPolyCoeffDef ch e) (· ≠ 0)

def WittSubspaceNs728 : Prop := IsCoreArithmeticLePred296 → IsSumLePred28 (artinGaloisDef_40 0 1) → ArtinGaloisNs58 → IsFinPlacePropPred4
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.sum_exists_of_abs_lem ch).IsWittSubspaceEqPred6 (d.mvpolyPolyCoeffDef ch e) (ht · ≤ artinGaloisDef_40 0 2 g * d.J)

def PolynomialRingsNs830 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : WittSubspaceFactorsNs F s r) (k θ g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : WittSubspaceStruct172 s r φ), IsFinPlaceMatrixPropPred d k θ g 𝓛 c V A S →
  IsFinPlaceDetNeZeroPred d g ch → ∀ e i, primePrimeDef (fun i => subst c (𝓛.ρ i)) (d.mvpolyPolyCoeffDef ch e) i = 0

def IsInfPlaceLePred : Prop := MatrixStruct32 → ArtinGaloisNs58 → IsFinPlacePropPred4
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.sum_exists_of_abs_lem ch).wittSubspaceDef_20 (d.mvpolyPolyCoeffDef ch e) j (d.finPlaceInfPlaceDef ch w) i) ≤ 1

def WittSubspaceNs314 : Prop := MatrixStruct32 → ArtinGaloisNs58 → IsFinPlacePropPred4
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.sum_exists_of_abs_lem ch).wittSubspaceDef_20 (d.mvpolyPolyCoeffDef ch e) j (d.finPlaceDef_4 ch w) i) ≤ 1

def IsFinrankLogSumLePred : Prop := MatrixStruct32 → ArtinGaloisNs58 → IsFinPlacePropPred4
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), logSumFinPlaceDef d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logDef_26 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * finrankLogDef_14 F)) ≤ d.wittSubspaceDef_534 ch j

def IsLogSumLePred6 : Prop := IsFinPlacePropPred4 fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logDef_26 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * finrankLogDef_14 F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.defect j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.power_2 j * d.logDef_26

def WittSubspaceNs604 : Prop := MatrixStruct32 → ArtinGaloisNs58 → IsFinrankLogSumLePred → IsLogSumLePred6 → WittSubspaceNs464 →
  IsFinPlacePropPred4 fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ infPlaceFinPlaceDef_2 ((d.mvpolyPolyCoeffDef ch e).β (some j)) (d.finPlaceInfPlaceDef ch) (d.finPlaceDef_4 ch)

def IsFinrankLePred72 : Prop := InfPlaceFinPlaceFinrankStruct → IsFinPlacePropPred4 fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ infPlaceFinPlaceDef_2 ((d.mvpolyPolyCoeffDef ch e).β none) (d.finPlaceInfPlaceDef ch) (d.finPlaceDef_4 ch)

def ArtinGaloisBoundsNs : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (artinGaloisDef_40 0 2 g : ℝ) * (height_2 c + finrankLogDef_14 F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end Arithmetic2.FixedDegree
