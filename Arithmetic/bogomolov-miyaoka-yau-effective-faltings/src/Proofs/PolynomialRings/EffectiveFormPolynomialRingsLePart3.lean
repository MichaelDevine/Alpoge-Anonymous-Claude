import Proofs.ArtinGalois.EffectiveFormCoreArithmeticNs156
import Proofs.ArtinGalois.Data2SumProdStruct

noncomputable section

namespace Arithmetic2.EffectiveForm

open MvPolynomial Module CoreArithmeticNs3662 DynamicalSetting Parshin
open Parshin.LinearRecurrenceNs8 (IsIntegralExistsPred)
open scoped Classical

def IsPolynomialRingsLePred14 : Prop := ∀ (σ : ArtinGaloisStruct462 →+* ℂ) (r m n N : ℕ) (y : ℕ → ArtinGaloisStruct462), CoreArithmeticNs1740 r y → MatrixLinearProductsNs r (σ ∘ y) (m + 1) n N →
  height_2 (fun i : Fin r => y (2 * i + 1)) ≤ height_2 (fun i : Fin r => y (2 * i)) +
    ht (fun i : Fin (2 * r) => y i) / (m + 1) + (N + 2).factorial

def HeightLe : Prop := ∀ (P : Type) [PolynomialRingsNs10 P] (I J : P → Type) [∀ π, Finite (I π)] [∀ π, Finite (J π)]
  (R : ∀ π, (I π ⊕ J π → ℂ) → Prop) (m : P → ℕ), FewOptimal I → FewOptimal J → IsPolynomialRingsEqPred78 (fun π => I π ⊕ J π) R → ArtinGaloisNs2378 m →
  ∃ C : P → ℝ, ArtinGaloisNs2378 C ∧ ∀ π, (∀ (L : Subfield ℂ) (τ : ℂ), CoreArithmeticValuesNs L τ → ∀ s ≠ 0, ∀ t ≠ 0, R π (Sum.elim s t) →
    artinGaloisDef_58 L τ t ≤ artinGaloisDef_58 L τ s) → ∀ (σ : ArtinGaloisStruct462 →+* ℂ), ∀ s ≠ 0, ∀ t ≠ 0, R π (σ ∘ Sum.elim s t) →
      height_2 t ≤ height_2 s + ht (Sum.elim s t) / (m π + 1) + C π

def AbelianHeightsNs158 : Prop := ∀ (κ : Type) [Finite κ] (p : MvPolynomial (Option κ) ℤ) (σ : ArtinGaloisStruct462 →+* ℂ) (a : κ → ArtinGaloisStruct462)
  (y : ArtinGaloisStruct462) (t : ℂ), aeval (fun o : Option κ => o.elim y a) p = 0 →
  aeval (fun o : Option κ => o.elim t (σ ∘ a)) p ≠ 0 → ht ![y] ≤ (linear_recurrence_exists_of_abs_lem p + 1) ^ 2 * (ht a + 1) ∧
    WittSubspaceNs2.FinPlaceStruct2 fun F _ _ _ => (∀ j, ArtinGaloisNs846 F (a j)) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ linear_recurrence_exists_of_abs_lem p ∧
      Polynomial.aeval y q = 0

def IsPolynomialRingsPropPred42 (p : ∀ (P : Type) [PolynomialRingsNs10 P] (V κ : P → Type) [∀ π, Finite (κ π)] (_ : ∀ π, κ π → V π),
    (∀ π, (V π → ℂ) → Prop) → Prop) : Prop := ∀ (P : Type) [PolynomialRingsNs10 P] (V κ : P → Type) [∀ π, Finite (κ π)]
  (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), FewOptimal κ → IsPolynomialRingsEqPred78 V R → (∀ π, CoreArithmeticNs198 (a π) (R π)) → p P V κ a R

def IsArtinGaloisEventuallyPred18 : Prop := IsPolynomialRingsPropPred42 fun P _ V _ _ a R => ∀ (I : P → Type) [∀ π, Finite (I π)] S, IsArtinGaloisEqPred1292 V I S →
  ∃ c : P → ℕ, ArtinGaloisNs2378 c ∧ ∀ π (σ : ArtinGaloisStruct462 →+* ℂ) (y : V π → ArtinGaloisStruct462) v, R π (σ ∘ y) →
    ht (S π ⟨ArtinGaloisStruct462, y, v⟩) ≤ c π * (ht (y ∘ a π) + 1) ∧ WittSubspaceNs2.FinPlaceStruct2 fun F _ _ _ => (∀ j, ArtinGaloisNs846 F (y (a π j))) → ∀ i,
      ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (show ArtinGaloisStruct462 from S π ⟨ArtinGaloisStruct462, y, v⟩ i) q = 0

def IsMvpolyPolyLogHeightExistsPred : Prop := IsPolynomialRingsPropPred42 fun P _ V _ _ a R => ∀ f, CombinatoricsGraphNs4 V f → ∃ C : P → ℝ, ArtinGaloisNs2378 C ∧
  ∀ π (σ : ArtinGaloisStruct462 →+* ℂ) (y : V π → ArtinGaloisStruct462), R π (σ ∘ y) → WittSubspaceNs2.FinPlaceStruct2 fun F _ _ _ => (∀ j, ArtinGaloisNs846 F (y (a π j))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C π * (ht (y ∘ a π) + 1)) ∧
      ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, IsNonarchimedean v → v M * f π ⟨ArtinGaloisStruct462, y, v⟩ ≤ 1

def HeightTransfer : Prop := IsPolynomialRingsPropPred42 fun P _ V _ _ a R => ∀ f (ε : P → ℝ), MatrixLinearRingNs2 V f → (ArtinGaloisNs2378 fun π => (ε π)⁻¹) →
  ∃ C : P → ℝ, ArtinGaloisNs2378 C ∧ ∀ π, 0 < ε π → (∀ (L : Subfield ℂ) (τ : ℂ), CoreArithmeticValuesNs L τ → ∀ x, R π x →
    0 ≤ integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L τ => f π ⟨ℂ, x, IsIntegralExistsPred b.1⟩) → ∀ (σ : ArtinGaloisStruct462 →+* ℂ) (y : V π → ArtinGaloisStruct462), R π (σ ∘ y) →
      WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ T : Ext E, (∀ v, ArtinGaloisNs846 E (y v)) → Data2.mvpolyPolyDef_48 T (fun v => f π ⟨ArtinGaloisStruct462, y, v⟩) ∧
        -(finrank ℚ E * (ε π * ht (y ∘ a π) + C π)) ≤ T.matrix_linear_eq_lem_60 fun v => f π ⟨ArtinGaloisStruct462, y, v⟩

def IsPolynomialRingsEqPred1190 : Prop := LinearRecurrenceNs8.IsWeightedHomogPrimeTotDegExistsPred → LinearRecurrenceNs8.Integral → ArtinGaloisStruct430 → IsArtinGaloisExistsPred592
def IsPolynomialRingsEqPred654 : Prop := WittSubspaceNs2.WittSubspaceNs188 → Data2.IsFinrankLePred → ArtinGaloisStruct430 → IsPolynomialRingsLePred14
def IsPolynomialRingsEqPred84 : Prop := WittSubspaceNs2.WittSubspaceNs188 → IsArtinGaloisExistsPred572 → ArtinGaloisStruct68 → ArtinGaloisStruct208 → IsArtinGaloisExistsPred2 → ArtinGaloisStruct430 → IsPolynomialRingsLePred14 → HeightLe
def AbelianHeightsNs174 : Prop := WittSubspaceNs2.WittSubspaceNs188 → Data2.IsFinrankLePred → AbelianHeightsNs158
def IsArtinGaloisEqPred154 : Prop := WittSubspaceNs2.WittSubspaceNs188 → Data2.CoreArithmeticNs202 → ArtinGaloisStruct68 → ArtinGaloisStruct208 → ArtinGaloisNs14 → AbelianHeightsNs158 → IsArtinGaloisEventuallyPred18
def PolynomialRingsNs836 : Prop := WittSubspaceNs2.WittSubspaceNs188 → LinearRecurrenceNs8.IsPolyFinrankLogExistsPred → ArtinGaloisStruct668 → IsArtinGaloisEventuallyPred18 → IsMvpolyPolyLogHeightExistsPred
def IsCoreArithmeticEqPred906 : Prop := DegStruct10 → WittSubspaceNs2.WittSubspaceNs188 → Data2.IsFinrankLePred → ArtinGaloisStruct68 → ArtinGaloisStruct208 → ArtinGaloisStruct668 → HeightLe →
  IsArtinGaloisEventuallyPred18 → HeightTransfer

end Arithmetic2.EffectiveForm
