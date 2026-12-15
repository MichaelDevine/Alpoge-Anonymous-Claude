import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs
import Proofs.WittSubspace.PointBoundsMvpolyPolyInf

noncomputable section

open NumberField Module

namespace SmoothHypersurfaces.EffectiveForm

def IsAbelianHeightsNeZeroPred94 : Prop := ∀ (b c m p N : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (y : ι → K) (τ : Fin p → K)
  (u : Fin c → Fin p → K) (J ξ : Fin c → K) (f : K), c ≤ b → m ≤ b → 0 < N → f ≠ 0 → (∀ a, τ a ≠ 0) →
  (∀ j, ξ j ≠ 0 ∧ J j ≠ 0 ∧ ∀ i, u j i ≠ 0) →
  CoreArithmeticNs1474 b (fun _ : Unit => (0 : K)) (fun j (i : Option (Fin p)) => J j ^ m / f / i.elim 1 τ) (fun _ _ => 0) →
  CoreArithmeticNs1474 b y (fun j => matrix_linear_mem_of_mvpoly_poly_lem_134 ((J j * ξ j) ^ m / f) τ (u j) (ξ j)) (fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹) →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) → ∃ a a',
    Height.logHeight (mvpoly_poly_eq_lem τ) ≤ m * Arithmetic2.V.infPlaceFinPlaceDef_4 J u a a' + finrank ℚ K * (b + 3) ^ 3 * (1 + Real.log N)

structure AbelianHeightsStruct66 : Prop where
  WittSubspaceNs250 : CardStruct32 → IsAbelianHeightsNeZeroPred94
  AbelianHeightsNs538 : IsComputableEqPred14 → MvpolyPolyCardStruct76 → AbelianHeightsNs158 → IsAbelianHeightsNeZeroPred94 → Arithmetic2.PointBounds.IsWittSubspaceEqPred1382 → IsLogHeightDiscrFinrankExistsPred8

end SmoothHypersurfaces.EffectiveForm
