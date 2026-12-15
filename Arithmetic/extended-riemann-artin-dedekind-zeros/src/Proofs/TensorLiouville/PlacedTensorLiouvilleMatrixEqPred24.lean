module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart68
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1206Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

def IsMatrixEqPred24 (f : MatrixStruct66 CombinatoricsGraphNs16) : Prop :=
  ∀ {m : ℕ} (c : ConvexMeasureNs2000 m) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) (β : κ → ℝ), IsMatrixMatrixExistsPred18 v → (∀ i j, (x i j).ConvexMeasureNs1992 (c.I j)) →
    f ⟨v, fun i => c.pow (x i), β⟩ = f ⟨v, fun i => ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)), β⟩

structure Full extends ConvexMeasureNs1644 where
  normal : ∀ x x' : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 → x'.CombinatoricsGraphNs34 → ∃ p q r, ∀ a b,
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((F x).step a ⊓ (F x').step b) = IsAbsLePred114 p q r a b
  val_fld_6130 : IsMatrixEqPred24 J
  prime_fld_2 : ∀ ℓ, ℓ.Prime → IsMatrixEqPred24 (Δ ℓ)

namespace ConvexMeasureNs1644
variable (P : ConvexMeasureNs1644) (W : ℕ → ConvexMeasureNs1854) (𝒰 : Ultrafilter ℕ)
def ConvexMeasureNs2198 (J : MatrixStruct66 CombinatoricsGraphNs16) (Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ), s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 →
    Tendsto (fun i => P.J (s.convexMeasureDef_724 (W i).MatrixLinearNs98)) 𝒰 (𝓝 (J s)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → Tendsto (fun i => P.Δ ℓ (s.convexMeasureDef_724 (W i).MatrixLinearNs98)) 𝒰 (𝓝 (Δ ℓ s))
end ConvexMeasureNs1644

end PlacedTensorLiouville
