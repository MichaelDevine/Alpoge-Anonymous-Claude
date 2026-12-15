module
public import Proofs.CoreArithmetic.Local2Deriv52

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.Local2
open Polynomial NumberField Module Arithmetic2.AbelianHeightsRootsNs.Frame

def InfPlaceFinPlaceLogStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), coeffNatDegDef g ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (coreArithmeticDef_2160 w.1 g)).Finite ∧
    (g.natDegree.factorial : ℝ) * logHeightNatDegDef g =
      ∑ v : InfinitePlace F, v.mult * Real.log (coreArithmeticDef_2160 v.1 g) + ∑ᶠ w : FinitePlace F, Real.log (coreArithmeticDef_2160 w.1 g)

def InfPlaceFinPlaceLogStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (w x)).Finite ∧
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def FinPlaceFinrankLogStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 1 ≤ n →
  (Function.support fun w : FinitePlace F => Real.log (max 1 (w (n : F)⁻¹))).Finite ∧
    ∑ᶠ w : FinitePlace F, Real.log (max 1 (w (n : F)⁻¹)) = finrank ℚ F * Real.log n

def FinPlaceLogSuppStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Finite ι] (x : ι → F),
  (∀ i, x i ≠ 0) → ∀ q : FinitePlace F → ι, (Function.support fun w : FinitePlace F => Real.log (w (x (q w)))).Finite

end Arithmetic2.AbelianHeightsRootsNs.Frame.Local2
