module
public import Proofs.Polynomial.PolyLogCoeff

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame.aux_sym_141
open Polynomial NumberField Module aux_sym_5167.AuxNs4620.Frame

def numberFieldPlacePolyDef_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), polyCoeffDef_12 g ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (polyISupDef w.1 g)).Finite ∧
    (g.natDegree.factorial : ℝ) * numberFieldPolyDef_25 g =
      ∑ v : InfinitePlace F, v.mult * Real.log (polyISupDef v.1 g) + ∑ᶠ w : FinitePlace F, Real.log (polyISupDef w.1 g)

def numberFieldPlaceLogDef_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (w x)).Finite ∧
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def numberFieldPlaceFinrankDef_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 1 ≤ n →
  (Function.support fun w : FinitePlace F => Real.log (max 1 (w (n : F)⁻¹))).Finite ∧
    ∑ᶠ w : FinitePlace F, Real.log (max 1 (w (n : F)⁻¹)) = finrank ℚ F * Real.log n

def numberFieldPlaceLogDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Finite ι] (x : ι → F),
  (∀ i, x i ≠ 0) → ∀ q : FinitePlace F → ι, (Function.support fun w : FinitePlace F => Real.log (w (x (q w)))).Finite

end aux_sym_5167.AuxNs4620.Frame.aux_sym_141
