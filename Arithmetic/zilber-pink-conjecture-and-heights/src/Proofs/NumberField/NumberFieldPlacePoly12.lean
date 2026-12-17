module
public import Proofs.NumberField.NumberFieldPolyMatrix2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame.AuxNs1028
open Polynomial NumberField Height Module aux_sym_5167.AuxNs4620.Frame

def numberFieldPlacePolyDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), polyCoeffDef_12 g ≠ 0 →
  numberFieldPolyDef_25 g = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (polyCoeffISupDef v.1 g) +
    ∑ᶠ w : FinitePlace F, Real.log (polyCoeffISupDef w.1 g)

def polyEvalDef_32 : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (g : K[X]) (r r' : K),
  g.Monic → 2 ≤ g.natDegree → g.eval r = 0 → g.eval r' = 0 →
    w (r - r') ≤ 4 * polyCoeffISupDef w g ∧ (IsNonarchimedean w → w (r - r') ≤ polyCoeffISupDef w g)

def numberFieldFinrankLogDef_24 : Prop := ∀ (L : Type) [Field L] [NumberField L] (g : L[X]) (r₁ r₂ r₃ : L), g.Monic →
  2 ≤ g.natDegree → g.eval r₁ = 0 → g.eval r₂ = 0 → g.eval r₃ = 0 → r₃ ≠ r₂ →
    logHeight₁ ((r₁ - r₂) / (r₃ - r₂)) ≤ numberFieldPolyDef_25 g + finrank ℚ L * Real.log 4

def auxDef_8547 : Prop := numberFieldPlacePolyDef → polyEvalDef_32 → numberFieldFinrankLogDef_24

def AuxNs3958 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (φ : InfinitePlace F → ℝ), ∑ w : InfinitePlace L, (w.mult : ℝ) * φ (w.comap (algebraMap F L)) =
    finrank F L * ∑ v : InfinitePlace F, (v.mult : ℝ) * φ v

def numberFieldPlaceFinrankDef_79 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), x ≠ 0 →
    ∑ᶠ w : FinitePlace L, Real.log (⨆ i, w (algebraMap F L (x i))) =
      finrank F L * ∑ᶠ v : FinitePlace F, Real.log (⨆ i, v (x i))

def numberFieldFinrankAlgHomDef_16 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), logHeight (fun i => algebraMap F L (x i)) = finrank F L * logHeight x

def AuxNs5386 : Prop := AuxNs3958 → numberFieldPlaceFinrankDef_79 → numberFieldFinrankAlgHomDef_16

def numberFieldPolyFinrankDef_26 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
  (∀ g : F[X], numberFieldPolyDef_25 (g.map (algebraMap F L)) = finrank F L * numberFieldPolyDef_25 g) ∧
    ∀ (f : F[X]) (t : F), aux_decl_633 (f.map (algebraMap F L)) (algebraMap F L t) = finrank F L * aux_decl_633 f t

def auxDef_2586 : Prop := numberFieldFinrankAlgHomDef_16 → numberFieldPolyFinrankDef_26

end aux_sym_5167.AuxNs4620.Frame.AuxNs1028
