module
public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureFilterDist28

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def auxDef_258 (sc : AuxStruct286) (τ' : ℝ) (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F) (e : ℝ) : Prop :=
  ∀ X : aux_sym_1797 → ∀ α, ZMod (q α), AuxNs2909 X → sc.ω.AuxNs6603 e fun P =>
    ∀ E : aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
      (∀ α, aux_sym_297 (fun o => E o α ≠ aux_sym_4713 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.auxDef_6224 P (y.Y X)) ((w.core P).aux_decl_62 (yp P E)) ≤ e

def nnrealFinsetIndicatorDef_6 (g : aux_sym_6503) (f : ℕ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then (g.aux_sym_2084 i).indicator 1 μ else 0

def nnrealFinsetIndicatorDef_3 (g : aux_sym_6503) (f : ℕ → ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then
    (((5 * r + (r - (l + j)) - (l + j + 1 - f i) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)) • (g.aux_sym_2084 i).indicator 1 μ
    else 0

def nnrealFinsetIndicatorDef_2 (g : aux_sym_6503) (U : Finset ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ U.filter (· < g.K), ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) • (g.aux_sym_2084 i).indicator 1 μ

end aux_sym_10207.aux_sym_142
