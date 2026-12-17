module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureZmodDist67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs1686
variable (w : AuxNs1686)

def zmodNnrealDef_18 (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : aux_sym_1797 → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).aux_decl_62 ((w.digits P).aux_sym_2265 γ e)

def zmodDistNnrealDef_3 (ω : AuxNs26) (f : ℝ → ℝ≥0) {q : ℕ} (X : aux_sym_1797 → ZMod q) (y : w.A.M.F) (δ τ ε : ℝ) : Prop :=
  ω.AuxNs6603 ε fun P => ∀ e : aux_sym_1797 → ZMod (P : ℕ), AuxNs2068 τ e (aux_sym_1850 X) → dist (w.A.auxDef_6224 P y) (w.zmodNnrealDef_18 P f e) ≤ δ

def AuxNs1308 (ω : AuxNs26) (f : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (R B δ τ ε : ℝ) : Prop :=
  ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X → ∃ y, IsRat w.d y R B ∧ w.zmodDistNnrealDef_3 ω f X y δ τ ε

end AuxNs1686

def nnrealDef_129 (k : ℕ) (f : ℝ → ℝ≥0) : Prop := ∀ μ : ℝ, f μ = 0 ∨ (2 * μ / k ≤ (f μ : ℝ) ∧ (f μ : ℝ) ≤ μ)

def aux_sym_1769 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => if f μ = 0 then 0 else Real.toNNReal μ / k


def nnreal_aux_2 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => max (f μ - Real.toNNReal μ / k) (f μ / 2)

def logDef_142 : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686) (ω : AuxNs26) (S G L l : ℝ) (Y q : ℕ) [NeZero q],
    AuxNs6363 ω S G → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → ω.AuxNs381 (l ^ c) (Real.exp L) →
    ω.AuxNs397 Y (S ^ c)⁻¹ → 100 * L ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G → l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y →
    AuxNs2627 ω S 1 (fun _ : Unit => q) → Real.log q ≤ L →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 U) (fun _ => q) (l * L ^ c) (200 / S)

end aux_sym_9833
