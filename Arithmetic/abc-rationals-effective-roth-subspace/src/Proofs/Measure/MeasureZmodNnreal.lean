import Proofs.Measure.MeasurableMeasureZmodLe
import Proofs.Measure.MeasurableMeasureEventually
import Proofs.Measure.MeasurableMeasureSubgroup
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028

abbrev auxDef_3536 := aux_sym_1797 → ℤ

variable {σ τ : Type} [Fintype σ] [Fintype τ]

def measureDef_5 (Z : σ → auxDef_3536) : Measure (σ → ℤ) := aux_sym_7730.map fun ω α => Z α ω

def measureDef_6 (Z : σ → auxDef_3536) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ aux_sym_5955 (measureDef_5 Z) (Measure.pi fun α => aux_decl_805 (z α)) ≤ π

def aux_decl_627 (X : auxDef_3536) (x π : ℝ) : Prop := Loc X ∧ aux_sym_5955 (aux_sym_7730.map X) (aux_decl_805 x) ≤ π

def auxDef_8549 (Z Z' : σ → auxDef_3536) (π : ℝ) : Prop :=
  aux_sym_297 (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π

def measureDef_4 (Z : σ → auxDef_3536) (Q : σ → ℕ) (π : ℝ) : Prop :=
  aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => measureDef_15 (Q α : ℤ)) ≤ π

def auxDef_14037 (g : aux_sym_4202) (Z : σ → auxDef_3536) : σ → auxDef_3536 := fun α => aux_decl_574 g (Z α)

def auxDef_9074 [DecidableEq σ] (Z : σ → auxDef_3536) (α γ : σ) (β χ : ℤ) : σ → auxDef_3536 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω

def measureFinsetDef (V : τ → auxDef_3536) (w : τ → ℝ) (I' : Finset aux_sym_247) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set aux_sym_247)) ∧ measureDef_5 V = Measure.pi fun β => aux_decl_805 (w β)

def AuxNs2068 [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → auxDef_3536) (E : σ → aux_sym_1797 → ZMod q) (p : ℝ) :
    Prop :=
  AuxNs2909 (fun ω α => E α ω) ∧ aux_sym_297 (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end aux_sym_4781
