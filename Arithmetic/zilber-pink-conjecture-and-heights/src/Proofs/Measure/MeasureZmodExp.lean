import Proofs.Measure.MeasurableMeasureZmodLe11
import Proofs.Measure.MeasurableMeasureTendsto3
import Proofs.Measure.MeasurableMeasureSubgroup3

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E
open aux_sym_4249 aux_sym_4249.AuxNs1028

abbrev auxDef_263 := aux_sym_1797 → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]

def aux_decl_3 (Z : σ → auxDef_263) : Measure (σ → ℤ) := aux_sym_7730.map fun ω α => Z α ω
def AuxNs6477 (Z : σ → auxDef_263) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ aux_sym_5955 (aux_decl_3 Z) (Measure.pi fun α => aux_decl_805 (z α)) ≤ π
def AuxNs302 (X : auxDef_263) (x π : ℝ) : Prop := Loc X ∧ aux_sym_5955 (aux_sym_7730.map X) (aux_decl_805 x) ≤ π
def aux_sym_10349 (Z Z' : σ → auxDef_263) (π : ℝ) : Prop := aux_sym_297 (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
def AuxNs451 (Z : σ → auxDef_263) (Q : σ → ℕ) (π : ℝ) : Prop :=
  aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => measureDef_15 (Q α : ℤ)) ≤ π
def auxDef_1178 (g : aux_sym_4202) (Z : σ → auxDef_263) : σ → auxDef_263 := fun α => aux_decl_574 g (Z α)
def aux_sym_6009 [DecidableEq σ] (Z : σ → auxDef_263) (α γ : σ) (β χ : ℤ) : σ → auxDef_263 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
def AuxNs1531 (V : τ → auxDef_263) (w : τ → ℝ) (I' : Finset aux_sym_247) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set aux_sym_247)) ∧ aux_decl_3 V = Measure.pi fun β => aux_decl_805 (w β)
def expDef_41 (x y : ℝ) (u : ℕ) : ℝ := 2 * (Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 / Real.exp x
def zmodDef_125 [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → auxDef_263) (E : σ → aux_sym_1797 → ZMod q) (p : ℝ) : Prop :=
  AuxNs2909 (fun ω α => E α ω) ∧ aux_sym_297 (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end aux_sym_5167.E
