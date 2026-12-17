import Proofs.Valuation.ValuationMvpolyMatrix8
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix AuxStruct54 K
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_5458 auxDef_8790 AuxStruct121)
variable {D : AuxStruct54} {C : D.AuxNs171} {p M M' d d' : ℕ} {y y' y'' z z' : aux_sym_3583 D.n ℝ} {α β : aux_sym_5046 D.n ℚ} {γ γ' : aux_sym_5527 D.n}
  {a a' a'' b k k' η : aux_sym_5046 D.n (aux_sym_1633 p)}
def subringComplexDef_3 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 8)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ d α, aux_sym_10430 D D d α → aux_sym_4055 p α ∈ aux_sym_8795 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.aux_sym_7508 x y E →
  ∃ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), E * aux_decl_38 α = g * E
section
variable {v : AuxNs6498.aux_sym_360 p}
variable [Fact p.Prime] {s : AuxNs6498.AuxNs38} {c : AuxStruct121 v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
end
variable [Fact p.Prime] (e : aux_sym_6649 D C p)
variable {e}
variable (h3 : 3 < p)
include h3
end aux_sym_6671.aux_sym_4504.A
