import Proofs.General.AuxDefs62
import Proofs.NumberField.NumberFieldMvpolyMatrix127

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix aux_sym_6671 AuxNs6218
open aux_sym_9078.F (aux_sym_4243)
def auxDef_11374 : Prop := auxDef_8165 fun _ r B => ∀ P (c : ℝ), 0 < c → ∃ (c' : ℝ) (F : Set (aux_sym_5527 B.E.n × B.D.AuxNs3719)), 0 < c' ∧ F.Finite ∧
  ∀ x : B.P r, aux_sym_2832.auxDef_12497 c x.1 → B.D.aux_sym_22 P c x.2 → ∃ p ∈ F, aux_sym_22 p.1 p.2 c' x
def auxDef_5763 : Prop := aux_sym_2902.auxDef_5044 fun D D' E e => ∀ P P' (c : ℝ), 0 < c → ∃ (Q : aux_sym_5527 E.n) (c' : ℝ), 0 < c' ∧
  ∀ y y', D.aux_sym_22 P c y → D'.aux_sym_22 P' c y' → E.aux_sym_22 Q c' (aux_sym_2902.aux_sym_297 e y y')
def complexDef_42 : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => 3 ∣ M → ∀ L M', 0 < L → M ∣ L → 0 < M' → M ∣ M' → ∀ r (B : AuxNs6218 g) (κ κ' : Type) [Fintype κ] [Fintype κ']
  (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) (θ' : aux_sym_3583 B.D.n ℝ → κ' → ℂ) 𝒯 h_step_53088, B.D.Base M θ 𝒯 → B.D.Base M' θ' h_step_53088 → ∀ W,
    aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) W ↔ aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co L) θ')) W ∧ aux_sym_1032 M W = W
def auxDef_8867 : Prop := AuxNs1431 fun _ D μ₀ => ∀ Γ W, AuxNs326 D μ₀ Γ → (aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) W ↔
  aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D.aux_decl_417 μ₀ Γ) W ∧ aux_sym_2832.aux_decl_443 (Eqv D Γ) W = W)
def auxDef_7881 : Prop := ∀ (D : AuxStruct54) y, ∀ γ ∈ D.aux_sym_5807 3, (∀ (n : ℕ) (x : Fin n → aux_sym_5046 D.n ℤ) V, D.AuxNs458 V y → aux_sym_4730.Stab (aux_sym_4730.aux_sym_4596 y y) (Set.range x) →
    (∀ a ∈ D.pp y, a ∈ aux_sym_4713 V ↔ ∀ z : aux_sym_5046 D.n ℝ, (∀ i, Commute (aux_sym_4730.aux_sym_7674 (x i)) z) → aux_sym_4730.aux_sym_4596 a a z = 0) →
    (∀ i, aux_sym_4730.aux_sym_7674 (γ.1 * x i * (γ⁻¹).1) ∈ aux_sym_4730.submoduleDef_133 (Set.range x)) → V.map (aux_sym_5088 γ).mulVecLin = V) ∧
  ∀ v w, sumDef_94 D y v w → sumDef_94 D (aux_sym_47 γ y) (γ.1 * v * (γ⁻¹).1) (γ.1 * w * (γ⁻¹).1)
end AuxNs1671
