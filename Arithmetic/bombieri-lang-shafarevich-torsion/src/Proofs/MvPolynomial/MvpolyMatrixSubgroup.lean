import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyPolyMatrix
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def auxDef_8332 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ aux_sym_3620.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ aux_sym_5808 g, (∀ (γ : aux_sym_5458 g) x, aux_decl_70 (aux_sym_47 γ.1 τ) (aux_sym_2041 ℝ γ *ᵥ x) = aux_decl_70 τ x) ∧
  (∀ B, 1 ≤ B → aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ aux_sym_5808 g,
    (∀ (B μ : ℝ) (A : AuxNs196 g ℝ), 0 ≤ μ → aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 B (aux_sym_822 τ') → (∀ x, aux_decl_70 τ' (A *ᵥ x) ≤ μ ^ 2 * aux_decl_70 τ x) →
      aux_sym_5701 (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : aux_sym_5458 g, Eqv κ (aux_sym_47 γ.1 τ) (aux_sym_47 γ.1 τ')) ∧
      (∀ B, aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 (κ * B) (aux_sym_822 τ')) ∧
      ∀ (B : ℝ) (γ : aux_sym_5458 g), τ' = aux_sym_47 γ.1 τ → aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 (C * B * κ) γ.1 ∧ aux_sym_5701 (C * B * κ) (γ⁻¹).1
def mvpolyComplexDistDef_8 : Prop := ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 0 R₀ ∧
  ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → AuxNs32 X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := aux_sym_7026 r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ AuxNs14, eval (aux_sym_7026 r y u) (mvpolyComplexDef_27 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → AuxNs6603 (mvpolyComplexDef_27 h) b o') ∧ eval o D ≠ 0 ∧ (aux_sym_1389 (mvpolyComplexDef_27 h) b o).Finite ∧
    (aux_sym_1389 (mvpolyComplexDef_27 h) b o).Nonempty ∧ ((aux_sym_1389 (mvpolyComplexDef_27 h) b o).ncard : ℝ) ≤ X ∧ complexNormDef_29 (aux_sym_1389 (mvpolyComplexDef_27 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → complexExpDef_3 (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def mvpolySubgroupExpDef_2 : Prop := ∀ (g c₀ : ℕ), ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 4 R₀ ∧
  ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (aux_sym_953 (g + g) (Option d) e)) (Γ : Subgroup (aux_sym_5458 (g + g)))
  (ρ : Bool → Γ →* aux_sym_5458 g), 2 ≤ X → AuxNs32 X h → MvPolynomial.X none ∣ h → MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 h) S Γ → auxDef_7888 S → IsConnected S →
  aux_sym_788 S Γ ρ → (∀ γ ∈ Γ, AuxNs1940 4 γ.1 1) → subgroupFinsetCardDef X S Γ → expDef_74 c₀ X S →
  ∃ r y n β aux_sym_5201 T A a τ₀, MvpolySubgroupComplexStruct3 (mvpolyComplexDef_27 h) S Γ ρ X r y n β aux_sym_5201 T ∧ AuxStruct77 c₀ ρ (aux_sym_9687 S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : aux_sym_5458 g, aux_sym_5701 (Real.exp (X ^ c)) (aux_sym_822 (aux_sym_47 α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (aux_sym_47 (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, AuxNs6770 (fun u => auxDef_10143 j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)

end aux_sym_9078.aux_sym_6091
