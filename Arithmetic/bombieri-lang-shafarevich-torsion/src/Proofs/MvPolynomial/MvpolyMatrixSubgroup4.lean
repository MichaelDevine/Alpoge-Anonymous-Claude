import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule9
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def auxDef_4500 : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 12 R₀ ∧
  ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (aux_sym_953 (g + g) (Option d) e)) (Γ : Subgroup (aux_sym_5458 (g + g)))
  (ρ : Bool → Γ →* aux_sym_5458 g), 2 ≤ X → AuxNs32 X h → MvPolynomial.X none ∣ h → MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 h) S Γ → auxDef_7888 S → IsConnected S →
  aux_sym_788 S Γ ρ → (∀ γ ∈ Γ, AuxNs1940 4 γ.1 1) → subgroupFinsetCardDef X S Γ → expDef_74 c₀ X S →
  ∃ r y n β aux_sym_5201 T, MvpolySubgroupComplexStruct3 (mvpolyComplexDef_27 h) S Γ ρ X r y n β aux_sym_5201 T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : aux_decl_822 g ℤ) (K : ℕ) (κ : Fin n → aux_sym_5458 g),
      auxDef_4041 𝔥 (sym (auxDef_10143 false s.2.1)) → AuxNs244 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      aux_sym_270 (sym (auxDef_10143 false s.2.1)) (X ^ c) ∨ ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∀ i,
          ((∃ b, AuxNs6770 (fun u => auxDef_10143 false (β i u).1) b ∧ AuxNs6770 (fun u => auxDef_10143 true (β i u).1) (auxDef_2809 (κ i) b)) →
            auxDef_10143 true s.2.1 ≠ auxDef_2809 (κ i) (auxDef_10143 false s.2.1) → ∀ v' : aux_decl_822 g ℤ, aux_sym_907 K c fun γ : Γ =>
              aux_sym_4569 l (auxDef_6169 (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * auxDef_6169 (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → aux_sym_907 K c fun γ : Γ =>
            aux_sym_4569 l (aux_decl_677 ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * aux_decl_677 ((ρ false (γ * T i * γ⁻¹)).1 - 1)))

end aux_sym_9078.aux_sym_6091
