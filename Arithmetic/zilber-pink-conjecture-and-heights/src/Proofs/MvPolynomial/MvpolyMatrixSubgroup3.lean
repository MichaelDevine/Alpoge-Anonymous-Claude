import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyMatrixSubgroup6
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def auxDef_4554 : Prop := ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → ∃ C : ℕ, C ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → complexNormDef_29 P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ aux_sym_8070 P ρ → C * Y ^ 2 ≤ k → AuxNs1675 (AuxNs1120 P) k t 0
def mvpolySubgroupSubmonoidDef_5 : Prop := ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → ∃ C : ℕ, C ≤ aux_sym_3620.E 2 R₀ ∧
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)) (b o : d → ℂ) (ρ Y : ℝ), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → (aux_sym_1389 h b o).Finite →
  (aux_sym_1389 h b o).Nonempty → complexNormDef_29 (aux_sym_1389 h b o) ρ → 1 ≤ Y → ((aux_sym_1389 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  subgroupFinsetCardDef Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (aux_sym_7136 S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : aux_sym_10005 g) (k : ℕ), a.aux_decl_7 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | AuxNs1675 AuxStruct17 k a (a.map (auxDef_2809 γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', AuxNs1675 AuxStruct17 k a a' ∧ a'.β a'.c = auxDef_2809 γ q.1

end aux_sym_9078.aux_sym_6091
