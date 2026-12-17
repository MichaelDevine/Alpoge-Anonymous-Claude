import Proofs.MvPolynomial.MvpolyPolyMatrix
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)

section
variable {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure SubgroupComplexNormStruct2 (S : Set (aux_sym_953 G d e)) (Γ : Subgroup (aux_sym_5458 G)) (f : complexDef_360 G → complexDef_360 G') (π : Γ →* aux_sym_5458 G') (R : ℝ) : Prop where
  aux_sym_5420 : AnalyticOnNhd ℂ f Set.univ
  mem : ∀ p ∈ S, ‖p.1‖ ≤ R → f p.2.1 ∈ aux_sym_7103 G'
  aux_sym_2144 : ∀ γ : Γ, ∀ p ∈ S, f (auxDef_2809 γ.1 p.2.1) = auxDef_2809 (π γ) (f p.2.1)
structure MvpolySubgroupComplexStruct5 (h : MvPolynomial (Option d) ℂ) (S : Set (aux_sym_953 G (Option d) e)) (Γ : Subgroup (aux_sym_5458 G)) (X s : ℝ)
    (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → AuxNs473 G e) (aux_sym_5201 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ AuxNs14, eval (aux_sym_7026 s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  aux_sym_1028 : ∀ i, AuxNs364 S s y (β i)
  all : ∀ β', AuxNs364 S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ AuxNs14, β' u = aux_sym_5466 γ (β i u)
  aux_sym_7575 : ∀ u ∈ AuxNs14, ∀ q, (aux_sym_7026 s y u, q) ∈ S → ∃ β', AuxNs364 S s y β' ∧ β' u = q
  aux_sym_5201 : ∀ i, 0 < aux_sym_5201 i ∧ (aux_sym_5201 i : ℝ) ≤ X ∧ ∀ u ∈ AuxNs14, β i (u + aux_sym_5201 i) = aux_sym_5466 (T i).1 (β i u)
end
def mvpolySubgroupSubmonoidDef : Prop := ∃ c : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (aux_sym_953 G (Option d) e)) (Γ : Subgroup (aux_sym_5458 G)) (f : complexDef_360 G → complexDef_360 G') (π : Γ →* aux_sym_5458 G'), 2 ≤ X → AuxNs32 X h →
  MvPolynomial.X none ∣ h → MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 h) S Γ → IsConnected S → subgroupFinsetCardDef X S Γ → SubgroupComplexNormStruct2 S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β aux_sym_5201 T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → AuxNs473 G e) (a : aux_sym_10005 G') (k : ℕ),
    MvpolySubgroupComplexStruct5 (mvpolyComplexDef_27 h) S Γ X s y n β aux_sym_5201 T ∧ (∀ u ∈ AuxNs14, ‖aux_sym_7026 s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.aux_decl_7 ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → complexExpDef_3 (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, AuxNs1675 AuxStruct17 k a (a.map (auxDef_2809 (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : complexDef_360 G' → complexDef_360 G''), AnalyticOnNhd ℂ F (aux_sym_7103 G') → Set.MapsTo F (aux_sym_7103 G') (aux_sym_7103 G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end aux_sym_2832.aux_sym_7288
