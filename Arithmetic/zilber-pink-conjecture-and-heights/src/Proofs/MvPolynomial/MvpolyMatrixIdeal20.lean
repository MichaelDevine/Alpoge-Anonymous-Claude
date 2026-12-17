import Mathlib
import Proofs.Matrix.MatrixDetLinIndep4
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def mvpolySubgroupComplexDef_6 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S → ∀ F F' : aux_sym_953 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def auxDef_2747 : Prop := auxDef_14008 → mvpolySubgroupComplexDef_6
def aux_sym_5369 : Prop := ∀ (m d : Type) [Fintype m] [Fintype d] (Z : Set (m → ℂ)) (i : d → m) (Q : AuxNs2290 d m),
  AuxNs5657 Z (fun z => z ∘ i) → (∀ z ∈ Z, ∀ j, aux_sym_7206 (Q.P j) (z ∘ i) (z j) = 0) →
    ∀ w, MvPolynomial.eval w Q.h ≠ 0 →
      ∃ z ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z), z ∘ i = w
def aux_sym_4354 : Prop := ∀ (m : Type) [Fintype m] (n : ℕ) (P : Ideal (MvPolynomial m ℂ)) (i : Fin n → m), P.IsPrime →
  AuxNs5657 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, AuxNs1017 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) →
    (∀ f, f ∉ P → ∃ R : MvPolynomial (Fin n) ℂ, R ≠ 0 ∧ ∀ z ∈ MvPolynomial.zeroLocus ℂ P,
      MvPolynomial.eval z f = 0 → MvPolynomial.eval (z ∘ i) R = 0) ∧
    ∀ q : Fin (n + 1) → MvPolynomial m ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ MvPolynomial.aeval q R ∈ P
def aux_sym_10335 : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : AuxNs2909 g m) (Q : AuxNs2290 d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, aux_sym_7206 (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (aux_sym_6643 : d → ℂ) (σ : (d → ℂ) → AuxNs473 g Empty), AnalyticAt ℂ σ aux_sym_6643 ∧
      ∀ᶠ w in 𝓝 aux_sym_6643, aux_sym_9970 U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def auxDef_2884 : Prop := mvpolyComplexEvalDef_10 → mvpolyComplexDistDef_2 → aux_sym_10335
def aux_sym_4995 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (aux_sym_953 g (Fin n) Empty)) (Γ : Subgroup (aux_sym_5458 g)), P.IsPrime →
    AuxNs5657 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, AuxNs1017 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → MvpolySubgroupComplexStruct6 h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def auxDef_7386 : Prop := mvpolyIdealComplexDef_48 → aux_sym_4354 → aux_sym_4995
def auxDef_3874 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 g m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ)
    (S : Set (aux_sym_953 g (Fin n) Empty)) (Γ : Subgroup (aux_sym_5458 g)), Γ ≤ U.Γ ∧ MvpolySubgroupComplexStruct6 h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def auxDef_8037 : Prop := complexFinsetDef_20 → mvpolyPolyComplexDef_3 → AuxNs335 → auxDef_11752 → auxDef_14008 → aux_sym_5369 → aux_sym_10335 → aux_sym_4995 → auxDef_3874
def aux_sym_3149 : Prop := ∀ (g M : ℕ) (c₀ : aux_sym_6119 g M) (T : Finset (aux_sym_6119 g M)), T.card = 4 ^ g →
  (∀ f : MvPolynomial (Option (aux_sym_6119 g M)) ℂ, ∃ F ∈ complexDef_327 M, ∀ v ∈ aux_sym_7103 g,
    (F (sym v) ≠ 0 ↔ v ∈ aux_sym_1797 M c₀ T ∧ MvPolynomial.eval (complexFinsetOptionDef M c₀ T v) f ≠ 0)) ∧
  ∀ F ∈ complexDef_327 M, ∃ f : MvPolynomial (Option (aux_sym_6119 g M)) ℂ, ∀ v ∈ aux_sym_1797 M c₀ T,
    (F (sym v) = 0 ↔ MvPolynomial.eval (complexFinsetOptionDef M c₀ T v) f = 0)
def aux_sym_6763 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ W : Set (aux_sym_3628 g), auxDef_14139 (complexDef_327 M) W →
  (∃ v ∈ aux_sym_1797 M c₀ T, sym v ∈ W) → ∃ P : Ideal (MvPolynomial (Option (aux_sym_6119 g M)) ℂ), P.IsPrime ∧
    MvPolynomial.zeroLocus ℂ P ⊆ complexFinsetOptionDef M c₀ T '' aux_sym_1797 M c₀ T ∧
    ∀ v ∈ aux_sym_1797 M c₀ T, (complexFinsetOptionDef M c₀ T v ∈ MvPolynomial.zeroLocus ℂ P ↔ sym v ∈ W)
def auxDef_7962 : Prop := aux_sym_2033 → aux_sym_3149 → aux_sym_6763
def auxDef_8082 : Prop := auxDef_1590 → aux_sym_2033 → complexAnalyticDef_5 → complexDef_634 → AuxNs358 → aux_sym_3149 → aux_sym_6763 → auxDef_3874 → mvpolySubgroupComplexDef_6 → auxDef_11167 → mvpolySubgroupComplexDef_18 → aux_sym_9078.aux_sym_122

theorem aux_lem_33079 (aux_sym_5190 : auxDef_1590) (fill : mvpolyIdealComplexDef_48) (aux_sym_4350 : aux_sym_2033) (aux_sym_4079 : complexAnalyticDef_5) (aux_sym_5948 : complexDef_634) (aux_sym_1112 : AuxNs358) (mon : auxDef_11167) (aux_sym_10867 : mvpolySubgroupComplexDef_18)
    (aux_sym_8021 : complexFinsetDef_20) (aux_sym_10609 : mvpolyPolyComplexDef_3) (c1 : AuxNs335) (aux_sym_2445 : mvpolyComplexDistDef_2) (aux_sym_7365 : mvpolyComplexEvalDef_10) (aux_sym_8034 : auxDef_11752) (aux_sym_6006 : auxDef_14008) (aux_sym_3404 : auxDef_2747) (f1 : aux_sym_5369)
    (f2 : aux_sym_4354) (aux_sym_2616 : auxDef_2884) (aux_sym_9157 : auxDef_7386) (h_step_53684 : auxDef_8037) (aux_sym_3991 : aux_sym_3149) (aux_sym_2362 : auxDef_7962) (aux_sym_6313 : auxDef_8082) : aux_sym_9078.aux_sym_122 :=
  aux_sym_6313 aux_sym_5190 aux_sym_4350 aux_sym_4079 aux_sym_5948 aux_sym_1112 aux_sym_3991 (aux_sym_2362 aux_sym_4350 aux_sym_3991) (h_step_53684 aux_sym_8021 aux_sym_10609 c1 aux_sym_8034 aux_sym_6006 f1 (aux_sym_2616 aux_sym_7365 aux_sym_2445) (aux_sym_9157 fill f2)) (aux_sym_3404 aux_sym_6006) mon aux_sym_10867
end aux_sym_9078.aux_sym_5475
