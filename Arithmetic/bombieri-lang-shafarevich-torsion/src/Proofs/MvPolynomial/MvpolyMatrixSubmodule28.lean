import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def aux_decl_4 {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* aux_sym_5458 g) : Subalgebra ℚ (Γ → ℚ) :=
  Algebra.adjoin ℚ (Set.range fun (x : aux_sym_8611 g × aux_sym_8611 g) γ => ((π γ).1 x.1 x.2 : ℚ))
def AuxNs4953 {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* aux_sym_5458 g) : Prop := ∀ 𝓕 : Set (Γ → ℚ), 𝓕.Finite → 𝓕 ⊆ aux_decl_4 π →
  ∃ (s : Finset Γ) (t : Γ → ℚ), ∑ δ ∈ s, t δ = 1 ∧ ∀ f ∈ 𝓕, ∀ γ, ∑ δ ∈ s, t δ * f (γ * δ) = ∑ δ ∈ s, t δ * f δ
def finsetSumDef_98 {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* aux_sym_5458 g) (R : Type) [Field R] (a : AuxNs196 g R) : Prop :=
  ∃ (s : Finset Γ) (t : Γ → R), a = ∑ γ ∈ s, t γ • (aux_sym_2041 R (π γ) - 1) ∧
    ∀ b : AuxNs196 g R, a * b - b * a = ∑ γ ∈ s, t γ • (auxDef_13176 R (π γ) b - b)
def aux_sym_774 {g : ℕ} (v : complexDef_360 g) : AuxNs196 g ℝ := -(Matrix.J (Fin g) ℝ * aux_sym_10930 v)
def aux_sym_3459 {p : Type} (A : Matrix p p ℤ) : Matrix p p ℝ := A.map (Int.cast : ℤ → ℝ)

def aux_sym_10866 : Prop := ∀ g : ℕ, (∃ R : MvpolyMatrixLinearMapStruct g (aux_sym_8611 g), (∀ γ, R.ρ γ = γ.1) ∧ (∀ a, R.aux_sym_9310 a = a) ∧ ∀ v, mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v) = aux_sym_774 v) ∧
  ∃ R : MvpolyMatrixLinearMapStruct g Unit, (∀ γ, R.ρ γ = 1) ∧ ∀ a, R.aux_sym_9310 a = 0
def auxDef_12559 : Prop := aux_sym_4540 → aux_sym_6704 → aux_sym_8014 → aux_sym_5891 → aux_sym_10866
def aux_sym_6091 : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] (R : MvpolyMatrixLinearMapStruct g p),
  (∀ R' : MvpolyMatrixLinearMapStruct g q, (∃ Z : MvpolyMatrixLinearMapStruct g (p ⊕ q), (∀ γ, Z.ρ γ = fromBlocks (R.ρ γ) 0 0 (R'.ρ γ)) ∧
      ∀ a, Z.aux_sym_9310 a = fromBlocks (R.aux_sym_9310 a) 0 0 (R'.aux_sym_9310 a)) ∧
    ∃ Z : MvpolyMatrixLinearMapStruct g (p × q), ∀ γ, Z.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R'.ρ γ)) ∧
  ∃ Z : MvpolyMatrixLinearMapStruct g (p × q), (∀ γ, Z.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧ (∀ a, Z.aux_sym_9310 a = blockDiagonal fun _ => R.aux_sym_9310 a) ∧
    ∀ A, mvpolyMatrixDef_2 Z.Hp A = blockDiagonal fun _ => mvpolyMatrixDef_2 R.Hp A
def auxDef_3133 : Prop := aux_sym_8014 → aux_sym_6091
def auxDef_380 : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* aux_sym_5458 g) (𝓕 : Set (Γ → ℚ)), 𝓕.Finite → 𝓕 ⊆ aux_decl_4 π →
  ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : MvpolyMatrixLinearMapStruct g p), ∀ f ∈ 𝓕, ∃ a : p → p → ℚ,
    ∀ γ, f γ = ∑ i, ∑ j, a i j * (R.ρ (π γ) i j : ℚ)
def auxDef_13321 : Prop := aux_sym_10866 → aux_sym_6091 → auxDef_380
def aux_sym_10454 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S → ∀ φ : aux_sym_953 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → aux_sym_953 G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def auxDef_2349 : Prop := auxDef_14008 → aux_sym_10454
def aux_sym_8373 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → ∀ (g : ℕ) (X : AuxStruct325 S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : MvpolyMatrixLinearMapStruct g p) (K : Submodule ℚ (p → ℚ)),
    (∀ γ : Γ, ∀ x ∈ K, (R.ρ (X.π γ)).map (Int.cast : ℤ → ℚ) *ᵥ x ∈ K) → ∃ P : Matrix p p ℝ, P * P = P ∧
      (∀ y, P *ᵥ y = y ↔ y ∈ Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ)))) ∧
      (∀ q ∈ S, (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (X.pr q.2.1)) * P).IsSymm) ∧ ∀ γ : Γ, P * aux_sym_3459 (R.ρ (X.π γ)) = aux_sym_3459 (R.ρ (X.π γ)) * P
def auxDef_8898 : Prop := aux_sym_4540 → aux_sym_9513 → aux_sym_8014 → auxDef_14145 → aux_sym_10644 → aux_sym_10454 → aux_sym_8373
def auxDef_8634 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → ∀ (g : ℕ) (X : AuxStruct325 S Γ g), AuxNs4953 X.π
def auxDef_13231 : Prop := aux_sym_6091 → auxDef_380 → aux_sym_8373 → auxDef_8634
def mvpolySubmoduleSubgroupDef : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → ∀ (g : ℕ) (X : AuxStruct325 S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : MvpolyMatrixLinearMapStruct g p), ∀ q ∈ S, ∀ q' ∈ S, R.aux_sym_9310 (aux_sym_10930 (X.pr q.2.1) - aux_sym_10930 (X.pr q'.2.1)) ∈
      Submodule.span ℝ (Set.range fun γ : Γ => aux_sym_3459 (R.ρ (X.π γ)) - 1)
def auxDef_5119 : Prop := aux_sym_10866 → aux_sym_6091 → aux_sym_10644 → mvpolySubmoduleSubgroupDef
def auxDef_1119 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → ∀ (g : ℕ) (X : AuxStruct325 S Γ g),
    (∀ q ∈ S, ∀ q' ∈ S, finsetSumDef_98 X.π ℝ (aux_sym_10930 (X.pr q.2.1) - aux_sym_10930 (X.pr q'.2.1))) ∧
    ∀ 𝔫, AuxNs2788 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → ∀ a ∈ 𝔫, finsetSumDef_98 X.π ℚ a
def auxDef_12165 : Prop := auxDef_7665 → aux_sym_10866 → aux_sym_6091 → auxDef_7933 → mvpolySubmoduleSubgroupDef → auxDef_1119
def aux_sym_9716 : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* aux_sym_5458 g), ∀ f ∈ aux_decl_4 π, (fun γ => f γ⁻¹) ∈ aux_decl_4 π ∧
  (∀ δ δ', (fun γ => f (δ * γ * δ')) ∈ aux_decl_4 π) ∧ ∃ (n : ℕ) (u w : Fin n → Γ → ℚ),
    (∀ k, u k ∈ aux_decl_4 π ∧ w k ∈ aux_decl_4 π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ
def submoduleSumDef_3 : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* aux_sym_5458 g) (𝒩 : Submodule ℚ (Γ → ℚ)) (ι : Type) [Fintype ι]
  (m t : ι → Γ → ℚ), (∀ f ∈ aux_decl_4 π, ∀ n ∈ 𝒩, f * n ∈ 𝒩) → (∀ n ∈ 𝒩, ∀ δ, (fun γ => n (γ * δ)) ∈ 𝒩) →
    (∀ a, m a ∈ aux_decl_4 π ∧ ∀ δ, (fun γ => t a (γ * δ) - t a γ) ∈ 𝒩) → (fun γ => ∑ a, m a γ * t a γ) ∈ 𝒩 →
    ∀ δ, (fun γ => ∑ a, m a δ * t a γ) ∈ 𝒩
def auxDef_5993 : Prop := aux_sym_9716 → submoduleSumDef_3
def mvpolySubgroupComplexDef_19 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → ∀ (g : ℕ) (X : AuxStruct325 S Γ g) 𝔫,
    AuxNs2788 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → (∀ a ∈ 𝔫, a ∈ aux_sym_2134 (𝔫 : Set (AuxNs196 g ℚ))) ∧
      ∀ γ : Γ, ∀ a ∈ 𝔫, auxDef_13176 ℚ (X.π γ) a ∈ 𝔫
def auxDef_11418 : Prop := aux_sym_6704 → aux_sym_8014 → auxDef_10251 → aux_sym_8971 → mvpolySubgroupComplexDef_18 → mvpolySubgroupComplexDef_19

end aux_sym_2832.aux_sym_5475
