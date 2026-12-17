import Proofs.Scheme.SchemeMatrixFinrank

set_option autoImplicit false
noncomputable section
namespace AuxNs893
open aux_sym_9078 aux_sym_2832 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def aux_sym_6817 (M : ℕ) (T : aux_sym_3628 (g + r)) : aux_sym_3063 g r M → ℂ :=
  let t : Fin (g + r) → ℂ := Fin.addCases (fun _ => 1) fun _ => (M : ℂ)⁻¹
  co M (Matrix.of fun i j => t i * t j * T i j)
def intermediateFieldNumberFieldMvpolyDef_19 (M δ D : ℕ) (H : ℝ) (V : Set (aux_sym_3628 (g + r))) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (aux_sym_3063 g r M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    V = {T ∈ aux_sym_10858 g r | ∀ P ∈ 𝒢, aeval (aux_sym_6817 M T) P = 0}
def AuxNs6552 (M w : ℕ) (ω : ℝ) (W : Set (aux_sym_3628 (g + r))) : Prop := ∀ c : Fin (w + 2) → aux_sym_3063 g r M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ T ∈ W, eval (aux_sym_6817 M T ∘ c) P = 0
def submoduleDef_86 (Γ : Subgroup (aux_sym_5458 (g + r))) (ω : ℝ) (S : Set (aux_sym_3628 (g + r))) : Prop :=
  ∃ (γ : aux_sym_5458 (g + r)) (𝔥 : Lie (g + r)), AuxNs3229 γ ∧ S = aux_decl_443 (subgroupDef_14 Γ) (aux_sym_47 γ.1 '' submoduleComplexDef_7 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : AuxNs196 (g + r) ℤ, B = aux_sym_345 Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}
def AuxNs1384 (Γ : Subgroup (aux_sym_5458 (g + r))) (M : ℕ) (ω : ℝ) (V : Set (aux_sym_3628 (g + r))) : Prop :=
  {W | auxDef_1201 (aux_sym_10858 g r) (aux_decl_776 Γ) (subgroupDef_45 Γ) V W}.Finite ∧
    ({W | auxDef_1201 (aux_sym_10858 g r) (aux_decl_776 Γ) (subgroupDef_45 Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, auxDef_1201 (aux_sym_10858 g r) (aux_decl_776 Γ) (subgroupDef_45 Γ) V W → AuxNs6552 M (dim (aux_sym_10858 g r) (aux_decl_776 Γ) W) ω W ∧
      ∃ S, IsLeast {S | subgroupDef_45 Γ S ∧ W ⊆ S} S ∧ submoduleDef_86 Γ ω S
def aux_sym_5807 (g : ℕ) : ℕ := (ack 5 (g + 66000)).factorial
def aux_sym_10904 (g r M δ : ℕ) : ℕ := ack 5 (M + δ + 1500 * (g + r + 2) ^ 2)

def mvpolySubgroupComplexDef_4 : Prop := ∀ g r M, 0 < M → aux_sym_5807 g ∣ M → ∀ Γ : Subgroup (aux_sym_5458 (g + r)), (∀ γ ∈ Γ, AuxNs3229 γ) →
  (∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, aux_sym_223 (aux_sym_10858 g r) (aux_decl_776 Γ) V →
    (∃ 𝒢 : Set (MvPolynomial (aux_sym_3063 g r M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      V = {T ∈ aux_sym_10858 g r | ∀ P ∈ 𝒢, eval (aux_sym_6817 M T) P = 0}) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → intermediateFieldNumberFieldMvpolyDef_19 M δ D H V → AuxNs1384 Γ M ((D + H + 2) ^ aux_sym_10904 g r M δ) V

variable {n : ℕ}
def matrixComplexLogDef (p : complexDef_126 g n) (t : ℂ) : aux_sym_3628 (g + (n + 1)) :=
  let z : Matrix (Fin g) (Fin (n + 1)) ℂ := Matrix.of fun i => Fin.cons (p.2.1 i) 0
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 z z.transpose
    (Matrix.diagonal (Fin.cons t fun j => Complex.log (p.2.2 j) / (Real.pi * Complex.I))))
def intermediateFieldNumberFieldMvpolyDef_16 (M δ D : ℕ) (H : ℝ) (V : Set (complexDef_126 g n)) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (aux_sym_3063 g (n + 1) M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    ∀ p ∈ aux_decl g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, aeval (co M (matrixComplexLogDef p t)) P = 0
def mvpolyComplexEvalDef_8 (M w : ℕ) (ω : ℝ) (W : Set (complexDef_126 g n)) : Prop := ∀ c : Fin (w + 3) → aux_sym_3063 g (n + 1) M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 3)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧
    ∀ p ∈ W, ∀ t, eval (co M (matrixComplexLogDef p t) ∘ c) P = 0
def subgroupDef_6 (Γ : Subgroup (aux_sym_5458 g)) (M : ℕ) (ω : ℝ) (S : Set (complexDef_126 g n)) : Prop :=
  ∃ (𝔥 : Lie (g + (n + 1))) (N : ℕ), (N : ℝ) ≤ ω ∧ aux_sym_1601 𝔥 N ∧
    S = aux_decl_443 (subgroupDef_53 Γ) {p ∈ aux_decl g n | ∃ T ∈ submoduleComplexDef_7 𝔥, aux_sym_5591 (co M T) (co M (matrixComplexLogDef p 0))}
def subgroupDef_49 (Γ : Subgroup (aux_sym_5458 g)) (M : ℕ) (ω : ℝ) (V : Set (complexDef_126 g n)) : Prop :=
  {W | auxDef_1201 (aux_decl g n) (subgroupComplexFinsetDef Γ n) (submoduleSubgroupComplexDef Γ) V W}.Finite ∧
    ({W | auxDef_1201 (aux_decl g n) (subgroupComplexFinsetDef Γ n) (submoduleSubgroupComplexDef Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, auxDef_1201 (aux_decl g n) (subgroupComplexFinsetDef Γ n) (submoduleSubgroupComplexDef Γ) V W → mvpolyComplexEvalDef_8 M (dim (aux_decl g n) (subgroupComplexFinsetDef Γ n) W) ω W ∧
      ∃ S, IsLeast {S | submoduleSubgroupComplexDef Γ S ∧ W ⊆ S} S ∧ subgroupDef_6 Γ M ω S

def mvpolySubgroupComplexDef_10 : Prop := ∀ g n M, 0 < M → aux_sym_5807 g ∣ M → ∀ Γ : Subgroup (aux_sym_5458 g),
  (∀ γ : aux_sym_5458 g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, aux_sym_223 (aux_decl g n) (subgroupComplexFinsetDef Γ n) V →
    (∃ 𝒢 : Set (MvPolynomial (aux_sym_3063 g (n + 1) M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ aux_decl g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (matrixComplexLogDef p t)) P = 0) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → intermediateFieldNumberFieldMvpolyDef_16 M δ D H V → subgroupDef_49 Γ M ((D + H + 2) ^ aux_sym_10904 g (n + 1) M (δ + n + 1)) V
end AuxNs893
