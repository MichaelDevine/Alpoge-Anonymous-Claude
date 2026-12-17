import Mathlib

set_option autoImplicit false
noncomputable section
namespace AuxNs5946
open MvPolynomial Filter Topology

section aux_sym_4681
variable {k : Type} [Field k] {ι : Type}

def aux_sym_223 (U Z : Set (ι → k)) : Prop := ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}
def auxDef_7465 (U Z : Set (ι → k)) : Prop :=
  aux_sym_223 U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def auxDef_7163 (P Z : Set (ι → k)) : Prop :=
  ∀ A : MvPolynomial ι k, (∀ x ∈ P ∩ Z, eval x A = 0) → ∀ x ∈ Z, eval x A = 0
def dim (Z : Set (ι → k)) : ℕ :=
  sSup {n | ∃ c : Fin n → ι, ∀ A : MvPolynomial (Fin n) k, (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0}
end aux_sym_4681

structure AuxNs1847 (k : Type) [Field k] (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k
  homogeneous : ∀ i, (F i).IsHomogeneous d
  aux_sym_8135 : ∀ y : Fin (N + 1) → k, (∀ i, eval y (F i) = 0) → y = 0

section dyn
variable {k : Type} [Field k] {N M d e : ℕ}

def AuxNs1847.aux_sym_387 (f : AuxNs1847 k N d) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (f.F i)
def AuxNs4790 (Y : Set (Fin (N + 1) → k)) : Prop := auxDef_7465 {x | x ≠ 0} Y ∧ ∀ x ∈ Y, ∀ c : k, c ≠ 0 → c • x ∈ Y
def AuxNs1847.aux_decl_996 (f : AuxNs1847 k N d) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ ∃ c : k, f.aux_sym_387^[b] x = c • f.aux_sym_387^[a] x}
def aux_sym_1882 (k : Type) [Field k] (N M : ℕ) : Set (Fin (N + 1) ⊕ Fin (M + 1) → k) :=
  {p | p ∘ Sum.inl ≠ 0 ∧ p ∘ Sum.inr ≠ 0}
def auxDef_1054 (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)) : Prop :=
  auxDef_7465 (aux_sym_1882 k N M) Γ ∧ ∀ p ∈ Γ, ∀ a b : k, a ≠ 0 → b ≠ 0 → Sum.elim (a • (p ∘ Sum.inl)) (b • (p ∘ Sum.inr)) ∈ Γ
end dyn

structure AuxNs70 {M D : ℕ} (θ : AuxNs1847 ℂ M D) (B : Set (Fin (M + 1) → ℂ)) where
  g : ℕ
  t : ℕ
  basis : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
  ϑ : Fin (M + 1) → (Fin g → ℂ) → ℂ
  χ : Fin (M + 1) → Fin t → ℤ
  φ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)
  Φ : (Fin g → ℂ) × (Fin t → ℂ) → Fin (M + 1) → ℂ
  aux_sym_1562 : ∀ i, Differentiable ℂ (ϑ i)
  shape : ∀ z u i, Φ (z, u) i = ϑ i z * Complex.exp (∑ j, (χ i j : ℂ) * u j)
  period : ∀ l, ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] (Fin t → ℂ)) (b : (Fin g → ℂ) →ᵃ[ℂ] ℂ),
    ∀ z u, Φ (z + basis l, u + a z) = Complex.exp (b z) • Φ (z, u)
  submodule_fld : ∀ l, φ (basis l) ∈ Submodule.span ℤ (Set.range basis)
  lift : ∀ z u, ∃ c : ℂ, θ.aux_sym_387 (Φ (z, u)) = c • Φ (φ z, (D : ℂ) • u)
  aux_sym_645 : AuxNs4790 B
  mem : ∀ p, Φ p ∈ B
  dense : auxDef_7163 {x | ∃ p, ∃ c : ℂ, x = c • Φ p} B
  dim_eq : dim B = g + t + 1

def AuxNs70.AuxNs219 {M D : ℕ} {θ : AuxNs1847 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AuxNs70 θ B)
    (S : Set (Fin (M + 1) → ℂ)) : Prop :=
  ∃ (p₀ : (Fin H.g → ℂ) × (Fin H.t → ℂ)) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))),
    H.Φ p₀ ∈ θ.aux_decl_996 ∧ AuxNs4790 S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧
    auxDef_7163 {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = Module.finrank ℂ L + 1

def complexDef_347 {N d : ℕ} (f : AuxNs1847 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : AuxNs1847 ℂ M (d ^ j)) (B S : Set (Fin (M + 1) → ℂ)) (H : AuxNs70 θ B)
    (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ H.AuxNs219 S ∧ auxDef_1054 Γ ∧
    (∀ p ∈ Γ, Sum.elim (f.aux_sym_387^[j] (p ∘ Sum.inl)) (θ.aux_sym_387 (p ∘ Sum.inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧
    Maximal (fun Z' => auxDef_1054 Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.aux_sym_387^[n] '' Y ∧ dim Z = dim Y + 1

def complexDef_445 (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : AuxNs1847 ℂ N d), 2 ≤ d → ∀ Y, AuxNs4790 Y → C N (dim Y) → (auxDef_7163 f.aux_decl_996 Y ↔ complexDef_347 f Y)

abbrev aux_sym_7787 : Type := AlgebraicClosure ℚ

def intermediateFieldDef_76 {ι : Type} (x : ι → aux_sym_7787) : IntermediateField ℚ aux_sym_7787 := IntermediateField.adjoin ℚ (Set.range x)
instance {ι : Type} [Finite ι] (x : ι → aux_sym_7787) : FiniteDimensional ℚ (intermediateFieldDef_76 x) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).isIntegral
instance {ι : Type} [Finite ι] (x : ι → aux_sym_7787) : NumberField (intermediateFieldDef_76 x) := ⟨⟩
def aux_decl_136 {ι : Type} [Finite ι] (x : ι → aux_sym_7787) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : intermediateFieldDef_76 x)) /
    (Module.finrank ℚ (intermediateFieldDef_76 x) : ℝ)
def AuxNs1847.small {N d : ℕ} (f : AuxNs1847 aux_sym_7787 N d) (ε : ℝ) : Set (Fin (N + 1) → aux_sym_7787) :=
  {x | ∃ h < ε, Tendsto (fun n : ℕ => aux_decl_136 (f.aux_sym_387^[n] x) / (d : ℝ) ^ n) atTop (𝓝 h)}

def auxDef_12639 (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : AuxNs1847 aux_sym_7787 N d), 2 ≤ d → ∀ Y, AuxNs4790 Y → C N (dim Y) →
    ((∀ ε > 0, auxDef_7163 (f.small ε) Y) ↔ auxDef_7163 f.aux_decl_996 Y)

def auxDef_11933 : Prop := complexDef_445 fun _ _ => True
def AuxNs4944 : Prop := auxDef_12639 fun _ _ => True
def auxDef_1533 : Prop := complexDef_445 (fun N m => m = N) ∧ auxDef_12639 fun N m => m = N

end AuxNs5946
