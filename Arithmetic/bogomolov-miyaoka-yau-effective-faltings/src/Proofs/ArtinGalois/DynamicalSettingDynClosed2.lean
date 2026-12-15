import Mathlib

set_option autoImplicit false
noncomputable section
namespace DynamicalSetting
open MvPolynomial Filter Topology

section IsCombinatoricsGraphIffPred16
variable {k : Type} [Field k] {ι : Type}

def Closed2 (U Z : Set (ι → k)) : Prop := ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}
def Irred (U Z : Set (ι → k)) : Prop :=
  Closed2 U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def IsMvpolyPolyEqZeroPred34 (P Z : Set (ι → k)) : Prop :=
  ∀ A : MvPolynomial ι k, (∀ x ∈ P ∩ Z, eval x A = 0) → ∀ x ∈ Z, eval x A = 0
def dim (Z : Set (ι → k)) : ℕ :=
  sSup {n | ∃ c : Fin n → ι, ∀ A : MvPolynomial (Fin n) k, (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0}
end IsCombinatoricsGraphIffPred16

structure PolynomialRingsNs582 (k : Type) [Field k] (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k
  homogeneous : ∀ i, (F i).IsHomogeneous d
  prop_fld_1726 : ∀ y : Fin (N + 1) → k, (∀ i, eval y (F i) = 0) → y = 0

section dyn
variable {k : Type} [Field k] {N M d e : ℕ}

def PolynomialRingsNs582.matrix_linear_exists_lem_20 (f : PolynomialRingsNs582 k N d) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (f.F i)
def SchemesCurvesPointsNs (Y : Set (Fin (N + 1) → k)) : Prop := Irred {x | x ≠ 0} Y ∧ ∀ x ∈ Y, ∀ c : k, c ≠ 0 → c • x ∈ Y
def PolynomialRingsNs582.IsAbsExistsPred370 (f : PolynomialRingsNs582 k N d) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ ∃ c : k, f.matrix_linear_exists_lem_20^[b] x = c • f.matrix_linear_exists_lem_20^[a] x}
def absDef_100 (k : Type) [Field k] (N M : ℕ) : Set (Fin (N + 1) ⊕ Fin (M + 1) → k) :=
  {p | p ∘ Sum.inl ≠ 0 ∧ p ∘ Sum.inr ≠ 0}
def IsArtinGaloisNeZeroPred (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)) : Prop :=
  Irred (absDef_100 k N M) Γ ∧ ∀ p ∈ Γ, ∀ a b : k, a ≠ 0 → b ≠ 0 → Sum.elim (a • (p ∘ Sum.inl)) (b • (p ∘ Sum.inr)) ∈ Γ
end dyn

structure Homogeneous2 {M D : ℕ} (θ : PolynomialRingsNs582 ℂ M D) (B : Set (Fin (M + 1) → ℂ)) where
  g : ℕ
  t : ℕ
  basis : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
  ϑ : Fin (M + 1) → (Fin g → ℂ) → ℂ
  χ : Fin (M + 1) → Fin t → ℤ
  φ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)
  Φ : (Fin g → ℂ) × (Fin t → ℂ) → Fin (M + 1) → ℂ
  poly_nat_deg_le_of_diff_norm_lem : ∀ i, Differentiable ℂ (ϑ i)
  shape : ∀ z u i, Φ (z, u) i = ϑ i z * Complex.exp (∑ j, (χ i j : ℂ) * u j)
  period : ∀ l, ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] (Fin t → ℂ)) (b : (Fin g → ℂ) →ᵃ[ℂ] ℂ),
    ∀ z u, Φ (z + basis l, u + a z) = Complex.exp (b z) • Φ (z, u)
  submodule_mem_fld : ∀ l, φ (basis l) ∈ Submodule.span ℤ (Set.range basis)
  lift : ∀ z u, ∃ c : ℂ, θ.matrix_linear_exists_lem_20 (Φ (z, u)) = c • Φ (φ z, (D : ℂ) • u)
  core_arithmetic_prop_lem_162 : SchemesCurvesPointsNs B
  mem : ∀ p, Φ p ∈ B
  dense : IsMvpolyPolyEqZeroPred34 {x | ∃ p, ∃ c : ℂ, x = c • Φ p} B
  dim_eq : dim B = g + t + 1

def Homogeneous2.Torsion2 {M D : ℕ} {θ : PolynomialRingsNs582 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : Homogeneous2 θ B)
    (S : Set (Fin (M + 1) → ℂ)) : Prop :=
  ∃ (p₀ : (Fin H.g → ℂ) × (Fin H.t → ℂ)) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))),
    H.Φ p₀ ∈ θ.IsAbsExistsPred370 ∧ SchemesCurvesPointsNs S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧
    IsMvpolyPolyEqZeroPred34 {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = Module.finrank ℂ L + 1

def IsArtinGaloisExistsPred286 {N d : ℕ} (f : PolynomialRingsNs582 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : PolynomialRingsNs582 ℂ M (d ^ j)) (B S : Set (Fin (M + 1) → ℂ)) (H : Homogeneous2 θ B)
    (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ H.Torsion2 S ∧ IsArtinGaloisNeZeroPred Γ ∧
    (∀ p ∈ Γ, Sum.elim (f.matrix_linear_exists_lem_20^[j] (p ∘ Sum.inl)) (θ.matrix_linear_exists_lem_20 (p ∘ Sum.inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧
    Maximal (fun Z' => IsArtinGaloisNeZeroPred Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.matrix_linear_exists_lem_20^[n] '' Y ∧ dim Z = dim Y + 1

def IsArtinGaloisIffPred96 (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : PolynomialRingsNs582 ℂ N d), 2 ≤ d → ∀ Y, SchemesCurvesPointsNs Y → C N (dim Y) → (IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y ↔ IsArtinGaloisExistsPred286 f Y)

abbrev ArtinGaloisStruct462 : Type := AlgebraicClosure ℚ

def artinGaloisDef_1528 {ι : Type} (x : ι → ArtinGaloisStruct462) : IntermediateField ℚ ArtinGaloisStruct462 := IntermediateField.adjoin ℚ (Set.range x)
instance {ι : Type} [Finite ι] (x : ι → ArtinGaloisStruct462) : FiniteDimensional ℚ (artinGaloisDef_1528 x) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).isIntegral
instance {ι : Type} [Finite ι] (x : ι → ArtinGaloisStruct462) : NumberField (artinGaloisDef_1528 x) := ⟨⟩
def height_2 {ι : Type} [Finite ι] (x : ι → ArtinGaloisStruct462) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : artinGaloisDef_1528 x)) /
    (Module.finrank ℚ (artinGaloisDef_1528 x) : ℝ)
def PolynomialRingsNs582.small {N d : ℕ} (f : PolynomialRingsNs582 ArtinGaloisStruct462 N d) (ε : ℝ) : Set (Fin (N + 1) → ArtinGaloisStruct462) :=
  {x | ∃ h < ε, Tendsto (fun n : ℕ => height_2 (f.matrix_linear_exists_lem_20^[n] x) / (d : ℝ) ^ n) atTop (𝓝 h)}

def IsArtinGaloisIffPred118 (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : PolynomialRingsNs582 ArtinGaloisStruct462 N d), 2 ≤ d → ∀ Y, SchemesCurvesPointsNs Y → C N (dim Y) →
    ((∀ ε > 0, IsMvpolyPolyEqZeroPred34 (f.small ε) Y) ↔ IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y)

def IsArtinGaloisEqPred1882 : Prop := IsArtinGaloisIffPred96 fun _ _ => True
def PolynomialRingsNs1682 : Prop := IsArtinGaloisIffPred118 fun _ _ => True
def IsArtinGaloisEqPred206 : Prop := IsArtinGaloisIffPred96 (fun N m => m = N) ∧ IsArtinGaloisIffPred118 fun N m => m = N

end DynamicalSetting
