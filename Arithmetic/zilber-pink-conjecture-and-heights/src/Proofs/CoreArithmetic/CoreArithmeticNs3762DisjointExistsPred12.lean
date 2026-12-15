import Proofs.SchemesCurves.CoreArithmeticNs3762MatrixLinearNs510

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : CoreArithmeticNs226 p) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {M : ℕ}
def IsDisjointExistsPred12 (D : PolynomialRingsNs280) (α : CoreArithmeticNs1920 D.n ℚ) : Prop := ∀ x : IsPolynomialRingsEqPred490 D.n ℂ, (∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0) → ((∀ i, x i ∈ v.V) ↔ ∀ i, (coeff_deg_sum_mem_lem α *ᵥ x) i ∈ v.V)
def ArtinGaloisNs950 (D : PolynomialRingsNs280) (M j : ℕ) (o : Prop) (α₀ : CoreArithmeticNs1920 D.n ℚ) : Set (CoreArithmeticNs1920 D.n ℚ) := {α | ArtinGaloisNs3002 D D (p ^ j) α ∧ Eqv p M α α₀ ∧ (o → IsDisjointExistsPred12 v D α)}
variable {v} (a a' : ComplexAnalyticNs64 v C s M)
structure coreArithmeticDef_830 (𝓗 : Set (CoreArithmeticNs1920 D.n ℚ)) (B : Type) [CommRing B] (ι : a.R →+* B) (ι' : a'.R →+* B) (ω : B) (ζ : v.V) (e : ℕ)
    (c : CoreArithmeticNs1920 s.N B) : Prop where
  fin : (ι.range ⊔ ι'.range).subtype.Finite ∧ ∃ q : ℕ, q.Coprime p ∧ ω ^ q = 1 ∧ ζ ^ q = 1
  matrix_linear_nonempty_lem_12 : ∀ x x' (Γ : CoreArithmeticNs1920 s.N ℂ), (∃ z : B →+* v.V, z ω = ζ ∧ z.comp ι = x ∧ z.comp ι' = x' ∧ Γ = c.map fun b => (z b : ℂ)) ↔
    ∃ α ∈ 𝓗, ∃ y E E', a.ArtinGaloisNs2186 x y E ∧ a'.ArtinGaloisNs2186 x' (mvpoly_poly_eq_lem_4 α y) E' ∧ (p : ℂ) ^ e • (E' * coeff_deg_sum_mem_lem α) = Γ * E
  lie : CoreArithmeticNs3732 c ∧ IsMatrixEqPred52 s ((p : B) ^ e) c
  deriv_sum_eq_of_coeff_lem : ∀ i, ∃ (k : ℕ) (d : Derivation ℤ B B), (∀ f, d (ι f) = p ^ k * ι (a.d i f)) ∧
    (∀ f, d (ι' f) = ∑ j, ι' (a'.d j f) * d (ι' (a'.t j))) ∧ c.map d + c * ad s.L B ((p : B) ^ k • fun r => ι (a.A i r)) =
      ad s.L B (∑ j, d (ι' (a'.t j)) • fun r => ι' (a'.A j r)) * c
  alg : ∀ b, (b ∈ Set.range (ι' ∘ a'.t) ∨ ∃ i j, b = c i j) → (∃ P : Polynomial a.R, P ≠ 0 ∧ P.eval₂ ι b = 0) ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : B →+* F), IsAlgebraic (z.comp ι).range (z b)
  IsMvpolyPolyCardExistsPred10 : ∀ i f, SchemesCurvesNs6 a' i f → ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (z : B →+* K), (∀ r, z (ι r) ∈ O) →
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (ι' (f l)) ≠ 0 ∧ ∀ l', z (ι' (f l')) / z (ι' (f l)) ∈ O
def PolynomialRingsNs1370 (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ a' ∈ 𝒜 (3 * M), ∀ j o α₀,
  ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ e c, coreArithmeticDef_830 a a' (ArtinGaloisNs950 v D (3 * M) j o α₀) B ι ι' ω ζ e c
def IsCoreArithmeticExistsPred318 {A : Type} [CommRing A] {W₀ : Subring v.V} (j : W₀ →+* A) (ξ : a.R →+* A) : Prop :=
  ∃ x y E, a.ArtinGaloisNs2186 x y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w : W₀, w.1 = x c ∧ ξ c = j w
def IsIdealCoprimeExistsPred (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ b ∈ 𝒜 (3 * M), ∀ i f i' f', SchemesCurvesNs6 a i f →
  SchemesCurvesNs6 b i' f' → ∀ (A : Type) [CommRing A] (W₀ : Subring v.V) (j : W₀ →+* A) ξ val_fld_48, IsAdicComplete (Ideal.span {(p : A)}) A →
    IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ c ∈ 𝒜 (3 * M), ∀ x y E r, c.ArtinGaloisNs2186 x y E → (∀ i, c.d i r = 0) → x r ∈ W₀) →
    IsCoreArithmeticExistsPred318 a j ξ → IsCoreArithmeticExistsPred318 b j val_fld_48 → (∀ l l', ξ (f l) * val_fld_48 (f' l') = ξ (f l') * val_fld_48 (f' l)) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ c ∈ 𝒜 (3 * M),
      ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' (matrixMatrixDef_106 γ.1) ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = val_fld_48 ∧ IsCoreArithmeticExistsPred318 c j ζ

end PureShimura.CoreArithmeticNs3762
