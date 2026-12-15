import Proofs.CoreArithmetic.CoreArithmeticNs3762DisjointExistsPred12

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : CoreArithmeticNs226 p} {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8}
def CoreArithmeticNs3258 (D : PolynomialRingsNs280) (r m : ℕ) (U : MatrixLinearNs1520 D.n) (α : CoreArithmeticNs1920 D.n ℚ) : Prop := (∃ j, ArtinGaloisNs3002 D D (r ^ j) α) ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
  ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a
def IsCoprimeSumExistsPred (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M)) (r m : ℕ) (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M),
  ∀ U, U = ⊤ ∨ IsFinrankEqZeroPred c 𝔱 U → ∀ x, ∀ y ∈ D.submoduleAbsDef U c, ∀ E (n : ℕ) (b : Fin n → v.V) (h : Fin n → a.R), a.ArtinGaloisNs2186 x y E →
    IsUnit (∑ l, b l * x (h l)) → ∃ α x' E', CoreArithmeticNs3258 D r m U α ∧ a.ArtinGaloisNs2186 x' (mvpoly_poly_eq_lem_4 α c) E' ∧ IsUnit (∑ l, b l * x' (h l))
def IsCoreArithmeticExistsPred236 (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M)) : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ c ∈ 𝒜 M, ∀ η g x y E, Over c a η g 1 →
  a.ArtinGaloisNs2186 (RingHom.comp x η) y E → ∃ E', c.ArtinGaloisNs2186 x y E'

end PureShimura.CoreArithmeticNs3762
