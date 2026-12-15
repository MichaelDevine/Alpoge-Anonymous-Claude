import Proofs.TensorLiouville.CombinatoricsGraphNs1064AbsPred2
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826
open Matrix Complex Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)

section
variable (D : PolynomialRingsNs280)
abbrev IsMatrixDetPrimeExistsPred2 := IsPolynomialRingsEqPred490 D.n ℝ → ℂ
def idealIdealDef (g : CoreArithmeticNs1920 D.n ℝ) (k : ℕ) (f : IsMatrixDetPrimeExistsPred2 D) : IsMatrixDetPrimeExistsPred2 D := fun y => f (g *ᵥ y) / D.detDef_26 (g.map ofReal) y ^ k
def derivDef_48 (k : ℕ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (f : IsMatrixDetPrimeExistsPred2 D) : IsMatrixDetPrimeExistsPred2 D := fun y =>
  deriv (fun t : ℝ => idealIdealDef D (NormedSpace.exp (ad D.L ℝ (t • x))) k f y) 0
def mvpoly_poly_ideal_eq_zero_lem_10 (k : ℕ) (w : List (IsPolynomialRingsEqPred490 D.n ℂ)) (f : IsMatrixDetPrimeExistsPred2 D) : IsMatrixDetPrimeExistsPred2 D :=
  w.foldr (fun x f y => derivDef_48 D k (re ∘ x) f y + I * derivDef_48 D k (im ∘ x) f y) f
def IsMatrixLinearEventuallyPred26 (f : IsMatrixDetPrimeExistsPred2 D) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ φ, AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
structure CoreArithmeticNs3204 where
  σ : ℂ ≃+* ℂ
  y : IsPolynomialRingsEqPred490 D.n ℝ
  y' : IsPolynomialRingsEqPred490 D.n ℝ
  h : CoreArithmeticNs1920 D.n ℂ
  s : ℂ
  ok : y ∈ D.X ∧ y' ∈ D.X ∧ N.MatrixLinearNs34 D h ∧ s ≠ 0 ∧ D.mvpoly_poly_coeff_ne_zero_lem y' * h * (D.mvpoly_poly_coeff_ne_zero_lem y).map σ = h * (D.mvpoly_poly_coeff_ne_zero_lem y).map σ
def PolynomialRingsNs2040 (g : CoreArithmeticNs1920 D.n ℚ) : Prop := D.MatrixLinearNs62 D g ∧ ∀ x, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0) → g *ᵥ x = x
def PolynomialRingsNs2058 (k : ℕ) (f : IsMatrixDetPrimeExistsPred2 D) : Prop := f ∈ D.IsNormAbsExistsPred8 ∧ ((fun γ (y : D.X) => CombinatoricsGraphNs1064.idealIdealDef D γ k f y) '' D.core_arithmetic_eq_of_matrix_lem_476 3).Finite
def IsSubmoduleEqZeroPred6 (e : CoreArithmeticNs1920 D.n ℝ) : Prop := (∀ y ∈ D.X, e *ᵥ y = y) ∧ ∀ v, e *ᵥ v ∈ Submodule.span ℝ D.X ∧
  ∀ y ∈ D.X, ad D.L ℝ y *ᵥ (v - e *ᵥ v) = 0
def MatrixLinearNs2678 (α : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (x : IsPolynomialRingsEqPred490 D.n ℚ) : Prop := PolynomialRingsNs2040 D α ∧ D.CombinatoricsGraphNs366 y ∧ submoduleMatrixMatrixDef_2 α *ᵥ y = y ∧ x ∈ D.submoduleDef_14 y ∧
  Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x}
def CoreArithmeticNs3954 : Submonoid (CoreArithmeticNs1920 D.n ℚ) := Submonoid.closure {α | ∃ y x, MatrixLinearNs2678 D α y x}
variable {D}
def CoreArithmeticNs3204.J (c : CoreArithmeticNs3204 D) (k : ℕ) (f f' : IsMatrixDetPrimeExistsPred2 D) : Prop := IsMatrixLinearEventuallyPred26 D f c.y ∧ IsMatrixLinearEventuallyPred26 D f' c.y' ∧ ∀ w : List (IsPolynomialRingsEqPred490 D.n ℚ),
  c.σ (mvpoly_poly_ideal_eq_zero_lem_10 D k (w.map fun x => mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) f c.y) = c.s ^ k * mvpoly_poly_ideal_eq_zero_lem_10 D k (w.map fun x => c.h *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) f' c.y'
def CoreArithmeticNs3204.CombinatoricsGraphNs80 (c : CoreArithmeticNs3204 D) {κ : Type} (k : ℕ) (θ θ' : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) : Prop := ∀ i, c.J k (θ · i) (θ' · i)
def ComplexAnalyticNs18 (M k : ℕ) {r : ℕ} (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) : Prop := (∃ 𝒯, D.Base M θ 𝒯 ∧ ∀ T ∈ 𝒯, T.card = 1) ∧
   0 < k ∧ (∀ i, D.ArtinGaloisNs1316 M k (θ · i)) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∀ j f, D.ArtinGaloisNs1316 M (k * j) f →
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
end
def norm_sum_eq_lem_28 : Filter (ℂ ≃+* ℂ) := 𝓟 {σ | ∀ z, IsAlgebraic ℚ z → σ z = z} ⊓ ⨅ z, comap (fun σ => σ z) (𝓝 z)
def ArtinGaloisNs2186 (P : ∀ {D : PolynomialRingsNs280} (_ : ℕ) {r : ℕ}, (IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) → Prop) : Prop := ∀ (D : PolynomialRingsNs280) k r θ, ComplexAnalyticNs18 (D := D) 3 k θ → @P D k r θ

def IsMatrixLinearIffPred124 : Prop := ∀ (D : PolynomialRingsNs280) (c : CoreArithmeticNs3204 D), (∀ k f f' f'', c.J k f f' → (c.J k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'')) ∧
  (∀ k l f f' g g' a, c.J k f f' → c.J l g g' → c.J (k + l) (f * g) (f' * g') ∧ (k = l → c.J k (a • f + g) (c.σ a • f' + g'))) ∧
  c.J 0 1 1 ∧ (∃ d : CoreArithmeticNs3204 D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ ∀ k f f', c.J k f f' ↔ d.J k f' f) ∧
  (∀ d : CoreArithmeticNs3204 D, d.y = c.y' → ∃ e : CoreArithmeticNs3204 D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    ∀ k f f' f'', c.J k f f' → d.J k f' f'' → e.J k f f'') ∧ ∀ g, CombinatoricsGraphNs1064.CoreArithmeticNs1730 D g → ∃ d : CoreArithmeticNs3204 D, d.σ = .refl ℂ ∧ d.y = c.y ∧
    d.y' = g *ᵥ c.y ∧ d.h = g.map ofReal ∧ ∀ k f, IsMatrixLinearEventuallyPred26 D f d.y' → d.J k (idealIdealDef D g k f) f
def IsAbsExistsPred92 : Prop := ∀ (D : PolynomialRingsNs280) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, ComplexAnalyticNs18 (D := D) M (k * j) (r := r) θ
def MatrixLinearNs1772 : Prop := ∀ D : PolynomialRingsNs280, ∃ e, IsSubmoduleEqZeroPred6 D e ∧ (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ g, CombinatoricsGraphNs1064.CoreArithmeticNs1730 D g → g * e = e * g) ∧
  ∀ U, D.CoreArithmeticNs236 U D.y₀ → D.submoduleAbsDef U D.y₀ = D.X → (∀ x ∈ U, e *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0 → x = 0) ∧
    ∀ a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) → e * a = 0
def IsMatrixLinearExistsPred272 : Prop := ∀ (D : PolynomialRingsNs280) y, D.CombinatoricsGraphNs366 y → (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ T ≤ CoreArithmeticNs3954 D, (∀ g ∈ T, g⁻¹ ∈ T ∧ submoduleMatrixMatrixDef_2 g *ᵥ y = y) ∧
  IsPreconnected (closure (submoduleMatrixMatrixDef_2 '' (T : Set (CoreArithmeticNs1920 D.n ℚ)))) ∧
  (∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (submoduleMatrixMatrixDef_2 '' (T : Set (CoreArithmeticNs1920 D.n ℚ)))) ∧
  ∀ V < D.submoduleDef_14 y, ∀ O ∈ 𝓝 (1 : CoreArithmeticNs1920 D.n ℝ), ∃ α ∈ T, ∃ x ∉ V, MatrixLinearNs2678 D α y x ∧ submoduleMatrixMatrixDef_2 α ∈ O
def IsSubmoduleAbsProdEventuallyPred : Prop := ∀ D : PolynomialRingsNs280, ∃ H ≤ CoreArithmeticNs3954 D, (∀ g ∈ H, g⁻¹ ∈ H ∧ ∀ a, PolynomialRingsNs2040 D a → a * g * a⁻¹ ∈ H) ∧
  (∀ y ∈ D.X, ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (submoduleMatrixMatrixDef_2 '' H)) ∧
  (∀ y, D.CombinatoricsGraphNs366 y → ∀ V < D.submoduleDef_14 y, ∀ O ∈ 𝓝 (1 : CoreArithmeticNs1920 D.n ℝ), ∃ α ∈ H, ∃ x ∉ V, MatrixLinearNs2678 D α y x ∧ submoduleMatrixMatrixDef_2 α ∈ O) ∧
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (f : H →* A), ∀ O ∈ 𝓝 (1 : CoreArithmeticNs1920 D.n ℝ),
    Set.range f ⊆ Submodule.span K (f '' {g | submoduleMatrixMatrixDef_2 g.1 ∈ O})
def ArtinGaloisStruct484 : Prop := ∀ (D : PolynomialRingsNs280), ∀ c ∈ D.X, ∀ t : ℝ, exp (t * I) ≠ 1 → ∃ O ∈ 𝓝[D.X] c, ∀ O' ∈ 𝓝[D.X] c,
  ∀ᶠ g in 𝓝 (NormedSpace.exp (ad D.L ℝ (t • c))), N.MatrixLinearNs34 D g → ∃ p ∈ O', g *ᵥ p = p ∧ ∀ q ∈ O, g *ᵥ q = q → q = p
def FinitelyGeneratedOfDegree : Prop := ∀ (D : PolynomialRingsNs280) M, 0 < M → (D.core_arithmetic_eq_of_matrix_lem_476 M).FG
def ArtinGaloisStruct596 : Prop := ∀ n (γ : matrixLinearDef_768 n) d, 0 < d → MatrixLinearNs774 3 γ.1 1 → submoduleDef_162 γ ∈ Algebra.adjoin ℚ {submoduleDef_162 γ ^ d}
def IsMatrixExistsPred68 : Prop := ∀ (D : PolynomialRingsNs280) e (c : CoreArithmeticNs3204 D) (Γ : Subgroup (matrixLinearDef_768 D.n)), IsSubmoduleEqZeroPred6 D e → c.σ = .refl ℂ →
  c.h * e.map ofReal = e.map ofReal * c.h → Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3) ≠ 0 →
  (∀ γ ∈ Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, e.map ofReal * CombinatoricsGraphNs1064.IsAbsPropPred2 D γ * c.h = e.map ofReal * c.h * CombinatoricsGraphNs1064.IsAbsPropPred2 D β) →
  ∃ a, PolynomialRingsNs2040 D a ∧ (e * submoduleMatrixMatrixDef_2 a).map ofReal = e.map ofReal * c.h ∧ submoduleMatrixMatrixDef_2 a *ᵥ c.y = c.y'
def IsFinrankSubmoduleAbsLePred : Prop := ArtinGaloisNs2186 fun {D} k {r} θ => ∀ j f, (PolynomialRingsNs2058 D (k * j) f → ∀ g, PolynomialRingsNs2040 D g → PolynomialRingsNs2058 D (k * j) (idealIdealDef D (submoduleMatrixMatrixDef_2 g) (k * j) f)) ∧
  (PolynomialRingsNs2058 D (k * j) f ↔ (∀ y ∈ D.X, IsMatrixLinearEventuallyPred26 D f y) ∧ ∃ (d : ℕ) (P : Fin d → MvPolynomial (Fin r) ℂ),
    (∀ i, (P i).IsHomogeneous (j * (d - i))) ∧ ∀ y ∈ D.X, f y ^ d + ∑ i, MvPolynomial.eval (θ y) (P i) * f y ^ (i : ℕ) = 0) ∧
  ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3, Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3) ≠ 0 → ∀ y ∈ D.X, ∃ j f, f ∈ D.IsNormAbsExistsPred8 ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
    (γ ∈ Γ → ∀ x ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ (k * j) f x = f x) ∧ (CombinatoricsGraphNs1064.idealIdealDef D γ (k * j) f y = f y → γ ∈ Γ)
def IsCompactNormExistsPred : Prop := ArtinGaloisNs2186 fun {D} k {_} θ => ∀ c : CoreArithmeticNs3204 D, (∀ j f, PolynomialRingsNs2058 D (k * j) f → ∃ f', c.J (k * j) f f') ∧
  ∀ θ', c.CombinatoricsGraphNs80 k θ θ' → ∀ᶠ x in 𝓝[D.X] c.y', ∃ d : CoreArithmeticNs3204 D, d.σ = c.σ ∧ d.y' = x ∧ (c.σ = .refl ℂ → d.h = c.h) ∧ d.CombinatoricsGraphNs80 k θ θ'
def MatrixStruct62 : Prop := ArtinGaloisNs2186 fun {D} k {_} θ => ∀ e (c d : CoreArithmeticNs3204 D) θ', IsSubmoduleEqZeroPred6 D e → (∀ i j, c.σ (e i j) = e i j) → c.CombinatoricsGraphNs80 k θ θ' →
  c.h * e.map ofReal = e.map ofReal * c.h ∧ (d.σ = c.σ → d.y' = c.y' → d.CombinatoricsGraphNs80 k θ θ' → ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, d.y = arithmeticAction β c.y ∧
    c.h * e.map ofReal = d.h * CombinatoricsGraphNs1064.IsAbsPropPred2 D β * e.map ofReal ∧ ∀ j f f', d.J (k * j) f f' ↔ c.J (k * j) (CombinatoricsGraphNs1064.idealIdealDef D β (k * j) f) f')
def IsCoreArithmeticExistsPred514 : Prop := ArtinGaloisNs2186 fun {D} k {_} θ => ∀ (c : CoreArithmeticNs3204 D) θ' (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (ι : Type) [Fintype ι] j (f : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ),
  (∀ x ∈ S, S ∈ 𝓝[D.X] x ∧ ∃ d : CoreArithmeticNs3204 D, d.σ = c.σ ∧ d.y' = x ∧ d.CombinatoricsGraphNs80 k θ θ') → ContractibleSpace S → c.y' ∈ S → c.CombinatoricsGraphNs80 k θ θ' →
  (∀ i, PolynomialRingsNs2058 D (k * j) (f · i)) → ∃ f', c.CombinatoricsGraphNs80 (k * j) f f' ∧ ∀ x ∈ S, ∃ d : CoreArithmeticNs3204 D, d.σ = c.σ ∧ d.y' = x ∧ d.CombinatoricsGraphNs80 k θ θ' ∧ d.CombinatoricsGraphNs80 (k * j) f f'
def IsMvpolyPolyMemPred14 : Prop := ArtinGaloisNs2186 fun {D} k {_} θ => ∀ p, D.CombinatoricsGraphNs366 p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] j (f : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ)
  (𝒢 : Set (CoreArithmeticNs1920 D.n ℚ)), (∀ i, PolynomialRingsNs2058 D (k * j) (f · i)) → 𝒢.Finite → (∀ g ∈ 𝒢, PolynomialRingsNs2040 D g ∧ submoduleMatrixMatrixDef_2 g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite → (∀ q ∈ Q, D.CombinatoricsGraphNs366 q) →
  ∀ᶠ σ in norm_sum_eq_lem_28, ∃ (c : CoreArithmeticNs3204 D) (θ' : _) (f' : _), c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.CombinatoricsGraphNs80 k θ θ' ∧ c.CombinatoricsGraphNs80 (k * j) f f' ∧
    (∀ x ∈ U, ∃ d : CoreArithmeticNs3204 D, d.σ = σ ∧ d.y' = x ∧ (x ∈ Q → d.y = x) ∧ d.CombinatoricsGraphNs80 k θ θ' ∧ d.CombinatoricsGraphNs80 (k * j) f f') ∧
    ∀ g ∈ 𝒢, ∀ i, c.J (k * j) (idealIdealDef D (submoduleMatrixMatrixDef_2 g) (k * j) (f · i)) (idealIdealDef D (submoduleMatrixMatrixDef_2 g) (k * j) (f' · i))
def matrixLinearDef_486 (D : PolynomialRingsNs280) (c : IsPolynomialRingsEqPred490 D.n ℝ) (r : ℝ) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {y ∈ D.X | ((D.exp_norm_exists_lem_6 c)⁻¹ * D.exp_norm_exists_lem_6 y).trace < r}
def IsMatrixLinearExistsPred546 : Prop := ∀ (D : PolynomialRingsNs280), ∀ c ∈ D.X, (∀ r, D.n < r → ContractibleSpace (matrixLinearDef_486 D c r)) ∧ ContractibleSpace D.X ∧
  (∀ c' ∈ D.X, ∀ r, IsPreconnected (matrixLinearDef_486 D c r ∩ matrixLinearDef_486 D c' r)) ∧ ∀ U ∈ 𝓝[D.X] c, ∃ r₀ l : ℝ, D.n < r₀ ∧ 1 < l ∧ matrixLinearDef_486 D c r₀ ⊆ U ∧
    ∃ 𝒜 : Set (CoreArithmeticNs1920 D.n ℚ), 𝒜.Finite ∧ 1 ∈ 𝒜 ∧ (∀ a ∈ 𝒜, PolynomialRingsNs2040 D a ∧ submoduleMatrixMatrixDef_2 a *ᵥ c ∈ matrixLinearDef_486 D c r₀) ∧
      ∀ r ≥ r₀, matrixLinearDef_486 D c (l * r) ⊆ ⋃ a ∈ 𝒜, (submoduleMatrixMatrixDef_2 a).mulVec '' matrixLinearDef_486 D c r
def IsMatrixExistsPred210 : Prop := ArtinGaloisNs2186 fun {D} k {_} _ => ∀ M j r η, 0 < M → 3 ∣ M → ComplexAnalyticNs18 (D := D) M (k * j) (r := r) η →
  ∀ Q : Set (IsPolynomialRingsEqPred490 D.n ℝ), Q.Finite → (∀ q ∈ Q, D.CombinatoricsGraphNs366 q) → ∀ᶠ σ in norm_sum_eq_lem_28, ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x ∈ D.X, ∃ c : CoreArithmeticNs3204 D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ c.CombinatoricsGraphNs80 (k * j) η fun y => A *ᵥ η y
def IsMvpolyPolyExistsPred150 : Prop := ∀ z : ℂ, (∀ᶠ σ in norm_sum_eq_lem_28, σ z = z) → IsAlgebraic ℚ z
def WittSubspaceNs1056 {D : PolynomialRingsNs280} {r : ℕ} (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) : Prop := ∀ y, D.CombinatoricsGraphNs366 y → ∀ i j, IsAlgebraic ℚ (θ y i / θ y j)
def MatrixLinearNs1976 : Prop := ∀ (D : PolynomialRingsNs280) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, ComplexAnalyticNs18 (D := D) M (k * j) (r := r) θ ∧ WittSubspaceNs1056 θ
def IsPolyIdealAbsExistsPred : Prop := ArtinGaloisNs2186 fun {D} k {_} θ => WittSubspaceNs1056 θ → ∀ N j r' η, 0 < N → 3 ∣ N → ComplexAnalyticNs18 (D := D) N (k * j) (r := r') η → WittSubspaceNs1056 η →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ y ∈ D.X, ∃ (c : CoreArithmeticNs3204 D) (t : ℂ), c.σ = σ ∧ c.y = y ∧ c.CombinatoricsGraphNs80 k θ θ ∧
    ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ i, c.J (k * j) (CombinatoricsGraphNs1064.idealIdealDef D γ (k * j) (η · i)) (t • CombinatoricsGraphNs1064.idealIdealDef D γ (k * j) (η · i))
structure CombinatoricsGraphNs618 (D : PolynomialRingsNs280) (e : CoreArithmeticNs1920 D.n ℝ) (ν : ℕ → CoreArithmeticNs1920 D.n ℚ → CoreArithmeticNs1920 D.n ℚ) : Prop where
  mem : ∀ N g, PolynomialRingsNs2040 D g → PolynomialRingsNs2040 D (ν N g) ∧ ∀ N', 0 < N' → 3 ∣ N → N ∣ N' → ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ν N' g = submoduleDef_162 β * ν N g
  mul : ∀ N g g', 0 < N → 3 ∣ N → PolynomialRingsNs2040 D g → PolynomialRingsNs2040 D g' → ∃ N', 0 < N' ∧ N ∣ N' ∧ ∀ N'', 0 < N'' → N' ∣ N'' →
    ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ν N (g * g') = submoduleDef_162 β * ν N g * ν N'' g'
  int : ∀ N, 0 < N → 3 ∣ N → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, (∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ν N (submoduleDef_162 γ) = submoduleDef_162 β) ∧
    ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β' ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ν N (submoduleDef_162 β) = submoduleDef_162 (β' * γ)
  coeffAbsSumDef : ∀ δ, ∀ p ∈ D.X, PolynomialRingsNs2040 D δ → submoduleMatrixMatrixDef_2 δ *ᵥ p = p → ∃ δ' h, PolynomialRingsNs2040 D δ' ∧ N.MatrixLinearNs34 D h ∧ h * e.map ofReal = e.map ofReal * h ∧
    (e * submoduleMatrixMatrixDef_2 δ').map ofReal * h = h * (e * submoduleMatrixMatrixDef_2 δ).map ofReal ∧ ∀ N, 0 < N → 3 ∣ N → ∃ κ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N,
      ν N δ = submoduleDef_162 (β * κ) * δ' * submoduleDef_162 κ⁻¹
def IsMatrixLinearExistsPred430 : Prop := ArtinGaloisNs2186 fun {D} k {_} θ => ∀ e (c : CoreArithmeticNs3204 D), IsSubmoduleEqZeroPred6 D e → (∀ i j, c.σ (e i j) = e i j) → c.CombinatoricsGraphNs80 k θ θ →
  (∀ y ∈ D.X, (∃ d : CoreArithmeticNs3204 D, d.σ = c.σ ∧ d.y = y ∧ d.CombinatoricsGraphNs80 k θ θ) ∧ ∃ d : CoreArithmeticNs3204 D, d.σ = c.σ ∧ d.y' = y ∧ d.CombinatoricsGraphNs80 k θ θ) →
  ∃ ν, CombinatoricsGraphNs618 D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → PolynomialRingsNs2040 D g → PolynomialRingsNs2058 D (k * j) f → D.ArtinGaloisNs1316 N (k * j) f' → c.J (k * j) f f' →
    c.J (k * j) (idealIdealDef D (submoduleMatrixMatrixDef_2 g) (k * j) f) (idealIdealDef D (submoduleMatrixMatrixDef_2 (ν N g)) (k * j) f')
def PolynomialRingsNs526 : Prop := ∀ (D : PolynomialRingsNs280) e, IsSubmoduleEqZeroPred6 D e → ∃ N₀, 0 < N₀ ∧ ∀ M ν, 0 < M → 3 ∣ M → CombinatoricsGraphNs618 D e ν →
  (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 (N₀ * M), ν (N₀ * M) (submoduleDef_162 γ) = submoduleDef_162 (β * γ)) → ∃ u : ℕ → CoreArithmeticNs1920 D.n ℤ, MatrixLinearNs774 M (u M) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → MatrixLinearNs774 N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → (∀ a, MatrixLinearNs774 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
      ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)) ∧ (∃ v : CoreArithmeticNs1920 D.n ℤ, MatrixLinearNs774 N (v * u N) 1) ∧
      ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ β : matrixLinearDef_768 D.n, 3 ∣ N → ν N (submoduleDef_162 γ) = submoduleDef_162 β → MatrixLinearNs774 N (u N * γ.1) (β.1 * u N)
def IsMatrixLinearEqPred504 : Prop := F.CanonicalHeights → F.ArtinGaloisNs674 → WittSubspaceNs26 → IsMatrixLinearIffPred124 → MatrixLinearNs1772 → IsFinrankSubmoduleAbsLePred → MatrixStruct62 → IsCoreArithmeticExistsPred514 → IsMatrixLinearExistsPred546 → MatrixLinearNs1976 → IsPolyIdealAbsExistsPred → IsMatrixLinearExistsPred430 → PolynomialRingsNs526 →
  ∀ D : PolynomialRingsNs280, Nonempty D.LinearRecurrenceNs6

end PureShimura.MatrixLinearNs826
