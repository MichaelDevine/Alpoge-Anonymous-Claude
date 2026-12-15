import Proofs.MatrixLinear.SchemesCurvesNsPrime258

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open CoreArithmeticNs3762 (ArtinGaloisNs3002 Eqv WittSubspaceNs24 IsFinrankEqZeroPred ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)

def CoreArithmeticNs1070 {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (p : ℕ) : Prop := (∀ β ∈ 𝓗, β⁻¹ ∈ 𝓗 ∧ (∀ γ ∈ Γ, γ * β ∈ 𝓗) ∧
  ∃ γ ∈ Γ, β⁻¹ * γ * β ∉ Γ) ∧ ∃ S : Finset G, S.card ≤ p + 1 ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def AbsStruct106 : Prop := IsArtinGaloisEqPred2076 fun T m _ V p _ _ _ _ r _ => T.IsCompactAbsExistsPred2 → m.IsDiffMatrixExistsPred6 V → ∀ 𝓗, CoreArithmeticNs1070 m.Γ 𝓗 p → ∀ δ ∈ 𝓗, ∀ (s : ℂˣ) x, s.1 ∈ AlgebraicNumbers →
  V.valuation (s.1 * p ^ T.k) = 1 → PolynomialRingsNs1906 m m V s δ x → (∃ Φ φ, CombinatoricsGraphNs812 p s δ Φ r r φ) ∧ ∀ N ≤ m.Γ, (N.subgroupOf m.Γ).Normal →
    ¬ p ∣ N.relIndex m.Γ → ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ N, β⁻¹ * γ * β' ∈ m.Γ
def IsPrimeZmodExistsPred14 : Prop := ∀ (n p : ℕ) (κ B B' : CoreArithmeticNs1920 n ℤ) (x : IsPolynomialRingsEqPred490 n (ZMod p)), p.Prime → p ≠ 2 → κᵀ = κ →
  (∀ A ∈ ({B, B'} : Set (CoreArithmeticNs1920 n ℤ)), MatrixLinearNs774 (p ^ 2) (Aᵀ * κ * A) 0 ∧ ∃ u, u ≠ 0 ∧ A.map Int.cast = vecMulVec x u) → MatrixLinearNs774 (p ^ 2) (Bᵀ * κ * B') 0
def IsFinrankSubmodulePrimeExistsPred : Prop := ∀ (n p : ℕ) [Fact p.Prime] (κ : CoreArithmeticNs1920 n (ZMod p)) (W : Submodule (ZMod p) (IsPolynomialRingsEqPred490 n (ZMod p))), p ≠ 2 → κᵀ = κ →
  Module.finrank (ZMod p) W ≤ 3 → (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ κ *ᵥ y = 0) → x = 0) → (∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → x ⬝ᵥ κ *ᵥ x = 0 →
    x ⬝ᵥ κ *ᵥ y = 0 → y ⬝ᵥ κ *ᵥ y = 0 → ∃ c : ZMod p, y = c • x) ∧ ∃ S : Finset (IsPolynomialRingsEqPred490 n (ZMod p)), S.card ≤ p + 1 ∧
      ∀ y ∈ W, y ⬝ᵥ κ *ᵥ y = 0 → y ≠ 0 → ∃ x ∈ S, ∃ c : ZMod p, y = c • x
structure ArtinGaloisNs2632 (D : PolynomialRingsNs280) (𝔱 : MatrixLinearNs1520 D.n) where
  r : ℕ
  e : Module.Basis (Fin r × Fin 3) ℂ (IsPolynomialRingsEqPred490 D.n ℂ)
  alg : ∀ i j, IsAlgebraic ℚ (e i j)
  tor : ∀ σ, e (σ, 1) ∈ core_arithmetic_le_lem 𝔱
  wt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i
  ω : CoreArithmeticNs1920 D.n ℤ
  a : Fin r → ℂ
  cen : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧ ∀ i, ω.map Int.cast *ᵥ e i = a i.1 • e i
  J : Fin (matrixLinearDef_510 D.L D.y₀) ↪ Fin r
  matrix_linear_eq_lem_1488 : Complex.I • mvpoly_poly_eq_lem_10 D.y₀ = ∑ j, e (J j, 1)
def One (D : PolynomialRingsNs280) (𝔱 : MatrixLinearNs1520 D.n) : Prop := ContainsSpecialLinear D D.y₀ 𝔱 ∧ IsFinrankEqZeroPred D.y₀ 𝔱 ⊤
def IsPolySeparableInjExistsPred : Prop := ∀ D 𝔱, One D 𝔱 → Nonempty (ArtinGaloisNs2632 D 𝔱)
def IsSubmoduleLtPred : Prop := ∀ (D : PolynomialRingsNs280) M, 0 < M → 3 ∣ M → D.CoreArithmeticNs236 ⊤ D.y₀ → ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (submoduleDef_162 '' (D.core_arithmetic_eq_of_matrix_lem_476 M : Set (matrixLinearDef_768 D.n)))
def ArtinGaloisNs2632.H {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} (ρ : ArtinGaloisNs2632 D 𝔱) (V : ValuationSubring ℂ) (p M : ℕ) (σ : Fin ρ.r) : Set (CoreArithmeticNs1920 D.n ℚ) :=
  {β | ArtinGaloisNs3002 D D p β ∧ Eqv p M β 1 ∧ Commute β (matrixMatrixDef_106 ρ.ω) ∧ (∀ i j, ((ρ.ω.map Int.cast - ρ.a σ • 1) * coeff_deg_sum_mem_lem β : CoreArithmeticNs1920 D.n ℂ) i j ∈ V) ∧ ∃ i j, coeff_deg_sum_mem_lem β i j ∉ V}
def ConvexMeasureNs918 : Prop := ∀ D 𝔱 (ρ : ArtinGaloisNs2632 D 𝔱) M, 0 < M → 3 ∣ M → D.CoreArithmeticNs236 ⊤ D.y₀ → IsPrimeValExistsPred4 fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* CoreArithmeticNs1920 D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, μ g = matrixMatrixDef_106 γ.1) → (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_106 γ.1 ∈ Set.range μ) →
      CoreArithmeticNs1070 Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → ArtinGaloisNs3002 D D d η → η * η' = 1 → Commute η (matrixMatrixDef_106 ρ.ω) →
    WittSubspaceNs24 ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def ComplexAnalyticNs36 (P : ∀ (D : PolynomialRingsNs280) (𝔱 : MatrixLinearNs1520 D.n) (_ : ArtinGaloisNs2632 D 𝔱) (_ : ℕ) (T : CombinatoricsGraphNs618), ArtinGaloisNs300 T D → T.MatrixLinearNs1644 → Prop) : Prop :=
  ∀ D 𝔱 ρ (C : D.LinearRecurrenceNs6) M T o m, One D 𝔱 → 0 < M → 3 ∣ M → Is o 1 C M m → P D 𝔱 ρ M T o m
def IsExpMonoSuppEventuallyPred : Prop := ComplexAnalyticNs36 fun _ _ _ _ _ _ m => IsPrimeValExistsPred4 fun _ V => m.IsDiffMatrixExistsPred6 V
def IsArtinGaloisExistsPred582 : Prop := ComplexAnalyticNs36 fun D _ ρ _ T o m => ∃ x, o.pr x = D.y₀ ∧ m.WittSubspaceNs42 AlgebraicNumbers x ∧ ∀ d f, T.PolynomialRingsNs64 d f →
  (∀ g, Commute (o.mat g) (matrixMatrixDef_106 ρ.ω) → T.ev (g • x) f = 0) → f = 0
def IsMatrixLinearExistsPred460 : Prop := ComplexAnalyticNs36 fun D 𝔱 ρ _ T o m => ∀ x, o.pr x = D.y₀ → ∃ v, coreArithmeticDef_830 m x v ∧ ∀ δ, (∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) →
  ∃ (s : ℂˣ) (l : Fin ρ.r → ℂ), (∀ σ, coeff_deg_sum_mem_lem (o.mat δ) *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0)) ∧ s.1 * (∏ j, l (ρ.J j)) ^ T.k = 1 ∧
    s • δ • x = x ∧ (∀ Φ, PolynomialRingsNs1260 s δ Φ → ∀ i f, v i (Φ f) = l (ρ.J (i.cast o.can.2)) * v i f) ∧
      ∀ δ', (∀ a ∈ 𝔱, o.mat δ' *ᵥ a = a) → Commute δ δ'
def PolynomialRingsNs1868 : Prop := ComplexAnalyticNs36 fun D 𝔱 ρ M T o m => ∃ (K : IntermediateField ℚ ℂ) (d : ℕ) (x : T.X), FiniteDimensional ℚ K ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ m.WittSubspaceNs42 K x ∧ IsPrimeValExistsPred4 fun p V => ArtinGaloisNs636 m V p ∧ m.IsDiffMatrixExistsPred6 V ∧ m.ArtinGaloisNs1088 V x ∧ (∀ σ, CoreArithmeticNs1070 m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    ((∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1) → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), ConvexMeasureNs1340 r →
      (∀ j, WittSubspaceNs24 ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, ConvexMeasureNs1988 p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (zmodZmodDef_140 m V j) / r (zmodZmodDef_140 m V l)) = (r (zmodZmodDef_140 m V j) / r (zmodZmodDef_140 m V l)) ^ p)
def matrix_linear_eq_lem_5062 : Prop := IsArtinGaloisExistsPred296 → cardSumZmodDef → IsMatrixLinearExistsPred592 → IsMatrixLinearEqZeroPred14 → IsSubmoduleAbsExistsPred60 → AbsStruct106 → ConvexMeasureNs918 → IsExpMonoSuppEventuallyPred → IsArtinGaloisExistsPred582 → IsMatrixLinearExistsPred460 → PolynomialRingsNs1868

end PureShimura.SchemesCurvesNs
