import Proofs.WittSubspace.HPolynomialRingsNs1400
import Proofs.MatrixLinear.MatrixLinearNs206CoreArithmeticNs3798

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties Filter Topology
open MvPolynomial (aeval)
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht discrFinrankLogDef_6 ConvexMeasureNs1494 CombinatoricsGraphNs978 MatrixLinearSizeNs derivDef_10 deriv_eq_lem_18)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open ArtinGaloisNs298.H (PolynomialRingsNs1400 mvpoly_poly_eq_lem_10)

def ArtinGaloisNs2220 {γ ν : Type} [Fintype ν] (Y : ℕ) (κ : γ → ℂ) (x v : ν → ℂ) : Prop := ∃ y : ℂ → ν → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧
  HasDerivAt y v 0 ∧ ∀ f, CoreArithmeticNs3798 Y f → aeval (Sum.elim κ x) f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim κ (y s)) f = 0
def sumDef {ι σ F : Type} [Field F] (y : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) (s : σ) (j : ι) : F :=
  -aeval (y ∘ polynomial_rings_exists_lem_684 I j) (MvPolynomial.pderiv (some s) (P j)) / aeval (y ∘ polynomial_rings_exists_lem_684 I j) (MvPolynomial.pderiv none (P j))
def PolynomialRingsNs1888 : Prop := ∀ (ι σ F : Type) [Fintype ι] [Fintype σ] [Field F] [CharZero F] (Y Z : ℕ) (z : ι → F) (I : σ → ι) P,
  CoreArithmeticNs812 Y Z z I P → ContainsSpecialLinear Y → Fintype.card ι ≤ Y → absDef_436 20 Y ≤ Z → ∃ q : Set (MvPolynomial ι ℤ), (∀ f ∈ q, aeval z f = 0) ∧
    (∀ f, CoreArithmeticNs3798 Y f → aeval z f = 0 → f ∈ q) ∧ (∀ 𝒟, (∀ j, val_iff_lem_160 MvPolynomial.X 𝒟 (MvPolynomial.rename (polynomial_rings_exists_lem_684 I j) (P j)) ∈ q) →
      ∀ f ∈ q, val_iff_lem_160 MvPolynomial.X 𝒟 f ∈ q) ∧ ∀ s, ∀ f ∈ q, ∃ f' ∈ q, ∀ (K : Type) [Field K] (y : ι → K),
      (∀ j, aeval (y ∘ polynomial_rings_exists_lem_684 I j) (MvPolynomial.pderiv none (P j)) ≠ 0) →
        aeval y f' = (∏ j, aeval (y ∘ polynomial_rings_exists_lem_684 I j) (MvPolynomial.pderiv none (P j))) * val_iff_lem_160 y (sumDef y I P s) f
def MatrixLinearStruct230 : Prop := ∀ (γ ν : Type) [Fintype γ] [Fintype ν] (k : AlgClosureLoc10) (X Y : ℕ) (κ : γ → k) (x : ν → k),
  AbelianHeightsNs16 X Y (Sum.elim κ x) → ∀ v ∈ artinGaloisDef_1596 (absDef_436 4 X) κ x, ArtinGaloisNs2220 Y (mvpoly_poly_eq_lem_10 κ) (mvpoly_poly_eq_lem_10 x) (mvpoly_poly_eq_lem_10 v)
def MvpolyPolyHasDerivStruct : Prop := ∀ (ι : Type) [Fintype ι] (k : AlgClosureLoc10) (X Y : ℕ) (z : ι → k) (𝒟 : ι → MvPolynomial ι ℤ) (c : ℂ), AbelianHeightsNs16 X Y z →
  (∀ j, CoreArithmeticNs3798 Y (𝒟 j)) → (fun j => aeval z (𝒟 j)) ∈ submoduleDef_32 (absDef_436 4 X) z → ∀ y : ℂ → ι → ℂ, y 0 = mvpoly_poly_eq_lem_10 z →
  (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt y (fun j => c * aeval (y s) (𝒟 j)) s) →
    ∀ f, CoreArithmeticNs3798 Y f → aeval z f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (y s) f = 0
variable {g r M : ℕ}
def IsMatrixLinearExistsPred350 (N : ℕ) (T : ArtinGaloisNs1088 (g + r)) (c₀ : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) : Prop := ∀ v : tensorLiouvilleDef_74 g r M → ℂ,
  ArtinGaloisNs2220 N (fun o : Option (MatrixLinearNs1568 g M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) (artin_galois_eq_lem_56 M (c₀ none) (tau_2 T)))
    (fun p => OptimalSubvarieties.co M T p / OptimalSubvarieties.co M T (p.1, c₀ p.1)) v →
  ∃ Δ : ArtinGaloisNs1088 (g + r), Δ.IsSymm ∧ tau_2 Δ = 0 ∧ ∀ p, v p = derivDef_10 M (tau_2 T) (c₀ p.1) (coeff_exists_lem_24 T p.1) (coeff_exists_lem_24 Δ p.1) p.2
def IsSubmoduleNeZeroPred : Prop := ∀ g M, ConvexMeasureSitesNs 7 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∀ T ∈ absDef_574 g r, ∀ c₀ : complexAnalyticDef_96 r → MatrixLinearNs1568 g M,
  (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) → IsMatrixLinearExistsPred350 (E 10 R) T c₀
def IsSubmodulePropPred2 {ν : Type} {k : AlgClosureLoc10} [NumberField k] (W : Submodule k (ν → k)) (x : ν → k) (schemes_curves_prop_lem_1272 : ValuationSubring ℂ → Prop)
    (Y : ℝ) : Prop := ∀ (τ : Type) [Fintype τ] (ρ a n : ℕ) (d : Fin ρ → ν → k) (matrixLinearDef_900 : ν → Bool) (t : τ → k) (y y' : k),
  0 < a → ρ = Module.finrank k W → (∀ i, d i ∈ W) → y' ≠ 0 →
  (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, matrixLinearDef_900 j = true → x j ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
      (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ schemes_curves_prop_lem_1272 O → v (x j) = 1) ∧ ∀ E R, ArtinGaloisLocNs v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
      MatrixLinearNs2886 v (core_arithmetic_iff_lem_702 matrixLinearDef_900 x d) (IsArtinGaloisLtPred98 v matrixLinearDef_900 x) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) → absSumDef_22 (y / y') ≤ a * Y + n * (ht t + 1)

abbrev MatrixLinearNs774 (M : ℕ) (T : ArtinGaloisNs1088 (g + r)) := {c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M // ∀ o, OptimalSubvarieties.co M T (o, c o) ≠ 0}
instance (T : ArtinGaloisNs1088 (g + r)) : Fintype (MatrixLinearNs774 M T) := Fintype.ofFinite _
structure CoreArithmeticNs2664 (g r M : ℕ) (k : AlgClosureLoc10) (X α : Type) where
  T : ArtinGaloisNs1088 (g + r)
  c₀ : MatrixLinearNs774 M T
  e : X → complexAnalyticDef_96 r → ℤ
  𝒟 : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M
  W : MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M
  a : α → k
  ζ : k
  u : MatrixLinearNs1568 g M → k
  x : MatrixLinearNs774 M T × (tensorLiouvilleDef_74 g r M ⊕ X) → k
  A : complexAnalyticDef_96 r → MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → k
  schemes_curves_prop_lem_1272 : ValuationSubring ℂ → Prop
namespace CoreArithmeticNs2664
variable {k : AlgClosureLoc10} {X α : Type} [Fintype X] [Fintype α] (D : CoreArithmeticNs2664 g r M k X α)
abbrev matrixLinearDef_1086 := MatrixLinearNs774 M D.T × (tensorLiouvilleDef_74 g r M ⊕ X)
abbrev Φ := MatrixLinearNs774 M D.T × X
def PolynomialRingsStruct14 : α ⊕ Option (Fin 4 × MatrixLinearNs1568 g M) → k := Sum.elim D.a (core_arithmetic_eq_lem_13294 D.ζ D.u 0 0)
def towerBound (v : D.matrixLinearDef_1086 → k) (p : tensorLiouvilleDef_74 g r M) : k := ∑ c, D.A p.1 p.2 c * v (D.c₀, .inl (p.1, c))
def artin_galois_prop_of_ideal_lem_22 (v : D.matrixLinearDef_1086 → k) (j : D.Φ) : k := (D.x (j.1, .inr j.2))⁻¹ * v (j.1, .inr j.2)
def absDef_14 (δ : D.matrixLinearDef_1086 → k) (φ : D.Φ → k) (c : MatrixLinearNs774 M D.T) (χ : X) : k := φ (c, χ) - ∑ o, D.e χ o *
  aeval (core_arithmetic_eq_lem_13294 D.ζ D.u (fun b => D.towerBound δ (o, b)) fun b => D.x (c, .inl (o, b))) (D.W (c.1 o))
def MatrixLinearNs1736 (v : D.matrixLinearDef_1086 → k) (Δ : ArtinGaloisNs1088 (g + r)) : Prop := Δ.IsSymm ∧ tau_2 Δ = 0 ∧ ∀ c : MatrixLinearNs774 M D.T,
  (∀ p, (v (c, .inl p) : ℂ) = derivDef_10 M (tau_2 D.T) (c.1 p.1) (coeff_exists_lem_24 D.T p.1) (coeff_exists_lem_24 Δ p.1) p.2) ∧
  ∀ χ, (D.artin_galois_prop_of_ideal_lem_22 v (c, χ) : ℂ) = ∑ o, D.e χ o * matrixDef_200 M D.T Δ (c.1 o) o 0 0
def IsSubmoduleExistsPred90 (v : AbsoluteValue k ℝ) (c : MatrixLinearNs774 M D.T) : Prop := ∀ p, v (D.x (c, .inl p)) ≤ 1
structure ConvexMeasureSitesNs2 (N : ℕ) : Prop where
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear N
  card : 2 * Fintype.card D.matrixLinearDef_1086 + Fintype.card (α ⊕ MatrixLinearNs1620 g r M X) ≤ N
  mem : D.T ∈ absDef_574 g r
  ζ : (D.ζ : ℂ) = MatrixLinearNs1842.hasDerivDef_8 M
  u : ∀ c, (D.u c : ℂ) = artin_galois_eq_lem_56 M (D.c₀.1 none) (tau_2 D.T) c
  x : ∀ c j, (D.x (c, j) : ℂ) = mvpolyPolySuppDef_90 c.1 D.e D.T j
  idealSubmoduleDef : ArtinGaloisNs2104 (tau_2 D.T) (D.c₀.1 none) D.𝒟 D.W
  sq : ∀ c, PolynomialRingsNs1400 N (D.W c) ∧ ∀ a b, PolynomialRingsNs1400 N (D.𝒟 c a b)
  e : ∀ χ, ∑ o, D.e χ o = 0 ∧ ∀ o, (D.e χ o).natAbs ≤ N
  cons : ∃ (n : ℤ) (s : Finset (CombinatoricsGraphNs978 r)) (b : CombinatoricsGraphNs978 r → X), n ≠ 0 ∧ n.natAbs ≤ N ∧
    ∀ χ o, n * D.e χ o = ∑ μ ∈ s, D.e χ (some μ) * D.e (b μ) o
  A : ∀ o w b, derivDef_10 M (tau_2 D.T) (D.c₀.1 none) 0 w b = ∑ c, D.A o b c * derivDef_10 M (tau_2 D.T) (D.c₀.1 o) (coeff_exists_lem_24 D.T o) w c
  tan : IsMatrixLinearExistsPred350 N D.T D.c₀.1
  om : ∀ (v : AbsoluteValue k ℝ) E c o, ArtinGaloisLocNs v E → v 2⁻¹ ≤ E → (∀ b, v (D.u b) ≤ E ∧ v (D.u b)⁻¹ ≤ E) → D.IsSubmoduleExistsPred90 v c →
    ∃ A : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → k, (∀ a b, v (A a b) ≤ E ^ N) ∧
      ∀ w b, derivDef_10 M (tau_2 D.T) (D.c₀.1 none) 0 w b = ∑ a, A b a * derivDef_10 M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o) w a
  tor : ∀ (v : AbsoluteValue k ℝ) c χ (O : ValuationSubring ℂ), D.IsSubmoduleExistsPred90 v c → (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ D.schemes_curves_prop_lem_1272 O →
    v (D.x (c, .inr χ)) = 1
  par : ∀ (Δ : ArtinGaloisNs1088 (g + r)) (S : ArtinGaloisNs1088 r), Δ.IsSymm → tau_2 Δ = 0 → S.IsSymm →
    (∀ f, CoreArithmeticNs3798 N f → aeval (Sum.elim (mvpoly_poly_eq_lem_10 D.a) (mvpolyPolySuppDef_90 D.c₀.1 D.e D.T)) f = 0 →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (mvpoly_poly_eq_lem_10 D.a) (mvpolyPolySuppDef_90 D.c₀.1 D.e (abs_ne_zero_of_mvpoly_poly_lem_22 D.T Δ S s))) f = 0) →
    ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), mvpolyPolySuppDef_90 D.c₀.1 D.e (abs_ne_zero_of_mvpoly_poly_lem_22 D.T Δ S s) j = mvpolyPolySuppDef_90 D.c₀.1 D.e D.T j
end CoreArithmeticNs2664
def ArtinGaloisNs2186 (P : ∀ {g r M : ℕ} {k : AlgClosureLoc10} [NumberField k] {X α γ : Type} [Fintype X] [Fintype α] [Fintype γ],
    CoreArithmeticNs2664 g r M k X α → ℕ → (γ → k) → Prop) : Prop := ∀ g r M (k : AlgClosureLoc10) [NumberField k] (X α γ : Type) [Fintype X] [Fintype α]
  [Fintype γ] (D : CoreArithmeticNs2664 g r M k X α) N (κ : γ → k), D.ConvexMeasureSitesNs2 N → Set.range D.PolynomialRingsStruct14 ⊆ Set.range κ → P D N κ
def IsMatrixLinearExistsPred460 : Prop := ArtinGaloisNs2186 fun D N κ => ∀ X Y, N ≤ X → AbelianHeightsNs16 X Y (Sum.elim κ D.x) → ∀ v ∈ artinGaloisDef_1596 (absDef_436 4 X) κ D.x, ∃ Δ, D.MatrixLinearNs1736 v Δ
def IsCardLePred50 : Prop := ArtinGaloisNs2186 fun {_ _ _ k} _ {_ _ γ} _ _ _ D N κ => ∀ (γ' : Type) [Fintype γ'] (κ' : γ' → k) Y δ Δ φ, N ≤ Y →
  Fintype.card γ ≤ Y → δ ∈ artinGaloisDef_1596 Y κ D.x → D.MatrixLinearNs1736 δ Δ → Set.range κ ∪ Set.range (D.towerBound δ) ⊆ Set.range κ' →
  Sum.elim (0 : D.matrixLinearDef_1086 → k) φ ∈ artinGaloisDef_1596 (absDef_436 9 Y) κ' (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 δ)) →
    (fun j : D.matrixLinearDef_1086 => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2) ∈ artinGaloisDef_1596 Y κ D.x
def IsSumExistsPred26 : Prop := ArtinGaloisNs2186 fun {_ r M _} _ {_ _ _} _ _ _ D N κ => ∀ δ Δ φ, D.MatrixLinearNs1736 δ Δ → Set.range (D.towerBound δ) ⊆ Set.range κ →
  Sum.elim δ φ ∈ artinGaloisDef_1596 (absDef_436 9 N) κ (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 δ)) → ∃ S : ArtinGaloisNs1088 r, S.IsSymm ∧ ∀ c χ, (D.absDef_14 δ φ c χ : ℂ) =
    ∑ o, D.e χ o * (deriv_eq_lem_18 M (tau_2 D.T) (D.c₀.1 none) 0 (coeff_exists_lem_24 Δ o) + 2 * Real.pi * I * (2 * primeDef S o))
def IsPolynomialRingsEqPred1350 : Prop := ArtinGaloisNs2186 fun D N κ => ∀ X Y δ Δ φ, absDef_436 9 N ≤ X → AbelianHeightsNs16 X Y (Sum.elim κ (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 δ))) → D.MatrixLinearNs1736 δ Δ →
  Set.range (D.towerBound δ) ∪ Set.range (D.absDef_14 δ φ D.c₀) ⊆ Set.range κ →
  Sum.elim δ φ ∈ artinGaloisDef_1596 (absDef_436 4 X) κ (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 δ)) → δ = 0
def CoreArithmeticNs2664.PolynomialRingsNs852 {k : AlgClosureLoc10} {X α : Type} (D : CoreArithmeticNs2664 g r M k X α) {ρ : ℕ} (d : Fin ρ → D.matrixLinearDef_1086 → k) : Prop :=
  ∃ I : Fin ρ → tensorLiouvilleDef_74 g r M, (Matrix.of fun j i => D.towerBound (d i) (I j)) = 1
def ArtinDedekindLSeries : Prop := ArtinGaloisNs2186 fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.matrixLinearDef_1086 → k)) (Y : ℝ), W ≠ ⊥ →
  (∀ v ∈ W, ∃ Δ, D.MatrixLinearNs1736 v Δ) → IsSubmodulePropPred2 W D.x D.schemes_curves_prop_lem_1272 Y → ht κ + 1 ≤ Y →
  (∃ δ ∈ W, δ ≠ 0 ∧ D.towerBound δ = 0 ∧ D.absDef_14 δ 0 D.c₀ = 0 ∧ ht (D.artin_galois_prop_of_ideal_lem_22 δ) ≤ absDef_436 9 N * Y) ∨ ∃ (ρ : ℕ) (d : Fin (ρ + 1) → D.matrixLinearDef_1086 → k),
    ρ + 1 = Module.finrank k W ∧ (∀ i, d i ∈ W) ∧ D.PolynomialRingsNs852 d ∧ ht (D.towerBound (d 0)) ≤ absDef_436 9 N * Y
def MatrixLinearStruct122 : Prop := ArtinGaloisNs2186 fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.matrixLinearDef_1086 ⊕ D.Φ → k)) (Y : ℝ) ρ
  (d : Fin (ρ + 1) → D.matrixLinearDef_1086 → k) (φ : Fin (ρ + 1) → D.Φ → k), ρ + 1 = Module.finrank k W →
  (∀ i, Sum.elim (d i) (φ i) ∈ W ∧ ∃ Δ, D.MatrixLinearNs1736 (d i) Δ) → D.PolynomialRingsNs852 d → Set.range (D.towerBound (d 0)) ⊆ Set.range κ →
  (∀ c, D.absDef_14 (d 0) (φ 0) c = D.absDef_14 (d 0) (φ 0) D.c₀) → IsSubmodulePropPred2 W (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 (d 0))) D.schemes_curves_prop_lem_1272 Y → ht κ + 1 ≤ Y →
    ht (D.absDef_14 (d 0) (φ 0) D.c₀) ≤ absDef_436 9 N * Y
def IsPolynomialRingsLePred174 : Prop := ArtinGaloisNs2186 fun {_ _ _ k} _ {_ _ _} _ _ _ D N _ => ∀ t, ConvexMeasureNs1494 k D.schemes_curves_prop_lem_1272 t →
  ht D.x ≤ E 3 N * (ht D.PolynomialRingsStruct14 + (discrFinrankLogDef_6 k + t + Module.finrank ℚ k))
def IsMatrixLinearEqPred862 : Prop := IsPolynomialRingsLePred174 → IsMvpolyPolyFinrankLePred4

end ArtinGaloisNs298.MatrixLinearNs206
