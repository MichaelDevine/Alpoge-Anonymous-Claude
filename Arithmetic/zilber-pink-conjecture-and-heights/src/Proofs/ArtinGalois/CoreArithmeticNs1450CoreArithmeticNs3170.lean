import Proofs.ArtinGalois.PolynomialRingsNs1684ArtinGaloisNs2550
import Proofs.ArtinGalois.TopCoreArithmeticNs2402

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1450
open Matrix Complex PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 Eqv ConvexMeasureSitesNs val_iff_lem_8 CoreArithmeticNs24 IsMvpolyPolyExistsPred54 val_iff_lem_160 ArtinGaloisNs1828)

variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {p n : ℕ} (v : ArtinGaloisNs2550 p)
def CoreArithmeticNs3170 (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = val_iff_lem_8 C v y ^ T.card) ∧
  ∀ i j (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (C.θ 3 y i / C.θ 3 y j - q) < ε
structure PolynomialRingsNs1332 (r₀ : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (γ : ℕ → CoreArithmeticNs1920 D.n ℤ) (c E e : ℕ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (w : ℕ → matrixLinearDef_768 D.n) (𝔱 : MatrixLinearNs1520 D.n)
    (δ₀ δ : CoreArithmeticNs1920 D.n ℚ) : Prop where
  tor : D.ConvexMeasureNs1540 𝔱 x ∧ (∀ b, b ∈ 𝔱 ↔ ∀ a ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, CoreArithmeticNs3878 N δ₀
  sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
  core_arithmetic_ne_zero_lem_468 : ∀ M, ConvexMeasureSitesNs p M → w M ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ ∀ M', ConvexMeasureSitesNs p M' → M ∣ M' → MatrixLinearNs774 M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, CoreArithmeticNs3878 N δ) ∧ CoreArithmeticNs3878 (p ^ E) (δ ^ e) ∧
    IsIntegral ℤ ((p : ℚ) ^ c • δ) ∧ ∀ M, ConvexMeasureSitesNs p M → Eqv p M (matrixMatrixDef_106 (w M).1 * δ ^ e) (matrixMatrixDef_106 (γ M ^ (c * e) * (w M).1))
  one : ∀ j : ℕ, ∃ (d : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), d.Coprime (3 * r₀) ∧ let M := (3 * r₀) ^ (j + 1)
    (d : ℚ) • (matrixMatrixDef_106 (w M).1 * δ - matrixMatrixDef_106 (γ M ^ c * (w M).1)) = (M : ℚ) • matrixMatrixDef_106 A
  step : ∀ M, ConvexMeasureSitesNs p M → CoreArithmeticNs24 C v E M y (arithmeticAction (w M) x) ∧ CoreArithmeticNs24 C v E M (arithmeticAction (w M) x) y
  fix : ∀ M, ConvexMeasureSitesNs p M → ∀ a, submoduleDef_248 a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
section
variable (D : PolynomialRingsNs280) (r₀ : ℕ) [Fact r₀.Prime]
def MatrixLinearNs2588 (h : IsPolynomialRingsEqPred490 D.n ℚ_[r₀]) : Prop :=
  ∃ s : Finset ℤ, Polynomial.aeval (ad D.L ℚ_[r₀] h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def ContainsSpecialLinear (U₀ : MatrixLinearNs1520 D.n) : Prop := ∀ a : IsPolynomialRingsEqPred490 D.n ℚ_[r₀], (minpoly ℚ_[r₀] (ad D.L ℚ_[r₀] a)).Separable →
  (∀ x ∈ U₀, ad D.L ℚ_[r₀] a *ᵥ (fun i => (x i : ℚ_[r₀])) ∈
    Submodule.span ℚ_[r₀] ((fun (x : IsPolynomialRingsEqPred490 D.n ℚ) i => (x i : ℚ_[r₀])) '' (U₀ : Set (IsPolynomialRingsEqPred490 D.n ℚ)))) →
  ∃ h h', MatrixLinearNs2588 D r₀ h ∧ MatrixLinearNs2588 D r₀ h' ∧ ad D.L ℚ_[r₀] h *ᵥ a = 0 ∧
    (∀ b b', ad D.L ℚ_[r₀] h *ᵥ b = 0 → ad D.L ℚ_[r₀] h *ᵥ b' = 0 → ad D.L ℚ_[r₀] b *ᵥ b' = 0) ∧
    ∀ b, ad D.L ℚ_[r₀] a *ᵥ b = 0 ↔ ad D.L ℚ_[r₀] h' *ᵥ b = 0
def CoreArithmeticNs3798 (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ U₀, D.ConvexMeasureNs1540 U₀ y ∧ ContainsSpecialLinear D r₀ U₀
end
def IsPrimeExistsPred156 : Prop := ∀ D U₀, Top.ArtinGaloisNs1640 D U₀ → ∃ (r₀ : ℕ) (_ : Fact r₀.Prime), 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ matrixLinearDef_666 U₀ → CoreArithmeticNs3798 D r₀ y
def MatrixLinearNs2330 (r₀ : ℕ) (γ : ℕ → CoreArithmeticNs1920 D.n ℤ) (t : IsPolynomialRingsEqPred490 D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : IsPolynomialRingsEqPred490 D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ a - a) i ∧
    (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ b - b) i) → ∀ i, (r₀ : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def IsArtinGaloisEqPred1820 (S : WittSubspaceNs1120) : Prop := ∀ (D : PolynomialRingsNs280) σ y u U, (S.C D).SchemesCurvesNs244 σ y y u → D.ConvexMeasureNs1540 U y → CombinatoricsGraphNs26 u U U
def IsPrimeExistsPred8 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : ArtinGaloisNs2550 p) y γ, CoreArithmeticNs3798 D r₀ y → MatrixLinearNs774 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → CoreArithmeticNs3170 (S.C D) v y → (S.C D).SchemesCurvesNs244 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ val_iff_lem_160 c p ∧ IsMvpolyPolyExistsPred54 p (p ^ c') γ w δ
def IsConvexMeasureEqPred220 (S : WittSubspaceNs1120) : Prop := IsDedekindZetaDiffOnDiffExistsPred → ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), CoreArithmeticNs3798 D r₀ y → (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → D.ConvexMeasureNs1540 U y → D.SchemesCurvesNs30 U B →
  (∀ i, |t i| ≤ B) → submoduleDef_248 t ∈ U → (∀ a ∈ U, ad D.L ℚ (submoduleDef_248 t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : ArtinGaloisNs2550 p) γ, ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).SchemesCurvesNs244 v.σ y y γ → MatrixLinearNs774 r₀ (γ r₀) 1 → MatrixLinearNs2330 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ val_iff_lem_160 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        PolynomialRingsNs1684.Sub p E U t y x γ w 𝔱
def IsMvpolyPolySubmoduleExistsPred24 (S : WittSubspaceNs1120) : Prop := ∀ D y k, (S.C D).ArtinGaloisNs846 k y → ∀ l (v : ArtinGaloisNs2550 l), ∃ (s : ℕ) (Z : Fin s → IsPolynomialRingsEqPred490 D.n ℂ) (g : CoreArithmeticNs1920 D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 (D.submoduleDef_14 y) : Set (IsPolynomialRingsEqPred490 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : CoreArithmeticNs1920 D.n ℚ) (Q : MvPolynomial (Fin D.n × Fin D.n) ℂ),
    (∀ a, A *ᵥ a ∈ Submodule.span ℚ {b | ∃ x ∈ D.submoduleDef_14 y, ∃ x' ∈ D.submoduleDef_14 y, b = ad D.L ℚ x *ᵥ x'}) →
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).SchemesCurvesNs244 σ y y u → Filter.Tendsto (fun j => v.ν (MvPolynomial.eval
      (fun i => ((matrixMatrixDef_106 (u (l ^ j)) * A) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval (fun i =>
      (g * (1 + (z - 1) • D.mvpoly_poly_coeff_ne_zero_lem y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * A.map (Rat.cast : ℚ → ℂ)) i.1 i.2) Q = 0

variable {l : ℕ} (H : ArtinGaloisNs1828 n l) (Ψ : Set (Fin l → ℤ)) {R : Type} [CommRing R]
def MatrixLinearNs770 (A : Subring R) : Submonoid (CoreArithmeticNs1920 n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧
  u⁻¹.1 ∈ A ∧ g = H.tensorPower lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def ConvexMeasureNs1968 (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : CoreArithmeticNs1920 n R) : Prop :=
  ∃ k ∈ MatrixLinearNs770 H Ψ A, ∃ k' ∈ MatrixLinearNs770 H Ψ A, b = k * H.tensorPower μ ϖ * k'
def IsAbsIffPred30 (A : Subring R) (ϖ : Rˣ) (lam : Fin l → ℤ) (k : CoreArithmeticNs1920 n R) : Prop :=
  k ∈ MatrixLinearNs770 H Ψ A ∧ H.tensorPower (-lam) ϖ * k * H.tensorPower lam ϖ ∈ MatrixLinearNs770 H Ψ A
def Loc (Q : ∀ {n l : ℕ} (_ : ArtinGaloisNs1828 n l) (_ : Set (Fin l → ℤ)) (_ : ℕ) (F : Type) [Field F], ValuationSubring F → Fˣ → Prop) :
    Prop := ∀ n l (H : ArtinGaloisNs1828 n l) (Ψ : AddSubgroup (Fin l → ℤ)),
  (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨ H.wt i = 0) → (matrix_linear_mem_lem_2370 H.L ℚ).det ≠ 0 →
  (∀ f : Fin n → ℤ, (∀ i j k, H.L.c i k j ≠ 0 → f k = f i + f j) → ∃ lam, ∀ i, f i = H.wt i ⬝ᵥ lam) →
  ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
    IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
    Q H Ψ c F O ϖ
def IsDiffDerivInjEventuallyPred : Prop := Loc fun H Ψ _ _ _ O ϖ => ∀ μ lam b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ConvexMeasureNs1968 H Ψ O.toSubring μ ϖ b →
  ConvexMeasureNs1968 H Ψ O.toSubring μ ϖ (H.tensorPower (-lam) ϖ * b * H.tensorPower lam ϖ) → ∃ μ' k₀ k k',
    (∃ w ∈ MatrixLinearNs770 H Ψ O.toSubring, ∀ u, w * H.tensorPower μ u = H.tensorPower μ' u * w) ∧ IsAbsIffPred30 H Ψ O.toSubring ϖ lam k₀ ∧
    IsAbsIffPred30 H Ψ O.toSubring ϖ (lam + μ') k ∧ IsAbsIffPred30 H Ψ O.toSubring ϖ lam k' ∧ b = k₀ * k * H.tensorPower μ' ϖ * k'
def IsPolyNatDegExistsPred : Prop := Loc fun H Ψ c F _ O ϖ => ∀ lam k, IsAbsIffPred30 H Ψ O.toSubring ϖ lam k → ∃ B : CoreArithmeticNs1920 _ (Polynomial F),
  (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ (B.map (Polynomial.eval 1)).IsDiag ∧
    IsAbsIffPred30 H Ψ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) lam B
def IsDetPrimeZmodExistsPred : Prop := ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → ∀ G : Subgroup (GL (Fin 2) (ZMod p)),
  (∀ g : GL (Fin 2) (ZMod p), g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : ZMod p, (h.1 - a • (1 : CoreArithmeticNs1920 2 (ZMod p))).det ≠ 0) → G = ⊤

end PureShimura.CoreArithmeticNs1450
