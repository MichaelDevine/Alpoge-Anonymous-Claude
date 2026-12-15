import Proofs.ZetaLSeries.PureShimuraPolynomialRingsNs6

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1684
open Matrix Complex PolynomialRingsNs280

structure ArtinGaloisNs2550 (p : ℕ) where
  ν : AbsoluteValue ℂ ℝ
  σ : ℂ ≃+* ℂ
  sum_le_lem_288 : IsNonarchimedean ν
  hp : p.Prime ∧ ν p = (p : ℝ)⁻¹
  fr : ∀ a, ν (σ a) = ν a ∧ (ν a ≤ 1 → ν (σ a - a ^ p) < 1)
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {p n : ℕ} (v : ArtinGaloisNs2550 p)
def submoduleMatrixMatrixDef_2 (α : CoreArithmeticNs1920 n ℚ) : CoreArithmeticNs1920 n ℝ := α.map Rat.cast
def matrixMatrixDef_106 (A : CoreArithmeticNs1920 n ℤ) : CoreArithmeticNs1920 n ℚ := A.map Int.cast
def CoreArithmeticNs3878 (N : ℕ) (α : CoreArithmeticNs1920 n ℚ) : Prop := 0 < N ∧ α.det ≠ 0 ∧ ∃ A B, matrixMatrixDef_106 A = (N : ℚ) • α ∧ matrixMatrixDef_106 B = (N : ℚ) • α⁻¹
def Eqv (p M : ℕ) (α β : CoreArithmeticNs1920 n ℚ) : Prop := ∃ (j : ℕ) (A : CoreArithmeticNs1920 n ℤ), (p : ℚ) ^ j • (α - β) = (M : ℚ) • matrixMatrixDef_106 A
def ConvexMeasureSitesNs (p M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M.Coprime p
def val_iff_lem_8 (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := ⨆ i, v.ν (C.θ 3 y i)
def CoreArithmeticNs3170 (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = val_iff_lem_8 C v y ^ T.card) ∧
  ∀ τ : ℂ ≃+* ℂ, (∀ a, v.ν (τ a) = v.ν a) → ∀ i j, τ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j
def PolynomialRingsNs232 (M κ : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := f ∈ D.IsNormAbsExistsPred8 ∧ (∀ y ∈ D.X, v.ν (f y) ≤ val_iff_lem_8 C v y ^ κ) ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y ∈ D.X, ∀ s : ℂ, C.θ 3 (arithmeticAction γ y) = s • C.θ 3 y → f (arithmeticAction γ y) = s ^ κ * f y
def CoreArithmeticNs28 (D : PolynomialRingsNs280) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (m : ℕ) : Prop :=
  Asymptotics.IsBigO (nhdsWithin y D.X) f fun x => ‖x - y‖ ^ m
def CoreArithmeticNs24 (E M : ℕ) (y₀ y₁ : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∀ κ m f, PolynomialRingsNs232 C v M κ f → CoreArithmeticNs28 D f y₀ m → ∃ (α : CoreArithmeticNs1920 D.n ℚ) (j : ℕ),
  D.Hom D α ∧ p ^ j ≤ E ∧ CoreArithmeticNs3878 (p ^ j) α ∧ Eqv p M α 1 ∧
    v.ν (f (submoduleMatrixMatrixDef_2 α *ᵥ y₁)) ≤ val_iff_lem_8 C v (submoduleMatrixMatrixDef_2 α *ᵥ y₁) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E)
structure PolynomialRingsNs1332 (y : IsPolynomialRingsEqPred490 D.n ℝ) (γ : ℕ → CoreArithmeticNs1920 D.n ℤ) (c E e : ℕ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (w : ℕ → matrixLinearDef_768 D.n) (𝔱 : MatrixLinearNs1520 D.n)
    (δ₀ δ : CoreArithmeticNs1920 D.n ℚ) : Prop where
  tor : D.ConvexMeasureNs1540 𝔱 x ∧ (∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, CoreArithmeticNs3878 N δ₀
  core_arithmetic_ne_zero_lem_468 : ∀ M, ConvexMeasureSitesNs p M → w M ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ ∀ M', ConvexMeasureSitesNs p M' → M ∣ M' → MatrixLinearNs774 M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, CoreArithmeticNs3878 N δ) ∧ CoreArithmeticNs3878 (p ^ E) (δ ^ e) ∧
    ∀ M, ConvexMeasureSitesNs p M → Eqv p M (matrixMatrixDef_106 (w M).1 * δ ^ e) (matrixMatrixDef_106 (γ M ^ (c * e) * (w M).1))
  step : ∀ M, ConvexMeasureSitesNs p M → CoreArithmeticNs24 C v E M y (arithmeticAction (w M) x) ∧ CoreArithmeticNs24 C v E M (arithmeticAction (w M) x) y
  fix : ∀ M, ConvexMeasureSitesNs p M → ∀ a, submoduleDef_248 a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
def Sub (p E : ℕ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (y x : IsPolynomialRingsEqPred490 D.n ℝ) (γ : ℕ → CoreArithmeticNs1920 D.n ℤ) (w : ℕ → matrixLinearDef_768 D.n) (𝔱 : MatrixLinearNs1520 D.n) : Prop :=
  x ∈ D.submoduleAbsDef U y ∧ 𝔱 ≤ U ∧ (∀ M, ConvexMeasureSitesNs p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ U) ∧
  ∀ (N : ℕ) (g : CoreArithmeticNs1920 D.n ℚ), ConvexMeasureSitesNs p N → D.Hom D g → g *ᵥ submoduleDef_248 t = submoduleDef_248 t → CoreArithmeticNs3878 N g → (∃ A, matrixMatrixDef_106 (γ (N ^ 2)) * g = g * matrixMatrixDef_106 A) →
    Set.encard {Λ : Set (CoreArithmeticNs1920 D.n ℚ) | ∃ (s : CoreArithmeticNs1920 D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ CoreArithmeticNs3878 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * matrixMatrixDef_106 (w (N ^ 2))⁻¹.1 * g * matrixMatrixDef_106 A}} ≤ E
def MatrixLinearNs2330 (γ : ℕ → CoreArithmeticNs1920 D.n ℤ) (t : IsPolynomialRingsEqPred490 D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : IsPolynomialRingsEqPred490 D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ a - a) i ∧ (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ b - b) i) →
    ∀ i, (3 : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def IsMvpolyPolyExistsPred54 (p E : ℕ) (γ : ℕ → CoreArithmeticNs1920 D.n ℤ) (w : ℕ → matrixLinearDef_768 D.n) (δ : CoreArithmeticNs1920 D.n ℚ) : Prop :=
  (IsDedekindZetaDiffOnDiffExistsPred → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, CoreArithmeticNs3878 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧
  ∀ (N : ℕ) (g : CoreArithmeticNs1920 D.n ℚ), ConvexMeasureSitesNs p N → D.Hom D g → CoreArithmeticNs3878 N g → (∃ A, matrixMatrixDef_106 (γ (N ^ 2)) * g = g * matrixMatrixDef_106 A) →
    Set.encard {Λ : Set (CoreArithmeticNs1920 D.n ℚ) | ∃ s ∈ Algebra.adjoin ℚ {δ}, ∃ d : ℕ, D.Hom D s ∧ d.Coprime N ∧ CoreArithmeticNs3878 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * matrixMatrixDef_106 (w (N ^ 2))⁻¹.1 * g * matrixMatrixDef_106 A}} ≤ E
def val_iff_lem_160 (c p : ℕ) : ℕ := c * p ^ c * ∏ i ∈ Finset.Icc 1 c, (p ^ i - 1) ^ c
def IsPrimeExistsPred8 (P : PolynomialRingsNs280 → Prop) (S : WittSubspaceNs1120) : Prop := ∀ D, P D → ∃ (c : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : ArtinGaloisNs2550 p) y γ, c < p → v.σ ζ = ζ → CoreArithmeticNs3170 (S.C D) v y → (S.C D).SchemesCurvesNs244 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ val_iff_lem_160 c p ∧ IsMvpolyPolyExistsPred54 p (p ^ c) γ w δ
def IsConvexMeasureEqPred220 (P : PolynomialRingsNs280 → Prop) (S : WittSubspaceNs1120) : Prop := IsDedekindZetaDiffOnDiffExistsPred → ∀ D, P D → ∃ c : ℕ, 0 < c ∧ ∀ y k η U (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), (S.C D).ArtinGaloisNs846 k y →
  (S.C D).PolynomialRingsNs56 k y η → D.ConvexMeasureNs1540 U y → D.SchemesCurvesNs30 U B → (∀ i, |t i| ≤ B) → submoduleDef_248 t ∈ U → (∀ a ∈ U, ad D.L ℚ (submoduleDef_248 t) *ᵥ a = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c ∧ Module.finrank ℚ k₁ ≤ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : ArtinGaloisNs2550 p) γ, ¬ p ∣ r → (∀ a ∈ k ⊔ k₁, v.σ a = a) → (S.C D).SchemesCurvesNs244 v.σ y y γ → MatrixLinearNs2330 γ t →
      ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ val_iff_lem_160 c p ∧ (E : ℝ) ≤ (X + p) ^ c ∧ Sub p E U t y x γ w 𝔱
def IsMvpolyPolySubmoduleExistsPred24 (S : WittSubspaceNs1120) : Prop := ∀ D y k, (S.C D).ArtinGaloisNs846 k y → ∀ l (v : ArtinGaloisNs2550 l), ∃ (s : ℕ) (Z : Fin s → IsPolynomialRingsEqPred490 D.n ℂ) (g : CoreArithmeticNs1920 D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 (D.submoduleDef_14 y) : Set (IsPolynomialRingsEqPred490 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ,
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).SchemesCurvesNs244 σ y y u → Filter.Tendsto
      (fun j => v.ν (MvPolynomial.eval (fun i => (u (l ^ j) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval
      (fun i => (g * (1 + (z - 1) • D.mvpoly_poly_coeff_ne_zero_lem y + (z⁻¹ - 1) • D.pm y) * g⁻¹) i.1 i.2) Q = 0

structure ArtinGaloisNs1828 (n l : ℕ) where
  L : MatrixMatrixSumStruct n
  wt : Fin n → Fin l → ℤ
  matrixLinearDef_1292 : ∀ i j k, L.c i k j ≠ 0 → wt k = wt i + wt j
  one : ∀ i j, wt i = wt j → wt i ≠ 0 → i = j
  matrix_linear_eq_lem_7380 : ∀ i j, wt i = 0 → ad L ℤ (Pi.single i 1) *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)}
variable {l : ℕ} (H : ArtinGaloisNs1828 n l) {R : Type} [CommRing R]
def ArtinGaloisNs1828.tensorPower (lam : Fin l → ℤ) (ϖ : Rˣ) : CoreArithmeticNs1920 n R := diagonal fun i => ((ϖ ^ (H.wt i ⬝ᵥ lam) : Rˣ) : R)
def ArtinGaloisNs1828.K (A : Subring R) : Submonoid (CoreArithmeticNs1920 n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧
  g = H.tensorPower lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def ArtinGaloisNs1828.ConvexMeasureNs1968 (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : CoreArithmeticNs1920 n R) : Prop :=
  ∃ k ∈ H.K A, ∃ k' ∈ H.K A, b = k * H.tensorPower μ ϖ * k'
def IsMvpolyPolyAbsExistsPred10 : Prop := ∀ n l (H : ArtinGaloisNs1828 n l) (μ : Fin l → ℤ), (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨
    H.wt i = 0) → (matrix_linear_mem_lem_2370 H.L ℚ).det ≠ 0 → ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
  IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
  ∀ lam b, H.ConvexMeasureNs1968 O.toSubring μ ϖ b → H.ConvexMeasureNs1968 O.toSubring μ ϖ (H.tensorPower (-lam) ϖ * b * H.tensorPower lam ϖ) →
    ∃ B : CoreArithmeticNs1920 n (Polynomial F), (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = b ∧
      (B.map (Polynomial.eval 1)).IsDiag ∧ let A := (Polynomial.mapRingHom O.subtype).range
      let π := Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ
      H.ConvexMeasureNs1968 A μ π B ∧ H.ConvexMeasureNs1968 A μ π (H.tensorPower (-lam) π * B * H.tensorPower lam π)

end PureShimura.PolynomialRingsNs1684
