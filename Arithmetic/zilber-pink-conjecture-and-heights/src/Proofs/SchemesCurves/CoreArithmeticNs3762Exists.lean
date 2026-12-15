import Proofs.ArtinGalois.CoreArithmeticNs3762CoreArithmeticNs226
import Proofs.MatrixLinear.MatrixLinearNs1452Std

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762
open Matrix MvPolynomial

variable {p : ℕ} (v : CoreArithmeticNs226 p) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6)
def IsValExistsPred (r m M : ℕ) (c : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) : Prop := ∀ i f f', AbelianHeightsNs314 v C M i f → AbelianHeightsNs314 v C M i f' → (U = ⊤ → f' = f) →
  (∃ y ∈ D.submoduleAbsDef U c, CoreArithmeticNs812 v C i y ∧ v.V.valuation (f y) = 1) → (∃ y ∈ D.submoduleAbsDef U c, CoreArithmeticNs812 v C i y ∧ v.V.valuation (f' y) = 1) →
  ∃ j α, ArtinGaloisNs3002 D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧
    CoreArithmeticNs812 v C i (mvpoly_poly_eq_lem_4 α c) ∧ v.V.valuation (f (mvpoly_poly_eq_lem_4 α c) * f' (mvpoly_poly_eq_lem_4 α c)) = 1
structure CoprimeValStruct (r m : ℕ) (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) (δ : CoreArithmeticNs1920 D.n ℚ) : Prop extends MatrixLinearNs30 v C r m c 𝔱 δ where
  core_arithmetic_eq_of_matrix_lem_476 : ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ IsFinrankEqZeroPred c 𝔱 U → IsValExistsPred v C r m (3 * M) c U
  red : ∀ y y', IsMultiplicativeSpectrumPoint v C 3 0 y y' ↔ ∃ i, CoreArithmeticNs812 v C i y ∧ CoreArithmeticNs812 v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1
def ComputableInjTypeclass : Prop := ∃ (l : Matrix (Fin (matrixLinearDef_510 D.L D.y₀ - 2)) (Fin (C.r 3)) ℂ) (ε : ℝ), 0 < ε ∧
  ∀ y ∈ D.X, ε ≤ H.normSumProdDef D (C.θ 3) (C.𝒯 3) y ∨ ε * ‖C.θ 3 y‖ ≤ ‖l *ᵥ C.θ 3 y‖
def IsSchemesCurvesEqPred382 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ComputableInjTypeclass (S.C D)
def Stab (j : ℕ) (𝓗 : Set (CoreArithmeticNs1920 D.n ℚ)) : Prop := ∀ β ∈ 𝓗, ArtinGaloisNs3002 D D (p ^ j) β ∧ Eqv p 3 β 1 ∧ ∀ (σ : ℂ ≃+* ℂ) β' y y' y'' u u'',
  (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → C.SchemesCurvesNs244 σ y y' u → C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 β y) y'' u'' → CoreArithmeticNs2200 u u'' β β' → β' ∈ 𝓗
variable [Fact p.Prime] (s : WittSubspaceNs8) {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l)
structure SchemesCurvesStruct178 (δ : CoreArithmeticNs1920 D.n ℚ) (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M))
    (Φ : ∀ {M} (a : ComplexAnalyticNs64 v C s M), (a.R →+* a.R) → CoreArithmeticNs1920 s.N a.R) : Prop extends ArtinGaloisStruct580 v C s δ 𝒜 Φ where
  artin_galois_exists_lem_268 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, SchemesCurvesNs6 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B)
    (ArtinGaloisNs2186 : (B →+* v.V) → IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℚ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
      (∀ x y E, a.ArtinGaloisNs2186 x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ ArtinGaloisNs2186 x' y β) ∧
      (∀ x' y E, a.ArtinGaloisNs2186 (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', ArtinGaloisNs2186 x' y β' ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β' = matrixMatrixDef_106 γ.1 * β) ∧
      (∀ x' y β, ArtinGaloisNs2186 x' y β → ∀ l, (x' (g l) : ℂ) * (D.detDef_26 (coeff_deg_sum_mem_lem β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (mvpoly_poly_eq_lem_4 β y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, IsArtinGaloisExistsPred334 v C y → ∃ a ∈ 𝓕, ∃ x E, a.ArtinGaloisNs2186 x y E
  val_lt_fld : ∀ (e : ℕ) i y, 0 < e → CoreArithmeticNs812 v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.ArtinGaloisNs2186 x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, SchemesCurvesNs6 a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  sum_eq_lem_2258 : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.ArtinGaloisNs2186 x y E → b.ArtinGaloisNs2186 x' y' E' →
    ∃ g ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  matrix_linear_iff_of_submodule_lem_24 : ComputableInjTypeclass C → ∃ π : Matrix (Fin (s.m + 1)) (Fin (C.r 3)) ℤ, (∀ y ∈ D.X, ∃ k, (¬ IsArtinGaloisExistsPred334 v C y → k.1 + 3 ≤ s.m) ∧
          ∀ j, v.V.valuation (C.θ 3 y j) ≤ v.V.valuation ((π.map (Int.cast : ℤ → ℂ) *ᵥ C.θ 3 y) k)) ∧
    ∃ a ∈ 𝒜 3, ∃ i f, SchemesCurvesNs6 a i f ∧ IsUnit ((π.map (Int.cast : ℤ → a.R) *ᵥ f) 0) ∧
      ∀ k, a.t k * (π.map (Int.cast : ℤ → a.R) *ᵥ f) 0 = (π.map (Int.cast : ℤ → a.R) *ᵥ f) k.succ
def IsPolynomialRingsExistsPred192 (S : WittSubspaceNs1120) : Prop := ∀ D c 𝔱, ContainsSpecialLinear D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ MatrixLinearNs1452.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : CoreArithmeticNs226 p, (∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, CoprimeValStruct v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, SchemesCurvesStruct178 v (S.C D) s H δ 𝒜 Φ))

end PureShimura.CoreArithmeticNs3762
