import Proofs.SchemesCurves.CoreArithmeticNs3762Exists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : CoreArithmeticNs226 p} {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {M : ℕ} (a : ComplexAnalyticNs64 v C s M) (b : ComplexAnalyticNs64 v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (ArtinGaloisNs2186 : (B →+* v.V) → IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def MatrixLinearNs510 (k e : ℕ) (i : Fin (C.r 3)) (𝓗 : Set (CoreArithmeticNs1920 D.n ℚ)) : Prop :=
  ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
    (∀ x y E, a.ArtinGaloisNs2186 x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ ArtinGaloisNs2186 x' y β) ∧
    (∀ x' y E, a.ArtinGaloisNs2186 (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', ArtinGaloisNs2186 x' y β' ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β' = matrixMatrixDef_106 γ.1 * β) ∧
    (∀ x' y β, ArtinGaloisNs2186 x' y β → ∀ l, (x' (g l) : ℂ) * (D.detDef_26 (coeff_deg_sum_mem_lem β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (mvpoly_poly_eq_lem_4 β y) l) ∧
    ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
def IsIdealMemPred4 (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → CoreArithmeticNs1920 s.N b.R),
  (∀ x' ψ y β E E', ArtinGaloisNs2186 x' y β → a.ArtinGaloisNs2186 (x'.comp ι) y E → b.ArtinGaloisNs2186 ψ (mvpoly_poly_eq_lem_4 β y) E' →
    ((p : ℂ) ^ e) • (E' * coeff_deg_sum_mem_lem β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → CoreArithmeticNs3732 c ∧ IsMatrixEqPred52 s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
variable (v C s) {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l)
structure SchemesCurvesStruct226 (δ : CoreArithmeticNs1920 D.n ℚ) (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M))
    (Φ : ∀ {M} (a : ComplexAnalyticNs64 v C s M), (a.R →+* a.R) → CoreArithmeticNs1920 s.N a.R) : Prop extends SchemesCurvesStruct178 v C s H δ 𝒜 Φ where
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.ArtinGaloisNs2186 x y E → b.ArtinGaloisNs2186 x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.ArtinGaloisNs2186 x'' y E''
  h_exists_hyp_234 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, SchemesCurvesNs6 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ ArtinGaloisNs2186 e g, MatrixLinearNs510 a ι ArtinGaloisNs2186 g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', SchemesCurvesNs6 b i' f' → IsIdealMemPred4 a b ι ArtinGaloisNs2186 g i' f'
def IsPolyIdealPrimeExistsPred (S : WittSubspaceNs1120) : Prop := ∀ D c 𝔱, ContainsSpecialLinear D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ MatrixLinearNs1452.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : CoreArithmeticNs226 p, (∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, CoprimeValStruct v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, SchemesCurvesStruct226 v (S.C D) s H δ 𝒜 Φ))

end PureShimura.CoreArithmeticNs3762
