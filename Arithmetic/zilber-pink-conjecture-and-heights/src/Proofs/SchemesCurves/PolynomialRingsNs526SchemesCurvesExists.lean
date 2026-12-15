import Proofs.ArtinGalois.PolynomialRingsNs526CoreArithmeticNs2402
import Proofs.CoreArithmetic.PolynomialRingsNs1196PolynomialRingsChain

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open MatrixLinearNs2048 (MatrixLinearNs62)
open Subring (inclusion)

def IsSchemesCurvesExistsPred14 : Prop := ∀ D : PolynomialRingsNs280, (∀ M, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ArtinGaloisNs3002 D D 1 (matrixMatrixDef_106 γ.1) ∧ MatrixLinearNs774 M γ.1 1 ∧ (∀ y, mvpoly_poly_eq_lem_4 (D := D) (D' := D) (matrixMatrixDef_106 γ.1) y = arithmeticAction γ y) ∧
    ∀ M', MatrixLinearNs774 M' γ.1 1 → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M') ∧ (∀ d α, ArtinGaloisNs3002 D D d α → IsUnit α ∧ ArtinGaloisNs3002 D D d α⁻¹ ∧ (∀ d' β, ArtinGaloisNs3002 D D d' β → ArtinGaloisNs3002 D D (d * d') (α * β)) ∧
    ∀ M, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * d ^ 2), ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, α * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 γ'.1 * α) ∧
  (∀ d M, ConvexMeasureNs412 M → ∃ A : Finset (CoreArithmeticNs1920 D.n ℚ), ∀ α, ArtinGaloisNs3002 D D d α → ∃ β ∈ A, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, α = matrixMatrixDef_106 γ.1 * β) ∧
  ∀ d α, ArtinGaloisNs3002 D D d α → (∀ x, ∀ y ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D y ((α - 1) *ᵥ x)) → (∀ a, (∀ y ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D y a) → α *ᵥ a = a) → α = 1
def IsArtinGaloisExistsPred218 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ d α y y' u, ArtinGaloisNs3002 D D d α → C.SchemesCurvesNs244 σ y y' u →
  (∀ y'' u'', C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y) y'' u'' → ∃ β, ArtinGaloisNs3002 D D d β ∧ CoreArithmeticNs2200 u u'' α β ∧ y'' = mvpoly_poly_eq_lem_4 β y') ∧
  (∀ y'' y₁ u'' β, C.SchemesCurvesNs244 σ y₁ y'' u'' → CoreArithmeticNs2200 u u'' α β → (∀ β', CoreArithmeticNs2200 u u'' α β' → β' = β) ∧
    (∀ a, (∀ x ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D x a) → β *ᵥ a = α *ᵥ a) ∧ (∀ p j M : ℕ, d = p ^ j → M.Coprime p → 0 < M → MatrixLinearNs774 M (u M) 1 → MatrixLinearNs774 M (u'' M) 1 →
      Eqv p M β α) ∧ ∀ A B, matrixMatrixDef_106 A = (d : ℚ) • α → matrixMatrixDef_106 B = (d : ℚ) • β → ∀ M, 0 < M → MatrixLinearNs774 M (u'' M * A) (B * u M)) ∧
  ∀ β A B w M, ArtinGaloisNs3002 D D d β → matrixMatrixDef_106 A = (d : ℚ) • α → matrixMatrixDef_106 B = (d : ℚ) • β → ConvexMeasureNs412 M → MatrixLinearNs774 3 w 1 → MatrixLinearNs774 (M * d ^ 2) (w * A) (B * u (M * d ^ 2)) →
    ∃ u'', C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 β y') u'' ∧ CoreArithmeticNs2200 u u'' α β ∧ MatrixLinearNs774 M (u'' M) w
def IsTotDegExistsPred8 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (p : ℕ) [Fact p.Prime] (v : CoreArithmeticNs226 p) σ d α β y y' x x' u u', CoreArithmeticNs782 p v.V → ArtinGaloisNs3002 D D d α →
  C.SchemesCurvesNs244 σ y y' u → C.SchemesCurvesNs244 σ x x' u' → CoreArithmeticNs2200 u u' α β → IsDisjointExistsPred12 v D α → IsDisjointExistsPred12 v D β

def ArtinGaloisStruct382 (Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} (_ : ArtinGaloisNs530 D C s K) {l : ℕ}, PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l → ℕ → Prop) : Prop :=
  ∀ D C s K W l H N, SchemesCurvesNs726 W H N → @Q D C s K W l H N
def IsMatrixLinearEqPred658 (Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} (_ : ArtinGaloisNs530 D C s K) {l : ℕ} (_ : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (_ : ℕ) {p : ℕ} [Fact p.Prime],
    CoreArithmeticNs226 p → Prop) : Prop := ArtinGaloisStruct382 fun W _ H N => ∀ (p : ℕ) [Fact p.Prime] (v : CoreArithmeticNs226 p), W.PolynomialRingsNs172 N v → Q W H N v
def ArtinGaloisNs26 : Prop := ArtinGaloisStruct382 fun {D _ _ K} W _ _ _ => ∀ j, (∀ O M (S : Subring W.F) (ε : S →+* ℂ), W.S j ≤ S → W.CoreArithmeticNs112 O M (W.i j) S → ∃ (σ : ℂ ≃+* ℂ) (y : _),
    W.ArtinGaloisNs1088 y (σ.symm.toRingHom.comp ε)) ∧ (∀ ε : W.S j →+* ℂ, ((∃ y, W.ArtinGaloisNs1088 y ε) ↔ ∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → ε b = (a : K)) ∧
      ∀ y y', W.ArtinGaloisNs1088 y ε → (W.ArtinGaloisNs1088 y' ε ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y' = arithmeticAction γ y)) ∧ ∀ V M (S : Subring W.F) (ε : S →+* ℂ), W.IsSumExistsPred V M j S →
    ((∀ (b : S) (c : AlgebraicNumbers), b.1 = algebraMap _ _ c → ε b = c) → ∃ y, W.ArtinGaloisNs1088 y ε) ∧ ∀ y y', W.ArtinGaloisNs1088 y ε → (W.ArtinGaloisNs1088 y' ε ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = arithmeticAction γ y)
def LinIndepAbsStruct : Prop := ArtinGaloisStruct382 fun {D _ _ _} W _ _ _ => ∀ j j', (∀ b, ∀ a ∈ W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F ⊤), W.d j b a ∈ W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F ⊤)) ∧
  (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ a b, (W.c j j' (matrixMatrixDef_106 γ.1))⁻¹ a b ∈ W.S j ⊔ W.S j' ∧ W.c j j' (matrixMatrixDef_106 γ.1) a b ∈ W.S j ⊔ W.S j') ∧
  ∀ d α, ArtinGaloisNs3002 D D d α → W.AbsStruct68 ⊤ d ∧ ∀ O, W.AbsStruct68 O d → let Q := W.ConvexMeasureSitesNs (3 * d ^ 2) ⊓ W.artinGaloisDef_822 (W.S j ⊔ W.pS α (W.S j') ⊔ IsAbelianHeightsLePred24 W.F O)
    (∀ a b, (W.c j j' α)⁻¹ a b ∈ Q ∧ W.c j j' α a b ∈ Q) ∧ W.h (W.i j) j' α ≠ 0 ∧ (W.h (W.i j) j' α)⁻¹ ∈ Q ∧ W.pS α (W.S j') ≤ Q ∧
      ∀ a ∈ Q, ∃ n, W.h (W.i j) j' α ^ (n + 1) * a ∈ W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)
def IsSchemesCurvesLePred34 : Prop := ArtinGaloisStruct382 fun {D C s K} W _ _ _ => ∀ j j' σ d α β y y' u u', ConvexMeasureConeNs2 K σ → ArtinGaloisNs3002 D D d α → C.SchemesCurvesNs244 σ y y' u →
  C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 β y') u' → CoreArithmeticNs2200 u u' α β → ArtinGaloisNs3002 D D d β ∧ (∀ a b z, W.PolynomialRingsNs1928 y (W.c j j' α a b) z → W.PolynomialRingsNs1928 y' (W.c j j' β a b) (σ z)) ∧
    (∀ i l z, W.PolynomialRingsNs1928 y (W.ζ α l / W.ζ 1 i) z → W.PolynomialRingsNs1928 y' (W.ζ β l / W.ζ 1 i) (σ z)) ∧ ∀ (g g' k : CoreArithmeticNs1920 s.N ℂ), W.S j ≤ W.L y →
      W.S j' ≤ W.L (mvpoly_poly_eq_lem_4 α y) → g' * W.E j' (mvpoly_poly_eq_lem_4 α y) * coeff_deg_sum_mem_lem α = k * (g * W.E j y) →
        g'.map σ * W.E j' (mvpoly_poly_eq_lem_4 β y') * coeff_deg_sum_mem_lem β = k.map σ * (g.map σ * W.E j y')
def IsValExistsPred40 : Prop := IsMatrixLinearEqPred658 fun {D C _ K} W _ _ _ _ _ v => ∀ j d α (Q : Subring W.F) (G : Fin (C.r 3) → Q) w, ArtinGaloisNs3002 D D d α → W.S j ≤ Q →
  (∀ l, (G l).1 = w * W.ζ α l) → ∀ (k : Type) [Field k] (O : ValuationSubring k) (z : Q →+* k), (∀ a : Q, a.1 ∈ W.S j → z a ∈ O) →
    (∀ (a : Q) (b : 𝓞 K), a.1 = W.κ b → v.V.valuation (b : K) = 1 → O.valuation (z a) = 1) → (∃ l, z (G l) ≠ 0) →
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (G l) ≠ 0 ∧ ∀ l', z (G l') / z (G l) ∈ O
def CoreArithmeticNs2850 : Prop := IsMatrixLinearEqPred658 fun W _ _ _ p _ v => ∀ M j (E : Finset W.F), ConvexMeasureNs412 M → M.Coprime p → (∀ a ∈ E, a ∈ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧
  ∀ σ, ArtinGaloisNs78 v.V σ → W.CoreArithmeticNs3204 σ M 1 a a) → ∃ S, W.IsSumExistsPred v.V M j S ∧ S ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧ ∀ a ∈ E, a ∈ S
def LinearRecurrenceNs138 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} (W : ArtinGaloisNs530 D C s K) (j j' : Fin W.n) (α : CoreArithmeticNs1920 D.n ℚ) (S : Subring W.F) : Prop :=
  W.pS α (W.S j') ≤ S ∧ ∀ a b, (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S
def IsCoprimeExistsPred2 : Prop := IsMatrixLinearEqPred658 fun {D C _ _} W _ _ _ p _ v => ∀ j, W.IsSumExistsPred v.V 3 j (W.S j) ∧ (∀ M S, W.IsSumExistsPred v.V M j S →
    (∀ j', W.IsSumExistsPred v.V M j (S ⊔ W.S j')) ∧ (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, W.IsSumExistsPred v.V M j (W.pS (matrixMatrixDef_106 γ.1) S)) ∧
    ∀ σ y y' u Ψ, ArtinGaloisNs78 v.V σ → C.SchemesCurvesNs244 σ y y' u → W.ConvexMeasureNs1594 σ u Ψ → W.IsSumExistsPred v.V M j (S.map Ψ.toRingHom)) ∧
  ∀ j' d α M, ArtinGaloisNs3002 D D d α → M.Coprime p → (3 * d ^ 2 ∣ M → ∃ S, W.IsSumExistsPred v.V M j S ∧ LinearRecurrenceNs138 W j j' α S ∧
      S ≤ W.artinGaloisDef_822 (W.S j ⊔ W.pS α (W.S j') ⊔ IsAbelianHeightsLePred24 W.F v.V.toSubring)) ∧ ∀ S (h : LinearRecurrenceNs138 W j j' α S), W.IsSumExistsPred v.V M j S → (inclusion h.1).Etale ∧
    ∀ M' S', M' * d ^ 2 ∣ M → W.IsSumExistsPred v.V M' j' S' → W.IsSumExistsPred v.V M j (S ⊔ W.pS α S')

def ComplexAnalyticNs36 (Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} (W : ArtinGaloisNs530 D C s K) {p : ℕ} [Fact p.Prime] (v : CoreArithmeticNs226 p) {M : ℕ} {R : Type}
    [CommRing R], W.ArtinGaloisNs2300 v M R → Prop) : Prop := IsMatrixLinearEqPred658 fun W _ _ _ _ _ v => ∀ M (R : Type) [CommRing R] (δ : W.ArtinGaloisNs2300 v M R), Q W v δ
def IsMatrixLinearIffPred150 : Prop := ComplexAnalyticNs36 fun {_ C _ _} W p _ v M R _ δ => (∃ δ' : W.ArtinGaloisNs2300 v 3 R, δ.CoreArithmeticNs3798 δ' (.id R) ∧ δ'.S = W.S δ.j ∧
    ∀ x y, δ'.ArtinGaloisNs1958 x y ↔ W.ArtinGaloisNs1088 y ((polynomialRingsDef_562 v x).comp δ.φ)) ∧ (∀ x, (M = 3 → ∃ y, δ.ArtinGaloisNs1958 x y) ∧ ∀ y, W.ArtinGaloisNs1088 y ((polynomialRingsDef_562 v x).comp δ.φ) →
      CoreArithmeticNs812 v C (W.i δ.j) y ∧ ∃ δ' : W.ArtinGaloisNs2300 v M R, δ.CoreArithmeticNs3798 δ' (.id R) ∧ δ'.ArtinGaloisNs1958 x y) ∧
  (∀ σ y₀ h_step_hyp_62838 u₀, ArtinGaloisNs78 v.V σ → C.SchemesCurvesNs244 σ y₀ h_step_hyp_62838 u₀ → ∃ δ' : W.ArtinGaloisNs2300 v M R, δ.CoreArithmeticNs3798 δ' (.id R) ∧ ∀ (x x' : R →+* v.V) y y' u, δ.ArtinGaloisNs1958 x y →
    (∀ r, (x' r : ℂ) = σ (x r)) → C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) (u₀ M) → δ'.ArtinGaloisNs1958 x' y') ∧
  ∀ (Q : Type) [CommRing Q] (η : R →+* Q), PolynomialRingsNs712 p (η.comp δ.φ ∘ (W.P δ.j).t) → ∀ r, ¬ (p : Q) ∣ r → ∃ (x : Q →+* v.V) (y : _), δ.ArtinGaloisNs1958 (x.comp η) y ∧ IsUnit (x r)
def MvpolyPolyIdealStruct148 : Prop := ComplexAnalyticNs36 fun {D _ _ _} W p _ v M R _ δ => ∀ M' (R' : Type) [CommRing R'] (δ' : W.ArtinGaloisNs2300 v M' R'),
  (∀ (A : Type) [CommRing A] (I : Ideal A) (ξ : R →+* A) (val_fld_48 : R' →+* A), I.IsPrime → (p : A) ∈ I → (∀ a ∈ I, IsUnit (1 + a)) →
    IsHausdorff (Ideal.span {(p : A)}) A → (∀ l l' (a b : W.S δ.j) (a' b' : W.S δ'.j), a.1 = W.f (W.i δ.j) l → b.1 = W.f (W.i δ.j) l' → a'.1 = W.f (W.i δ'.j) l →
      b'.1 = W.f (W.i δ'.j) l' → ξ (δ.φ a) * val_fld_48 (δ'.φ b') = ξ (δ.φ b) * val_fld_48 (δ'.φ a')) →
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.ArtinGaloisNs2300 v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* A), δ₁.ArtinGaloisNs82 δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ ∧ ζ.comp η' = val_fld_48) ∧
  ∀ d α (η' : R' →+* R) (x : R →+* v.V) y, ArtinGaloisNs3002 D D d α → M' * d ^ 2 ∣ M → LinearRecurrenceNs138 W δ.j δ'.j α δ.S → (∀ (a : W.S δ'.j) (b : δ.S), W.π α a.1 = b.1 → η' (δ'.φ a) = δ.lam b) →
    δ.ArtinGaloisNs1958 x y → δ'.ArtinGaloisNs1958 (x.comp η') (mvpoly_poly_eq_lem_4 α y) → ∃ δ₁ : W.ArtinGaloisNs2300 v M R, δ₁.ArtinGaloisNs82 δ' α η' ∧ δ₁.ArtinGaloisNs1958 x y ∧
      ∀ M₀ (R₀ : Type) [CommRing R₀] (δ₀ : W.ArtinGaloisNs2300 v M₀ R₀) β η, δ.ArtinGaloisNs82 δ₀ β η → δ₁.ArtinGaloisNs82 δ₀ β η
def IsCoprimeExistsPred8 : Prop := IsMatrixLinearEqPred658 fun {_ C _ K} W _ _ N p _ v => (∀ y, IsArtinGaloisExistsPred334 v C y → ∃ j, ∃ ε : W.S j →+* v.V, W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε)) ∧
  (∀ M j S (h : W.IsSumExistsPred v.V M j S) (ε : S →+* v.V) y (R : Type) [CommRing R] (φ : W.S j →+* R) g (x : R →+* v.V), M.Coprime p → W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε) →
    φ.Etale → MatrixLinearNs62 (W.P j) W.𝒬 φ g → x.comp φ = ε.comp (inclusion h.le) → ∃ (Q : Type) (_ : CommRing Q) (δ : W.ArtinGaloisNs2300 v M Q) (η : R →+* Q)
      (x' : Q →+* v.V) (e : j = δ.j), δ.S = S ∧ δ.g = g.map η ∧ (∀ a, η (φ a) = δ.φ ⟨a.1, e ▸ a.2⟩) ∧ x'.comp η = x ∧ δ.ArtinGaloisNs1958 x' y ∧
        ∀ q, ∃ a ∈ η.range ⊔ δ.lam.range, (p : Q) ∣ q - a) ∧
  ∀ 𝒢, W.IsArtinGaloisExistsPred202 N 𝒢 → ∀ M, ConvexMeasureNs412 M → M.Coprime p → ∃ (n : ℕ) (R : Fin n → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.ArtinGaloisNs2300 v M (R a)),
    (∀ y, IsArtinGaloisExistsPred334 v C y → ∃ a x, (δ a).ArtinGaloisNs1958 x y) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k] (ξ : W.S j →+* k),
      (∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → v.V.valuation (a : K) < 1 → ξ b = 0) →
        ∃ a, ∃ (e : j = (δ a).j) (x : R a →+* k), ∀ b, ξ b = x ((δ a).φ ⟨b.1, e ▸ b.2⟩)
def IsPrimeExistsPred118 : Prop := ComplexAnalyticNs36 fun {_ C s _} _ p _ v M R _ δ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), LinearRecurrenceNatNs8 p ι →
  ∃ (a : ComplexAnalyticNs64 v C s M) (e : R' ≃+* a.R), ConvexMeasureNs74 a δ (e.toRingHom.comp ι)
def IsSubmodulePropPred4 (Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} (W : ArtinGaloisNs530 D C s K) {p : ℕ} [Fact p.Prime] (v : CoreArithmeticNs226 p) {M : ℕ} {R : Type}
    [CommRing R] (_ : W.ArtinGaloisNs2300 v M R) (a : ComplexAnalyticNs64 v C s M), (R →+* a.R) → Prop) : Prop :=
  ComplexAnalyticNs36 fun W _ _ v _ _ _ δ => ∀ a ι, ConvexMeasureNs74 a δ ι → Q W v δ a ι
def IsSchemesCurvesExistsPred64 : Prop := IsSubmodulePropPred4 fun W _ _ v _ R _ δ a ι => ∀ M' (R' : Type) [CommRing R'] (δ' : W.ArtinGaloisNs2300 v M' R') (b : ComplexAnalyticNs64 v _ _ M') ι' (h_eq_hyp_66 : R' →+* R), ConvexMeasureNs74 b δ' ι' →
  (∃! η : b.R →+* a.R, η.comp ι' = ι.comp h_eq_hyp_66) ∧ ∀ η : b.R →+* a.R, η.comp ι' = ι.comp h_eq_hyp_66 → (∀ α, δ.ArtinGaloisNs82 δ' α h_eq_hyp_66 → ∃ c, Over a b η c α) ∧
    (δ.CoreArithmeticNs3798 δ' h_eq_hyp_66 → (∀ x y, δ.ArtinGaloisNs1958 x y → δ'.ArtinGaloisNs1958 (x.comp h_eq_hyp_66) y) → CombinatoricsGraphNs772 a b η)
def IsMatrixLinearEventuallyPred20 : Prop := IsSubmodulePropPred4 fun W p _ v _ _ _ δ a ι => (∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.ArtinGaloisNs2186 x y E ∧ IsUnit (x r)) ∧
  (∀ r, (∀ x y E, a.ArtinGaloisNs2186 x y E → x r = 0) → r = 0) ∧ (∀ f₀ : _ → W.S δ.j, (∀ l, (f₀ l).1 = W.f (W.i δ.j) l) →
    SchemesCurvesNs6 a (W.i δ.j) (fun l => ι (δ.φ (f₀ l))) ∧ ∀ i f, SchemesCurvesNs6 a i f → ∀ l, f l * ι (δ.φ (f₀ i)) = ι (δ.φ (f₀ l))) ∧
  ∃ κ : ↥(W.S δ.j ⊔ IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v)) →+* Localization.Away (p : a.R), κ.comp (inclusion le_sup_left) = (algebraMap _ _).comp (ι.comp δ.φ) ∧
    ∀ x y E (z : Localization.Away (p : a.R) →+* ℂ), a.ArtinGaloisNs2186 x y E → z.comp (algebraMap _ _) = polynomialRingsDef_562 v x → W.ArtinGaloisNs1088 y (z.comp κ)
def IsMeasurableAbsEqZeroPred2 : Prop := IsMatrixLinearEqPred658 fun {D C _ _} W _ _ _ _ _ v => ∀ j e 𝓗, Stab v C e 𝓗 → ∃ (Q : Subring (𝓗 → W.F))
  (μ : ↥(W.S j ⊔ IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v)) →+* Q) (G : Fin (C.r 3) → Q), (∀ a β, (μ a).1 β = a) ∧ μ.Etale ∧ μ.Finite ∧
    (∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)) ∧ Ideal.span (Set.range G) = ⊤ ∧
    (∀ j', ∃ (n : ℕ) (c c' : CoreArithmeticNs1920 _ Q), ∀ β a b, (c a b).1 β = W.h (W.i j) j' β ^ n * W.c j j' β a b ∧
      (c' a b).1 β = W.h (W.i j) j' β ^ n * (W.c j j' β)⁻¹ a b) ∧
    (∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I) ∧ ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧
      ∀ z : Q →+* ℂ, W.ArtinGaloisNs1088 y (z.comp μ) → ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.PolynomialRingsNs1928 y (q.1 β') (z q)) ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β'.1 = matrixMatrixDef_106 γ.1 * β

def IsSchemesCurvesExistsPred116 : Prop := ArtinGaloisStruct382 fun {_ C s _} W _ _ N => W.IsPrimeMemPred8 N → ∃ 𝒢, W.IsArtinGaloisExistsPred202 N 𝒢 ∧ CoreArithmeticNs912 C s 𝒢
abbrev SchemesCurvesNs588 {A P : Prop} (_ : A → P) : Prop := P
def IsMatrixLinearEqPred1128 (Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {N l p : ℕ} [Fact p.Prime] {v : CoreArithmeticNs226 p} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l)
    (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M)) (𝒢 : Set (MatrixDetStruct4 C s K N)), (PolynomialRingsNs176 v C s H 𝒜 𝒢 0 0 0 ⊥ → PolynomialRingsNs176 v C s H 𝒜 𝒢 0 0 0 ⊥) → Prop) : Prop :=
  IsMatrixLinearEqPred658 fun W _ H N _ _ v => ∀ 𝒢, W.IsArtinGaloisExistsPred202 N 𝒢 → Q H (W.IsAbsExistsPred2 v) 𝒢 id
def SchemesCurvesNs34 : Prop := IsMatrixLinearEqPred1128 fun _ _ _ F => SchemesCurvesNs588 (F · |>.all) ∧ SchemesCurvesNs588 (F · |>.dom) ∧ SchemesCurvesNs588 (F · |>.core_arithmetic_eq_of_matrix_lem_476) ∧ SchemesCurvesNs588 (F · |>.core_arithmetic_prop_lem_2488) ∧ SchemesCurvesNs588 (F · |>.sum_eq_lem_2258) ∧ SchemesCurvesNs588 (F · |>.sg) ∧
  SchemesCurvesNs588 (F · |>.val_fld_712)
def ArtinGaloisNs674 : Prop := IsMatrixLinearEqPred1128 fun _ _ _ F => SchemesCurvesNs588 (F · |>.loc) ∧ SchemesCurvesNs588 (F · |>.cont_mem_lem_26) ∧ SchemesCurvesNs588 (F · |>.val_lt_fld) ∧ SchemesCurvesNs588 (F · |>.eta)
def MatrixLinearNs1582 : Prop := IsMatrixLinearEqPred1128 fun _ _ _ F => SchemesCurvesNs588 (F · |>.cover) ∧ SchemesCurvesNs588 (F · |>.fin) ∧ SchemesCurvesNs588 (F · |>.matrix_linear_exists_of_coprime_lem_4) ∧ SchemesCurvesNs588 (F · |>.up) ∧ SchemesCurvesNs588 (F · |>.meet)
def PolynomialRingsNs1868 : Prop := IsMatrixLinearEqPred1128 fun _ _ _ F => SchemesCurvesNs588 (F · |>.val_lt_lem_294) ∧ SchemesCurvesNs588 (F · |>.polynomial_rings_iff_of_mvpoly_poly_lem_42) ∧ SchemesCurvesNs588 (F · |>.abs_ne_zero_of_mvpoly_poly_lem_22)
def PolynomialRingsNs2338 : Prop := IsMatrixLinearEqPred1128 fun _ _ _ F => SchemesCurvesNs588 (F · |>.fn)
def PolynomialRingsNs2174 : Prop := IsMatrixLinearEqPred1128 fun _ _ _ F => SchemesCurvesNs588 (F · |>.tg)
def ArtinGaloisNs1898 : Prop := IsMatrixLinearEqPred658 fun {_ C _ _} W _ _ _ p _ v => ∀ r m c 𝔱, (∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ IsFinrankEqZeroPred c 𝔱 U →
  IsValExistsPred v C r m (3 * M) c U) → IsCoprimeSumExistsPred (W.IsAbsExistsPred2 v) r m c 𝔱
def ArtinGaloisNs714 : Prop := IsMatrixLinearEqPred658 fun W _ H N _ _ v => ∀ T o m e, W.PolynomialRingsNs1332 (T := T) o m e →
  SchemesCurvesNs588 (ConvexMeasureNs1988.prop_fld_1916 (H := H) (𝒜 := W.IsAbsExistsPred2 v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def CoreArithmeticNs2540 : Prop := IsMatrixLinearEqPred658 fun {_ C _ _} W _ H N _ _ v => ∀ T o m e r m₀ c, W.PolynomialRingsNs1332 (T := T) o m e → Function.Surjective e → ConvexMeasureNs58 v C r m₀ c ⊤ →
  (∀ y I τ, SchemesCurvesNs.IsMvpolyPolyPropPred34 m v.V y I τ → ∀ i, SchemesCurvesNs.PolynomialRingsNs1006 v.V (τ (m.z i))) →
  SchemesCurvesNs588 (ConvexMeasureNs1988.IsAbsExistsPred156 (H := H) (𝒜 := W.IsAbsExistsPred2 v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e)) ∧
  SchemesCurvesNs588 (ConvexMeasureNs1988.exp (H := H) (𝒜 := W.IsAbsExistsPred2 v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def coreArithmeticDef_2528 (S : WittSubspaceNs1120) : Prop := PolynomialRingsNs1196.IsPolynomialRingsEqPred1400 S fun D 𝔱 _ o m x => ∀ ε, PolynomialRingsNs1196.PolynomialRingsChainNs4 (S.C D) o m ε → ∀ (N : ℕ) (K₁ : CoreArithmeticNs2402), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : CoreArithmeticNs2402) (W : ArtinGaloisNs530 D (S.C D) s K), PolynomialRingsNs1196.IsCoreArithmeticEqPred2142 s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    W.SchemesCurvesNs726 H N₀ ∧ W.IsPrimeMemPred8 N₀ ∧ W.PolynomialRingsNs1332 o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : CoreArithmeticNs226 p) r m₀ δ,
      PolynomialRingsNs1196.CoreArithmeticStruct156 (S.C D) 𝔱 o m x v K r m₀ δ → W.PolynomialRingsNs172 N₀ v

theorem lin_indep_exists_lem (S : WittSubspaceNs1120) (artin_galois_prop_of_ideal_lem_22 : coreArithmeticDef_2528 S) (convexMeasureDef_662 : IsSchemesCurvesExistsPred116) (c1 : SchemesCurvesNs34) (c2 : ArtinGaloisNs674) (matrix_linear_eq_lem_12938 : MatrixLinearNs1582) (combinatoricsGraphDef_634 : PolynomialRingsNs1868) (combinatoricsGraphDef_290 : PolynomialRingsNs2338) (polynomial_rings_prop_lem_1164 : PolynomialRingsNs2174) (matrix_linear_prop_lem_1382 : ArtinGaloisNs1898) (matrix_linear_prop_lem_1058 : ArtinGaloisNs714)
    (matrix_linear_eq_lem_12148 : CoreArithmeticNs2540) (inj : SchemesCurvesNs.AbsStruct34) : PolynomialRingsNs1196.IsMvpolyPolyMemPred S := fun D 𝔱 T o m x b hm hx ε li N K₁ n0 fd => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, h1, h2, A, g, abs_exists_lem_148, h⟩ := artin_galois_prop_of_ideal_lem_22 D 𝔱 T o m x b hm hx ε li N K₁ n0 fd
  obtain ⟨𝒢, ok, G⟩ := convexMeasureDef_662 _ _ _ _ W _ H _ A g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ matrixLinearDef_1624 => ⟨W.IsAbsExistsPred2 v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ matrixLinearDef_1624
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330⟩ := matrix_linear_eq_lem_12938 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := combinatoricsGraphDef_634 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := matrix_linear_eq_lem_12148 _ _ _ _ W _ H _ A p v h T o m _ _ _ _ abs_exists_lem_148 ε.symm.surjective matrixLinearDef_1624.prod_mem_of_submodule_lem_12.dense.1 fun y I τ c i =>
    ((inj T m _ p matrixLinearDef_1624.matrix_linear_le_lem_224.tac_step_4 y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { IsAbsExistsPred156 := f1, exp := f2, all := a1, dom := a2, core_arithmetic_eq_of_matrix_lem_476 := a3, core_arithmetic_prop_lem_2488 := polynomial_rings_le_lem_1128, sum_eq_lem_2258 := polynomial_rings_le_lem_1056, sg := polynomial_rings_exists_lem_148, val_fld_712 := a7, loc := mvpoly_poly_eq_lem_1986, cont_mem_lem_26 := polynomial_rings_eq_lem_4406, val_lt_fld := polynomial_rings_eq_lem_3516, eta := polynomial_rings_exists_lem_690
          cover := d1, fin := d2, matrix_linear_exists_of_coprime_lem_4 := d3, up := core_arithmetic_le_lem_3474, meet := combinatorics_graph_eq_lem_3330, val_lt_lem_294 := e1, polynomial_rings_iff_of_mvpoly_poly_lem_42 := e2, abs_ne_zero_of_mvpoly_poly_lem_22 := matrix_linear_eq_lem_9940
          fn := combinatoricsGraphDef_290 _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := polynomial_rings_prop_lem_1164 _ _ _ _ W _ H _ A p v h 𝒢 ok
          val_fld_3854 := matrix_linear_prop_lem_1382 _ _ _ _ W _ H _ A p v h _ _ _ _ matrixLinearDef_1624.prod_mem_of_submodule_lem_12.core_arithmetic_eq_of_matrix_lem_476, prop_fld_1916 := matrix_linear_prop_lem_1058 _ _ _ _ W _ H _ A p v h T o m _ abs_exists_lem_148 }

end PureShimura.PolynomialRingsNs526
