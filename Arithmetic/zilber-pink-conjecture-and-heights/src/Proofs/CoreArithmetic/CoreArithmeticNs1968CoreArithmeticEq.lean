import Proofs.PolynomialRings.CoreArithmeticNs1968CoeffStruct6
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734PrimeExistsPred202
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968
open Matrix PureShimura.CoreArithmeticNs1734 Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106 PolynomialRingsNs232 CoreArithmeticNs28 val_iff_lem_8)
section
variable {D : PolynomialRingsNs280} (s : PolynomialRingsNs1658)
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ}
def IsCoreArithmeticEqPred2674 : Prop := IsMvpolyPolyFinrankExistsPred30 → IsCoprimeCardExistsPred → IsArtinGaloisExistsPred222
def IsIdealPrimeExistsPred20 : Prop := CoreArithmeticNs3716 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e _ => ∀ (R : Type) [CommRing R] (a : CoreArithmeticNs812 e.s.N e.s.m R) (x : R →+* e.w.V) (Z : IsPolynomialRingsEqPred490 e.s.N e.w.V),
  a.ConvexMeasureSitesNs2 p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ CoreArithmeticOneNs e.toPolynomialRingsNs1658 a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, SchemesCurvesNs588 e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      CoreArithmeticNs3732 e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
variable [Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
def IsCoreArithmeticIffPred40 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 15)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => (∀ P : ArtinGaloisNs1088 e, P.ConvexMeasureSitesNs2 → ∃ k y E, ∀ M, CoreArithmeticNs3162 M k P y E) ∧
  (∀ M k (P : ArtinGaloisNs1088 e) y E, ConvexMeasureSitesNs p M → CoreArithmeticNs3162 M k P y E →
    (∀ y' E', CoreArithmeticNs3162 M k P y' E' ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = arithmeticAction γ y ∧ E' * CoreArithmeticNs3762.coeff_deg_sum_mem_lem (submoduleDef_162 γ) = E) ∧
    (∀ Q, PolynomialRingsNs6 P Q → Q.ConvexMeasureSitesNs2 → ∃ y' E', CoreArithmeticNs3162 M k Q y' E') ∧ ∀ j Q k' y' E', CombinatoricsGraphNs820 (p ^ j) P Q → CoreArithmeticNs3162 M k' Q y' E' →
      ∃ α ∈ CoreArithmeticNs1650 D j M (k' * k⁻¹), y' = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y ∧ E' * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = E) ∧
  ∀ (P : ArtinGaloisNs1088 e) h, SchemesCurvesNs922 P h → (∀ M k y E, CoreArithmeticNs3162 M k P y E → PolynomialRingsNs8 e.toPolynomialRingsNs1658 (h⁻¹ * E) 0 y) ∧ ∀ Z, CoreArithmeticNs3798 e 1 Z →
    (∃ Q, MatrixLinearProductsNs P h Z Q) ∧ ∀ Q, MatrixLinearProductsNs P h Z Q → SchemesCurvesNs922 Q (h * ex e.H Z) ∧ ∀ Q', MatrixLinearProductsNs P h Z Q' → CoreArithmeticNs1734.Eq Q Q'
def IsCoreArithmeticExistsPred178 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 15)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ C p _} e _ => ∀ M k (P : ArtinGaloisNs1088 e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), ConvexMeasureSitesNs p M →
  ArtinGaloisNs1958 P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, CoreArithmeticNs3762.SchemesCurvesNs6 c i f₀ → ∀ κ f, PolynomialRingsNs232 C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, PolynomialRingsNs6 P Q →
      ArtinGaloisNs1958 Q c (ev.toRingHom.comp F) h' → CoreArithmeticNs3162 M k Q y E → CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def IsCoreArithmeticExistsPred262 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 16)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ C p _} e _ => ∀ M k (P : ArtinGaloisNs1088 e) h y E Z w, ConvexMeasureSitesNs p M → SchemesCurvesNs922 P h → CoreArithmeticNs3162 M k P y E → CoreArithmeticNs3798 e 1 Z →
  CoreArithmeticNs1946 e.toPolynomialRingsNs1658 (h⁻¹ * E) Z w → ∃ i, CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i y ∧ ∀ κ f, PolynomialRingsNs232 C e.v M κ f → ∃ S : PowerSeries e.w.V,
    CoeffStruct6 (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      MatrixLinearProductsNs P h ((ev .X).1 • Z) Q → CoreArithmeticNs3162 M k Q y' E' → CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def IsCoreArithmeticEqPred1966 : Prop := CoreArithmeticNs1734.IsCoreArithmeticExistsPred260 → IsCoreArithmeticExistsPred36 → IsCoreArithmeticExistsPred110 → IsPolynomialRingsExistsPred156 → IsMvpolyPolyFinrankExistsPred30 → IsMvpolyPolyDerivExistsPred → IsPolynomialRingsEqPred1606 → IsPolynomialRingsExistsPred318 → IsIdealPrimeExistsPred20 → IsPolynomialRingsExistsPred68 → IsCoreArithmeticIffPred40 → IsCoreArithmeticExistsPred178 → IsCoreArithmeticExistsPred262
def IsCoreArithmeticExistsPred388 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 15)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => ∀ Λ (P : ArtinGaloisNs1088 e) (Δ : ArtinGaloisNs88 Λ P), (SchemesCurvesNs922 P (e.C Δ.h) → ∃ ev, Δ.ArtinGaloisNs2186 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.ArtinGaloisNs2186 ρ U ev g → SchemesCurvesNs922 U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, CoreArithmeticNs3798 e 1 Z → MatrixLinearProductsNs U g Z Q → Z ∈ contDef_50 e.toPolynomialRingsNs1658 Λ →
    ∃ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g', Δ.ArtinGaloisNs2186 ρ Q matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g') ∧ ∀ (B : ℕ) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : _ →+* e.w.V), 0 < B → (∀ x, matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (.C x) = e.ι x) →
      (∀ i, e.v.ν (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', AbelianHeightsNs112 e.H e.μ Λ Z ∧ CoreArithmeticNs3798 e B Z ∧ MatrixLinearProductsNs U g Z Q ∧ Δ.ArtinGaloisNs2186 ρ Q matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g')
def IsCoreArithmeticLePred294 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 17)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D C p _} e _ => ∀ M k Λ (P : ArtinGaloisNs1088 e) (Δ : ArtinGaloisNs88 Λ P) ρ U ev g y E U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' y' E', ConvexMeasureSitesNs p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.ArtinGaloisNs2186 ρ U ev g → CoreArithmeticNs3162 M k U y E → Δ.ArtinGaloisNs2186 ρ U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' → CoreArithmeticNs3162 M k U' y' E' →
  (∀ S, MatrixLinearNs806.ConvexMeasureGenNs D M S → MatrixLinearNs556 e.toPolynomialRingsNs1658 Λ (g⁻¹ * E) S → MatrixLinearNs556 e.toPolynomialRingsNs1658 Λ (g'⁻¹ * E') S) ∧ ∀ κ f, PolynomialRingsNs232 C e.v M κ f →
    (∀ m, CoreArithmeticNs28 D f y m → matrix_linear_le_lem_4 C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, AbelianHeightsNs112 e.H e.μ Λ Z → CoreArithmeticNs3798 e B Z →
      MatrixLinearProductsNs U g Z Q → CoreArithmeticNs3162 M k Q x F → matrix_linear_le_lem_4 C e.v κ f x ≤ p ^ (-A)) → matrix_linear_le_lem_4 C e.v κ f y' ≤ ρ ^ (A / B)
def IsCoreArithmeticEqPred2754 : Prop := CoreArithmeticNs1734.IsCoreArithmeticExistsPred260 → IsPolynomialRingsExistsPred156 → IsMvpolyPolyFinrankExistsPred30 → IsPolynomialRingsExistsPred68 → IsCoreArithmeticIffPred40 → IsCoreArithmeticExistsPred178 → IsCoreArithmeticExistsPred262 → IsCoreArithmeticExistsPred388 → IsCoreArithmeticLePred294
def IsCoreArithmeticExistsPred266 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 17)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : ArtinGaloisNs1088 e) h h' y E y' E' d α Z x F x' F', ConvexMeasureSitesNs p M → SchemesCurvesNs922 U h → SchemesCurvesNs922 U' h' →
  CoreArithmeticNs3162 M k U y E → CoreArithmeticNs3162 M k' U' y' E' → CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α → y' = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y → E' * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = E → CoreArithmeticNs3798 e 2 Z → CoreArithmeticNs3798 e 2 ((h'⁻¹ * h) *ᵥ Z) →
  MatrixLinearProductsNs U h Z Q → MatrixLinearProductsNs U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → CoreArithmeticNs3162 M k Q x F → CoreArithmeticNs3162 M k' Q' x' F' →
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, x' = arithmeticAction γ' (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α (arithmeticAction γ x))
def IsCoreArithmeticEqPred2096 : Prop := IsPolynomialRingsExistsPred156 → IsMvpolyPolyFinrankExistsPred30 → IsPolynomialRingsExistsPred68 → IsCoreArithmeticIffPred40 → IsCoreArithmeticExistsPred262 → IsCoreArithmeticExistsPred266
def IsCoreArithmeticLePred438 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 18)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D C p _} e c => ∀ M k k' Λ (P P' : ArtinGaloisNs1088 e) (Δ : ArtinGaloisNs88 Λ P) (Δ' : ArtinGaloisNs88 Λ P') (r j a : ℕ) A U U' A' h_eventually_hyp_180 h_sum_eventually_hyp h_step_hyp_25672
  h_step_hyp_13796 g₁ g₂ g₃ g₄ y E y' E', ConvexMeasureSitesNs p M → 0 < r → CoreArithmeticNs2000 C e.v j a → Δ.ArtinGaloisNs2186 (p ^ (-1 / r : ℝ)) A h_eventually_hyp_180 g₁ → Δ.ArtinGaloisNs2186 (p ^ (-1 / r : ℝ)) U h_sum_eventually_hyp g₂ →
  Δ'.ArtinGaloisNs2186 (p ^ (-1 / r : ℝ)) U' h_step_hyp_25672 g₃ → Δ'.ArtinGaloisNs2186 (p ^ (-1 / r : ℝ)) A' h_step_hyp_13796 g₄ → CombinatoricsGraphNs820 (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → CoreArithmeticNs3162 M k A y E → CoreArithmeticNs3162 M k' A' y' E' → ∀ κ f m, PolynomialRingsNs232 C e.v M κ f → CoreArithmeticNs28 D f y m →
    ∃ β ∈ CoreArithmeticNs1650 D j M (k * k'⁻¹), matrix_linear_le_lem_4 C e.v κ f (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def IsCoreArithmeticEqPred894 : Prop := CoreArithmeticNs1734.IsCoreArithmeticExistsPred260 → IsPolynomialRingsExistsPred156 → IsArtinGaloisExistsPred568 → IsCoreArithmeticIffPred40 → IsCoreArithmeticExistsPred388 → IsCoreArithmeticLePred294 → IsCoreArithmeticExistsPred266 → IsCoreArithmeticLePred438
def IsArtinGaloisEqPred804 : Prop := CoreArithmeticNs1734.IsCoreArithmeticExistsPred260 → IsCoreArithmeticExistsPred352 → IsCoreArithmeticExistsPred36 → IsPolynomialRingsExistsPred156 → IsPolyExistsPred36 → IsPolynomialRingsMemPred16 → IsPolynomialRingsEventuallyPred30 → IsArtinGaloisExistsPred568 → IsCoreArithmeticIffPred40 → IsCoreArithmeticExistsPred388 → IsCoreArithmeticLePred294 → IsCoreArithmeticLePred438 → IsPrimeExistsPred170 → IsCoprimeExistsPred40
end PureShimura.CoreArithmeticNs1968
