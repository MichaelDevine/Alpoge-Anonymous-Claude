import Proofs.SchemesCurves.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs3068
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix MvPowerSeries CoreArithmeticNs1734
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open Ideal (span)
section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
variable {p} {m : ℕ} (U V : SchemesCurvesNs794 p W m)
variable {U V}
end
def IsCoreArithmeticExistsPred124 : Prop := CoreArithmeticNs3068 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e r _ => ∀ m (U V : SchemesCurvesNs794 p e.W m) π, MatrixLinearNs2814 U V π → U.AbelianHeightsNs490 → Nontrivial V.S → ∀ z ∈ U.CoreArithmeticStepNs2,
  ∃ (f : U.S →+* MatrixLinearNs1250 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f
section
variable (p : ℕ) {n l m : ℕ} (H : ArtinGaloisNs1828 n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
variable {p H μ σ} {k : ℕ} {a : CoreArithmeticNs812 n m R} {U J : SchemesCurvesNs794 p W m}
end
def CoreArithmeticNs3866 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.Y.CoreArithmeticNs2664) (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : ArtinGaloisNs1828 n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → CoreArithmeticNs812 n m R →
    SchemesCurvesNs794 p W m → Prop) : Prop := CoreArithmeticNs494 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : SchemesCurvesNs794 p W m), SchemesCurvesNs410 p W → Lift p σ → Q p H μ σ a U
theorem CoreArithmeticNs3866.up {h_step_hyp_25842 h_step_hyp_11836 h_step_hyp_20562 : ℕ} {Sₜ h_step_hyp_39674 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q} (h_step_hyp_44006 : CoreArithmeticNs3866 (h_step_hyp_11836 := h_step_hyp_25842) (Sₜ := h_step_hyp_39674) Q) [h_eq_hyp_5898 : PureShimuraBounds.Y.AbelianHeightsNs314 Sₜ h_step_hyp_39674 h_step_hyp_20562]
    [PureShimuraBounds.Y.Le (Nat.add h_step_hyp_25842 h_step_hyp_20562) h_step_hyp_11836] : CoreArithmeticNs3866 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) Q := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs494.up h_step_hyp_44006
def IsIdealMemPred6 : Prop := CoreArithmeticNs2020 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : CoreArithmeticNs1920 _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  MatrixLinearNs34 H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring F) → IsSchemesCurvesMemPred4 H g
def IsCoreArithmeticIffPred54 : Prop := CoreArithmeticNs3866 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (artin_galois_exists_of_poly_lem H μ (a.G.map x)) →
    ∃ I : PolynomialRingsNs1006 p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : PolynomialRingsNs1006 p H μ σ k a U), (∀ V π, MatrixLinearNs2814 U V π → ∃ I', I.MatrixLinearNs760 I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, MatrixLinearNs1720 p A → Lift p φ → CoreArithmeticNs2796 p H a φ (z.comp I.x) G → (CoreArithmeticNs3732 H μ G ↔ z.comp I.c.φ = φ.comp z)
def IsCoreArithmeticExistsPred198 : Prop := CoreArithmeticNs3866 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 6)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : PolynomialRingsNs1006 p H μ σ 0 a U) k,
  (∀ u : CoreArithmeticNs1920 n U.S, I₀.c.G = coeffDef_30 p H μ U.S * u → IsSchemesCurvesMemPred4 H u) →
  ∃ (J : SchemesCurvesNs794 p W m) (I : PolynomialRingsNs1006 p H μ σ k a J) (π : U.S →+* J.S), IsMatrixInjIffPred I π I₀.x
def IsCoreArithmeticExistsPred396 : Prop := CoreArithmeticNs3866 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : PolynomialRingsNs1006 p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, MatrixLinearNs1720 p A →
  Lift p φ → CoreArithmeticNs2796 p H I.c φ z G → (∃ Z u, AbelianHeightsNs112 H μ ⊤ Z ∧ IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) u ∧ LinearRecurrenceNatNs8 p k u 1 ∧ G = coeffDef_30 p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ AbelianHeightsNs22 p H μ σ N, ∃ G', coreArithmeticDef_382 p H μ ⊤ G' ∧ ConvexMeasureCellNs6 φ G G' (x.map (z.comp U.j))
def IsCoreArithmeticEqPred1174 : Prop := CoreArithmeticNs494 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : CoreArithmeticNs812 _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.ConvexMeasureSitesNs2 p H μ Λ' → (∀ i, IsSumEqPred30 H a a' (a.d i) (RingHom.id R) η Γ) → CoreArithmeticNs2796 p H a' a.φ η G' → ConvexMeasureCellNs6 a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    MatrixLinearNs1720 p A → Lift p φ → CoreArithmeticNs2796 p H a φ z G₁ → CoreArithmeticNs2796 p H a' φ (z.comp η) G₂ → ConvexMeasureCellNs6 φ G₁ G₂ (Γ.map z)
def IsCoreArithmeticEqZeroPred32 : Prop := CoreArithmeticNs494 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : CoreArithmeticNs812 n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → CoreArithmeticNs1920 n (MvPowerSeries ι A)) Γ', MatrixLinearNs1720 p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, CoreArithmeticNs3732 H μ (Γ s) ∧ ∀ d : MatrixLinearRingNs4 (MvPowerSeries ι A), (∀ c, d (C c) = 0) → IsSumEqPred30 H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def IsCoreArithmeticExistsPred390 : Prop := CoreArithmeticNs3716 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e _ => ∀ N, (∀ Γ : CoreArithmeticNs1920 e.s.N e.W, CoreArithmeticNs3786 p e.H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) N Γ → LinearRecurrenceNatNs8 p (2 * N + 1) (Γ.map e.artinGaloisDef_1360) Γ →
    ∃ x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N, ∃ g, MatrixLinearNs34 e.H.L g ∧ Γ * coeffDef_30 p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (CoreArithmeticNs1920 e.s.N e.W), ↑s ⊆ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N ∧ ∀ x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N, ∃! x', x' ∈ s ∧
    ∃ g : CoreArithmeticNs1920 e.s.N e.W, IsUnit g ∧ x = g * x'
def IsCoreArithmeticExistsPred480 : Prop := CoreArithmeticNs3716 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, SchemesCurvesNs752 p φ φ (RingHom.id O) →
  AbelianHeightsNs112 e.H e.μ ⊤ Z → IsArtinGaloisNeZeroPred6 e.H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) u → LinearRecurrenceNatNs8 p (4 * N + 1) u 1 → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (coeffDef_30 p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N, ∃ g, MatrixLinearNs34 e.H.L g ∧
    abelianHeightsDef_598 φ (coeffDef_30 p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def IsCoreArithmeticExistsPred30 : Prop := CoreArithmeticNs3716 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (CoreArithmeticNs1920 e.s.N e.W)), ↑S ⊆ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360 →
  (∀ g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360, LinearRecurrenceNatNs8 p k g 1 ∨ g ∈ MatrixLinearNs1452.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    MatrixLinearNs1762 e.H π i ∧ (∀ ν (u : e.Wˣ), IsMvpolyPolyTotDegEqZeroPred2 e.H π i ν → e.artinGaloisDef_1360 u = u → LinearRecurrenceNatNs8 p 1 (h * e.H.tensorPower ν u) (e.H.tensorPower ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360
end PureShimura.ArtinGaloisNs1838
