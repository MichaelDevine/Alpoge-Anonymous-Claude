import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceNs8

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties

def PolynomialRingsStruct188 {σ : WittSubspaceNs8} {A J' : Type} [CommRing A] (G' : J' → CombinatoricsGraphNs8 σ.N' A) (P P₂ : ConvexMeasureNs1584 σ A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) x, ArtinGaloisNs2186 (gen G') φ x → ∀ β β', eval₂ φ x (P.h β) ≠ 0 → eval₂ φ x (P₂.h β') ≠ 0 →
    ∀ w, (∀ a, w a ∈ tangent_2 (gen G') φ x) → P₂.sum_eq_lem_32 φ β' x w = P.sum_eq_lem_32 φ β x w

def IsNormMemPred {σ : WittSubspaceNs8} (J : Type) {J' : Type} (ϑ : ConvexMeasureStruct4 σ J') : Prop := IsTensorLiouvilleEqPred48 J J' fun p U _ G' P =>
  ∀ (G₂ : (Fin p → ℂ) → J → MatrixLinearNs2040 σ.N) P₂, AbelianHeightsNs8 U G₂ G' P₂ → (∀ y ∈ U, PolynomialRingsStruct188 (G' y) (P y) (P₂ y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P₂ y v‖ = ‖mvpoly_poly_tot_deg_ne_zero_lem ϑ G' P y v‖

def IsPolynomialRingsExistsPred182 : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : WittSubspaceNs8) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : ConvexMeasureNs86 σ.N' J') (ϑ : ConvexMeasureStruct4 σ J') (ν : (J' → MatrixLinearNs2040 σ.N') → ConvexMeasureNs1584 σ ℂ → ℝ),
    ContSuppStruct (σ.r * σ.n) σ.d' 0 0 c θ ∧ NormStruct8 J u u' θ ϑ ν ∧ IsNormMemPred J ϑ

end ProjectiveVarieties
