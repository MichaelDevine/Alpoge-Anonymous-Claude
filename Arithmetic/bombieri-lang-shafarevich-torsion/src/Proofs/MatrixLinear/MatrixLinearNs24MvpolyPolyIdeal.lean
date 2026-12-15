module
public import Proofs.SchemesCurves.MatrixLinearNs24SchemesCurvesNs262
public import Proofs.MatrixLinear.MatrixLinearNs8CardSumLt

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

section WittSubspaceNs1084

variable (R : Type) {K C : Type} [CommRing R] [CommRing K] [Algebra R K]

def mvpolyPolyIdealDef_158 (x : C → Kˣ) (c : C) : Subalgebra R K :=
  Algebra.adjoin R (Set.range fun a => ((x a * (x c)⁻¹ : Kˣ) : K))

variable {R} in
structure MvpolyPolyIdealStruct80 (𝔞 : Ideal (MvPolynomial C R)) (x : C → Kˣ) : Prop where
  aeval_eq_zero : ∀ G ∈ 𝔞, aeval (fun a => (x a : K)) G = 0
  polynomial_rings_exists_lem_564 : ∀ (d : ℕ) (G : MvPolynomial C R), G.IsHomogeneous d →
    aeval (fun a => (x a : K)) G = 0 → ∀ c, ∃ N, X c ^ N * G ∈ 𝔞

theorem mvpoly_poly_ideal_exists_lem_12 (x : C → Kˣ) : MvpolyPolyIdealStruct80 (Ideal.span {G : MvPolynomial C R |
    (∃ d, G.IsHomogeneous d) ∧ aeval (fun a => (x a : K)) G = 0}) x :=
  ⟨fun _ hG => (Ideal.span_le (I := RingHom.ker (aeval fun a => (x a : K)))).2
      (fun _ h => h.2) hG,
    fun d _ hG h _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨d, hG⟩, h⟩)⟩⟩

end WittSubspaceNs1084

abbrev IsMvpolyPolyPropPred98 {R C : Type} [CommRing R] [LinearOrder C] (𝔞 : Ideal (MvPolynomial C R))
    (q m : ℕ) : Prop :=
  MatrixLinearNs8.WittSubspaceVanishingNs2 (fun c => LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (X c)))
    (fun m => LinearMap.range ((Ideal.Quotient.mkₐ R 𝔞).toLinearMap ∘ₗ
      (homogeneousSubmodule C R m).subtype)) q m

def IsMvpolyPolyIdealExistsPred22 : Prop :=
  ∀ (R K C : Type) [CommRing R] [CommRing K] [Algebra R K] [Fintype C] [LinearOrder C]
    (𝔞 : Ideal (MvPolynomial C R)) (x : C → Kˣ) (o : C) (n : ℕ), MvpolyPolyIdealStruct80 𝔞 x → x o = 1 →
    IsMvpolyPolyPropPred98 𝔞 2 n → ∀ h : C → K,
      (∀ c c', h c - h c' ∈ mvpolyPolyIdealDef_158 R x c ⊔ mvpolyPolyIdealDef_158 R x c') →
        ∃ z : K, ∀ c, (((x c)⁻¹ : Kˣ) : K) ^ n * (h c - z) ∈ mvpolyPolyIdealDef_158 R x c

def IsMvpolyPolyIdealExistsPred40 : Prop :=
  ∀ (R K C : Type) [CommRing R] [CommRing K] [Algebra R K] [Fintype C] [LinearOrder C]
    [Nonempty C] (𝔞 : Ideal (MvPolynomial C R)) (x : C → Kˣ) (m : ℕ), MvpolyPolyIdealStruct80 𝔞 x →
    IsMvpolyPolyPropPred98 𝔞 1 m → ∀ z : K, (∀ c, (((x c)⁻¹ : Kˣ) : K) ^ m * z ∈ mvpolyPolyIdealDef_158 R x c) →
      ∃ G : MvPolynomial C R, G.IsHomogeneous m ∧ aeval (fun a => (x a : K)) G = z

def IsMvpolyPolyIdealEqZeroPred16 : Prop :=
  ∀ (R K C : Type) [CommRing R] [CommRing K] [Algebra R K] [Fintype C] [LinearOrder C]
    (𝔞 : Ideal (MvPolynomial C R)) (x : C → Kˣ) (m : ℕ), MvpolyPolyIdealStruct80 𝔞 x →
    IsMvpolyPolyPropPred98 𝔞 0 m → ∀ G : MvPolynomial C R, G.IsHomogeneous m →
      aeval (fun a => (x a : K)) G = 0 → G ∈ 𝔞

def MvpolyPolyIdealStruct12 : Prop :=
  ∀ (B C : Type) [CommRing B] [IsNoetherianRing B] [Fintype C] [LinearOrder C] [Nonempty C]
    (𝔞 : Ideal (MvPolynomial C B)), (∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₀ : ℕ, ∀ (R : Type) [CommRing R] (φ : B →+* R) (q m : ℕ), n₀ ≤ m →
      IsMvpolyPolyPropPred98 (𝔞.map (map φ)) q m

def IsMatrixLinearExistsPred454 : Prop :=
  ∀ (R K C : Type) [CommRing R] [CommRing K] [Algebra R K] (x : C → Kˣ) (o : C), x o = 1 →
    (Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪ Set.range fun a => (((x a)⁻¹ : Kˣ) : K))
      = ⊤ → ∀ c v, ∃ τ ∈ mvpolyPolyIdealDef_158 R x c, IsUnit τ ∧ τ * v ∈ mvpolyPolyIdealDef_158 R x c) ∧
    ∀ c c', ∀ v ∈ mvpolyPolyIdealDef_158 R x c,
      ∃ N : ℕ, ((x c * (x c')⁻¹ : Kˣ) : K) ^ N * v ∈ mvpolyPolyIdealDef_158 R x c'

def IsMatrixLinearExistsPred204 : Prop :=
  ∀ (B S R K : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K] [Algebra B S]
    [Algebra B R] [Algebra B K] [Algebra R K] [Algebra S K] [IsScalarTower B R K]
    [IsScalarTower B S K] [Algebra.IsPushout B R S K] (D : Derivation B S S),
    ∃ D' : Derivation R K K, (∀ v, D' (algebraMap S K v) = algebraMap S K (D v)) ∧
      ∀ s : Set S, (∀ v ∈ s, D v ∈ Algebra.adjoin B s) →
        ∀ z ∈ Algebra.adjoin R (algebraMap S K '' s),
          D' z ∈ Algebra.adjoin R (algebraMap S K '' s)

def IsLinIndepSubmoduleMemPred : Prop :=
  ∀ (O B σ : Type) [CommRing O] [CommRing B] [Algebra O B] [Fintype σ] [DecidableEq σ]
    (f : σ → B) (W : B), LinearIndependent B (fun i => KaehlerDifferential.D O B (f i)) →
    (∀ ω : Ω[B⁄O], W • ω ∈ Submodule.span B (Set.range fun i => KaehlerDifferential.D O B (f i))) →
      Nonempty (SchemesCurvesNs160 O f W)

def SumStruct118 : Prop :=
  ∀ (B S : Type) [CommRing B] [CommRing S] [Algebra B S] (g : ℕ)
    (e : Module.Basis (Fin g) S Ω[S⁄B]), ∃ D : Fin g → Derivation B S S,
      (∀ v, KaehlerDifferential.D B S v = ∑ a, D a v • e a) ∧
      (∀ a (m : ℕ) (u v : Fin m → S), e a = ∑ i, u i • KaehlerDifferential.D B S (v i) →
        ∀ b, ∑ i, u i * D b (v i) = if a = b then 1 else 0) ∧
      ∀ s : Set S, (∀ v ∈ s, ∀ a, e.repr (KaehlerDifferential.D B S v) a ∈ Algebra.adjoin B s) →
        ∀ a, ∀ v ∈ Algebra.adjoin B s, D a v ∈ Algebra.adjoin B s

end Arithmetic2.AbelianHeights.MatrixLinearNs24
