module
public import Proofs.MatrixLinear.MatrixLinearNs24MvpolyPolyIdeal

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

def IsMvpolyPolyIdealLtPred20 : Prop :=
  ∀ (B S R K C : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K] [Algebra B S]
    [Algebra B R] [Algebra B K] [Algebra R K] [Algebra S K] [IsScalarTower B R K]
    [IsScalarTower B S K] [Algebra.IsPushout B R S K] [Fintype C] [LinearOrder C] (g n n' : ℕ)
    (𝔞 : Ideal (MvPolynomial C R)) (x : C → Sˣ) (y : C → Kˣ) (o : C)
    (e : Module.Basis (Fin g) S Ω[S⁄B]), n < n' → x o = 1 →
    (∀ a, (y a : K) = algebraMap S K (x a)) →
    Algebra.adjoin B (Set.range (fun a => (x a : S)) ∪ Set.range fun a => (((x a)⁻¹ : Sˣ) : S))
      = ⊤ →
    (∀ c, Algebra.FormallySmooth B (mvpolyPolyIdealDef_158 B x c)) →
    (∀ c a b, e.repr (KaehlerDifferential.D B S ((x a * (x c)⁻¹ : Sˣ) : S)) b ∈ mvpolyPolyIdealDef_158 B x c) →
    (∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ mvpolyPolyIdealDef_158 B x c ∧ v i ∈ mvpolyPolyIdealDef_158 B x c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B S (v i)) →
    Function.Injective (algebraMap R K) → MvpolyPolyIdealStruct80 𝔞 y → IsMvpolyPolyPropPred98 𝔞 2 n →
      ∃ 𝒟 : SchemesCurvesNs262 g n n' C B S R K, 𝒟.base = algebraMap B R ∧ 𝒟.red = algebraMap S K ∧
        𝒟.matrixLinearDef_612 = mvpolyPolyIdealDef_158 B x ∧ 𝒟.artin_galois_eq_lem_7100 = mvpolyPolyIdealDef_158 R y ∧
        (∀ c, 𝒟.pole c = ((y c)⁻¹ : Kˣ)) ∧ 𝒟.origin = o ∧ 𝒟.coframe = e ∧
        ∀ a v, 𝒟.val_fld_3152 a v = e.repr (KaehlerDifferential.D B S v) a

def IsSchemesCurvesEqPred58 : Prop :=
  IsMvpolyPolyIdealExistsPred22 → IsMatrixLinearExistsPred454 → IsMatrixLinearExistsPred204 → SumStruct118 →
    IsMvpolyPolyIdealLtPred20

def IsSchemesCurvesEqPred178 : Prop :=
  ∀ (R K R' K' C : Type) [CommRing R] [CommRing K] [CommRing R'] [CommRing K'] [Algebra R K]
    [Algebra R' K'] (g : ℕ) (D : Fin g → Derivation R K K) (D' : Derivation R' K' K')
    (φ : R →+* R') (ψ : K →+* K') (N : Fin g → R') (y : C → Kˣ),
    (∀ r, ψ (algebraMap R K r) = algebraMap R' K' (φ r)) →
    Algebra.adjoin R (Set.range (fun a => (y a : K)) ∪ Set.range fun a => (((y a)⁻¹ : Kˣ) : K))
      = ⊤ →
    (∀ c, D' (ψ (y c)) = ∑ a, N a • ψ (D a (y c))) → ∀ z, D' (ψ z) = ∑ a, N a • ψ (D a z)

def IsSubmoduleMatrixLePred : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsReduced R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (μ : 𝒟.MatrixLinearNs1306 J L),
    (∀ (A : Type) [Field A] (y : R →+* A), Module.rank A (Submodule.span A
      (Set.range fun z => μ.mvpolyPolyCoeffDef y (𝒟.schemesCurvesDef_20 z))) ≤ r) →
    ∀ (z : Fin (r + 1) → 𝒟.submoduleDef_2 n) (γ : Fin (r + 1) → L),
      (Matrix.of fun i j => μ.form (γ i) (𝒟.schemesCurvesDef_20 (z j))).det = 0

end Arithmetic2.AbelianHeights.MatrixLinearNs24
