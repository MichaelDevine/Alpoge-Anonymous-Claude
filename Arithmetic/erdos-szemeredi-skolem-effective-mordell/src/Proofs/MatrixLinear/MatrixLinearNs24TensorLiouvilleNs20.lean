module
public import Proofs.MatrixLinear.MatrixLinearNs24LinIndepStruct12

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

def SchemesCurvesNs262.MatrixLinearNs1306.TensorLiouvilleNs20 {g n n' : ℕ} {ι B S R K J L : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : SchemesCurvesNs262 g n n' ι B S R K}
    (μ : 𝒟.MatrixLinearNs1306 J L) (r : ℕ) : Prop :=
  ∀ (z : Fin (r + 1) → 𝒟.submoduleDef_2 n) (γ : Fin (r + 1) → L),
    (Matrix.of fun i j => μ.form (γ i) (𝒟.schemesCurvesDef_20 (z j))).det = 0

def IsMatrixDetEqZeroPred : Prop :=
  ∀ (A κ η : Type) [CommRing A] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (j : η ↪ κ) (M : Matrix κ κ A),
    (∀ ρ : η → κ, (M.submatrix ρ j).det = 0) → M.det = 0

def IsSubmoduleMemPred10 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K)
    (μ : 𝒟.MatrixLinearNs1306 J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), μ.TensorLiouvilleNs20 r →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.mvpolyPolyCoeffDef y (𝒟.schemesCurvesDef_20 z))) →
      μ.mvpolyPolyMatrixDef_126 y β γ u = μ.mvpolyPolyMatrixDef_126 y β γ u'

def IsMatrixLinearEqPred1510 : Prop := IsMatrixDetEqZeroPred → IsSubmoduleMemPred10

def IsMatrixLinearLePred28 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (μ : 𝒟.MatrixLinearNs1306 J L),
    Module.rank R (𝒟.submoduleDef_2 n) ≤ r + 1 → μ.TensorLiouvilleNs20 r

def IsPrimeEqPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K)
    (h_step_hyp_48896 : SchemesCurvesNs262 g n n' ι B' S' R' K') (φ : 𝒟.SchemesCurvesNs576 h_step_hyp_48896) (μ : 𝒟.MatrixLinearNs1306 J L)
    (μ' : h_step_hyp_48896.MatrixLinearNs1306 J L) (u v : R') (f : σ → B) (W : B) (F : SchemesCurvesNs160 ℤ f W) (δ : B → R)
    (h_step_hyp_18264 : Fin g → 𝒟.forms) (ϖ : σ → Fin g → 𝒟.forms) (δ' : B → R') (h_step_hyp_49572 : Fin g → h_step_hyp_48896.forms)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ'.TensorLiouvilleNs20 r →
    μ.PolynomialRingsValuesNs μ' φ u v → CoreArithmeticNs1076 p 𝒟.base 1 δ → 𝒟.IsSchemesCurvesPropPred106 p F δ h_step_hyp_18264 ϖ →
    CoreArithmeticNs1076 p (φ.mvpolyPolySuppDef_80.comp 𝒟.base) 1 δ' → φ.SchemesCurvesNs68 p 1 δ' h_step_hyp_49572 →
      eval₂ φ.mvpolyPolySuppDef_80 (fun i => δ' (f i)) (μ.polynomial β γ h_step_hyp_18264 ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.mvpolyPolySuppDef_80 (𝒟.base W) ^ (p * g) *
          μ'.mvpolyPolyMatrixDef_126 (RingHom.id R') β γ fun a => μ'.mvpolyPolyCoeffDef (RingHom.id R') (h_step_hyp_49572 a)

def IsMatrixLinearEqPred1354 : Prop := IsPrimeEqZeroPred2 → IsMatrixLinearExistsPred6 → IsMatrixDetSumEqPred → IsSubmoduleMemPred10 → IsPrimeEqPred

def IsPrimeEqPred16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (μ : 𝒟.MatrixLinearNs1306 J L)
    (f f' : σ → B) (W W' : B) (F : SchemesCurvesNs160 ℤ f W) (F' : SchemesCurvesNs160 ℤ f' W') (δ : B → R)
    (h_step_hyp_18264 h_step_hyp_14386 : Fin g → 𝒟.forms) (ϖ h_step_hyp_49572 : σ → Fin g → 𝒟.forms) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ.TensorLiouvilleNs20 r →
    CoreArithmeticNs1076 p 𝒟.base 1 δ → 𝒟.IsSchemesCurvesPropPred106 p F δ h_step_hyp_18264 ϖ → 𝒟.IsSchemesCurvesPropPred106 p F' δ h_step_hyp_14386 h_step_hyp_49572 →
    CoreArithmeticNs1076 p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * eval₂ y (fun i => η (f i)) (μ.polynomial β γ h_step_hyp_18264 ϖ) =
        y (𝒟.base W) ^ (p * g) * eval₂ y (fun i => η (f' i)) (μ.polynomial β γ h_step_hyp_14386 h_step_hyp_49572)

def IsMatrixLinearEqPred1116 : Prop :=
  IsPrimeEqZeroPred2 → IsMatrixLinearExistsPred6 → IsMatrixDetSumEqPred → IsSubmoduleMemPred10 → IsPrimeEqPred16

def IsMvpolyPolyEqPred50 : Prop :=
  ∀ (k G σ : Type) [Field k] [Infinite k] [CommRing G] [Algebra k G] (P Q : MvPolynomial σ G),
    (∀ t : σ → k, eval (fun i => algebraMap k G (t i)) P = eval (fun i => algebraMap k G (t i)) Q)
      → P = Q

def IsMvpolyPolyEqPred136 : Prop :=
  ∀ (k T σ : Type) [Field k] [Infinite k] [CommRing T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T), (∀ z : k, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def ComplexAnalyticNs98 : Prop := IsMvpolyPolyEqPred50 → IsMvpolyPolyEqPred136

end Arithmetic2.AbelianHeights.MatrixLinearNs24
