module
public import Proofs.MatrixLinear.MatrixLinearNs24PrimeEqPred8
public import Proofs.SchemesCurves.MatrixLinearNs24SchemesCurvesNs262

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

def LinIndepStruct12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (ε : R)
    (δ : B → R), CoreArithmeticNs1076 p 𝒟.base ε δ → ∀ c, ∃ δ' : S → K, CoreArithmeticNs1076 p 𝒟.red (algebraMap R K ε) δ' ∧
      (∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) ∧
      ∀ v ∈ 𝒟.matrixLinearDef_612 c, δ' v ∈ 𝒟.artin_galois_eq_lem_7100 c

def IsPolynomialRingsEqPred814 : Prop := IsPrimeExistsPred228 → LinIndepStruct12

def IsPrimeSumExistsPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] [CharP A p]
    (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (π : S →+* A) (h : S → A), CoreArithmeticNs1076 p π 0 h →
    (∀ b, h (algebraMap B S b) = 0) → ∃ γ : Fin g → A,
      (∀ v, h v = ∑ a, π (𝒟.val_fld_3152 a v) ^ p * γ a) ∧
      ∀ a (m : ℕ) (u v : Fin m → S),
        (∀ b, ∑ i, u i * 𝒟.val_fld_3152 b (v i) = if a = b then 1 else 0) →
          γ a = ∑ i, π (u i) ^ p * h (v i)

def IsMatrixLinearEqPred372 : Prop := IsPrimeExistsPred122 → IsPrimeSumExistsPred2

def IsPrimeExistsPred22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (ε : R)
    (δ : B → R), CoreArithmeticNs1076 p 𝒟.base ε δ → ∃ δ' : S → K, 𝒟.ConvexMeasureNs256 p ε δ δ'

def IsMatrixLinearEqPred362 : Prop := LinIndepStruct12 → IsPrimeSumExistsPred2 → IsPrimeExistsPred22

def IsPrimeExistsPred192 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (ε : R)
    (δ : B → R) (δ' : S → K), 𝒟.ConvexMeasureNs256 p ε δ δ' → ∃ ϖ : Fin g → 𝒟.forms, 𝒟.SchemesCurvesNs68 p ε δ ϖ

def IsMatrixLinearEqPred430 : Prop := IsPrimeEqPred136 → IsPrimeSumExistsPred2 → IsPrimeExistsPred192

def IsMatrixLinearExistsPred6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K B' S' R' K' I : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP K' p] [Fintype I]
    (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (h_step_hyp_48896 : SchemesCurvesNs262 g n n' ι B' S' R' K') (φ : 𝒟.SchemesCurvesNs576 h_step_hyp_48896)
    (ε : I → R) (δ : I → B → R) (ϖ : I → Fin g → 𝒟.forms) (ε' : R') (δ' : B → R')
    (h_step_hyp_49572 : Fin g → h_step_hyp_48896.forms) (t : I → R') (w : R'),
    (∀ i, 𝒟.SchemesCurvesNs68 p (ε i) (δ i) (ϖ i)) → φ.SchemesCurvesNs68 p ε' δ' h_step_hyp_49572 →
    w * ε' = ∑ i, t i * φ.mvpolyPolySuppDef_80 (ε i) →
    (∀ b, w * δ' b = ∑ i, t i * φ.mvpolyPolySuppDef_80 (δ i b)) →
      ∀ a, ∃ z : h_step_hyp_48896.submoduleDef_2 n, w • ∑ c, φ.matrix c a ^ p • h_step_hyp_49572 c =
        ∑ i, t i • φ.push (ϖ i a) + h_step_hyp_48896.schemesCurvesDef_20 z

def IsWittSubspaceEqPred1508 : Prop := IsPrimeSumExistsPred2 → IsMatrixLinearExistsPred6

def IsSumExistsPred36 : Prop :=
  ∀ (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (E : Derivation R K K) (c : ι),
    (∀ z ∈ 𝒟.artin_galois_eq_lem_7100 c, E z ∈ 𝒟.artin_galois_eq_lem_7100 c) →
      ∃ l : Fin g → K, (∀ a, l a ∈ 𝒟.artin_galois_eq_lem_7100 c) ∧ ∀ z, E z = ∑ a, l a * 𝒟.field a z

def IsPrimeExistsPred176 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K),
    ∃ Ψ : Fin g → 𝒟.forms →ₗ[R] 𝒟.artin_galois_eq_lem_7100 𝒟.origin, (∀ b z, Ψ b (𝒟.schemesCurvesDef_20 z) = 0) ∧
      ∀ ε δ ϖ, 𝒟.SchemesCurvesNs68 p ε δ ϖ → ∀ a b,
        Ψ b (ϖ a) = algebraMap R _ (if a = b then ε else 0)

def IsMatrixLinearEqPred58 : Prop := IsPrimeExistsPred154 → IsPrimeEqPred26 → IsSumExistsPred36 → IsPrimeExistsPred176

def IsMatrixDetSumEqPred : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (μ : 𝒟.MatrixLinearNs1306 J L)
    (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A)
    (N : Matrix (Fin g) (Fin g) A),
    μ.mvpolyPolyMatrixDef_126 y β γ (fun a => ∑ c, N c a • u c) = N.det * μ.mvpolyPolyMatrixDef_126 y β γ u

def IsSubmoduleLePred28 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K)
    (μ : 𝒟.MatrixLinearNs1306 J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), Module.rank R (𝒟.submoduleDef_2 n) ≤ r + 1 →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.mvpolyPolyCoeffDef y (𝒟.schemesCurvesDef_20 z))) →
      μ.mvpolyPolyMatrixDef_126 y β γ u = μ.mvpolyPolyMatrixDef_126 y β γ u'

def IsMatrixLinearEqPred1130 : Prop := IsLinIndepMatrixDetEqZeroPred → IsSubmoduleLePred28

def IsPrimeEqPred58 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] [Fintype L] [Fintype σ]
    [Field A] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (μ : 𝒟.MatrixLinearNs1306 J L) (ε : R) (δ₀ : B → R)
    (δ : σ → B → R) (h_step_hyp_18264 : Fin g → 𝒟.forms) (ϖ : σ → Fin g → 𝒟.forms) (y : R →+* A) (t : σ → A)
    (e : 𝒟.artin_galois_eq_lem_7100 𝒟.origin →+* A) (β : Fin r → J), μ.MatrixLinearNs30 → 𝒟.SchemesCurvesNs68 p ε δ₀ h_step_hyp_18264 →
    (∀ s, 𝒟.SchemesCurvesNs68 p 0 (δ s) (ϖ s)) → y ε ≠ 0 → (∀ a, e (algebraMap R _ a) = y a) →
    LinearIndependent A (fun b => μ.mvpolyPolyCoeffDef y (𝒟.schemesCurvesDef_20 (μ.func (β b)))) →
      ∃ γ, MvPolynomial.eval₂ y t (μ.polynomial β γ h_step_hyp_18264 ϖ) ≠ 0

def IsMatrixLinearEqPred858 : Prop := IsPrimeExistsPred176 → IsLinIndepMatrixDetExistsPred2 → IsPrimeEqPred58

def IsPrimeEqZeroPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B R σ : Type) [CommRing B] [CommRing R] [CharP R p] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) (F : SchemesCurvesNs160 ℤ f W) (π : B →+* R) (δ : B → R),
    CoreArithmeticNs1076 p π 1 δ →
      CoreArithmeticNs1076 p π (π W ^ p) (F.sumDef_594 p π δ) ∧ (∀ i, CoreArithmeticNs1076 p π 0 (F.schemesCurvesDef_286 p π i)) ∧
      (∀ j, F.sumDef_594 p π δ (f j) = 0) ∧
      (∀ i j, F.schemesCurvesDef_286 p π i (f j) = if i = j then π W ^ p else 0) ∧
      ∀ (A : Type) [CommRing A] [CharP A p] (x : R →+* A) (ε : A) (δ' : B → A),
        CoreArithmeticNs1076 p (x.comp π) ε δ' → ∀ b, x (π W) ^ p * δ' b =
          ε * x (F.sumDef_594 p π δ b) + ∑ i, δ' (f i) * x (F.schemesCurvesDef_286 p π i b)

def IsMatrixLinearEqPred2028 : Prop := IsPrimeExistsPred122 → IsPrimeEqZeroPred2

def IsPrimeDegExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K)
    (Γ : 𝒟.DegDegStruct) (φ : 𝒟.SchemesCurvesNs576 𝒟) (t : Rˣ) (z : R) (δ : B → R) (ϖ : Fin g → 𝒟.forms),
    (∀ d, ∀ v ∈ Γ.degree d, φ.onFun (𝒟.red v) = ((t ^ d : Rˣ) : R) • 𝒟.red v) →
    𝒟.SchemesCurvesNs68 p 1 δ ϖ → ∃ δ' : B → R, CoreArithmeticNs1076 p (φ.mvpolyPolySuppDef_80.comp 𝒟.base) 1 δ' ∧
      (∀ b ∈ Γ.val_fld_1308 1, δ' b = (t : R) ^ p * δ b + z * 𝒟.base b ^ p) ∧ φ.SchemesCurvesNs68 p 1 δ' ϖ

def IsMatrixLinearEqPred834 : Prop := WittSubspaceStruct16 → IsPrimeEqPred136 → IsPrimeDegExistsPred

def PolynomialRingsRepresentsNs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [IsDomain R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K)
    (h_step_hyp_48896 : SchemesCurvesNs262 g n n' ι B' S' R' K') (φ : 𝒟.SchemesCurvesNs576 h_step_hyp_48896) (μ : 𝒟.MatrixLinearNs1306 J L)
    (μ' : h_step_hyp_48896.MatrixLinearNs1306 J L) (u v : R') (f : σ → B) (W : B) (F : SchemesCurvesNs160 ℤ f W) (δ : B → R)
    (h_step_hyp_18264 : Fin g → 𝒟.forms) (ϖ : σ → Fin g → 𝒟.forms) (δ' : B → R') (h_step_hyp_49572 : Fin g → h_step_hyp_48896.forms)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R' (h_step_hyp_48896.submoduleDef_2 n) ≤ r + 1 →
    μ.PolynomialRingsValuesNs μ' φ u v → CoreArithmeticNs1076 p 𝒟.base 1 δ → 𝒟.IsSchemesCurvesPropPred106 p F δ h_step_hyp_18264 ϖ →
    CoreArithmeticNs1076 p (φ.mvpolyPolySuppDef_80.comp 𝒟.base) 1 δ' → φ.SchemesCurvesNs68 p 1 δ' h_step_hyp_49572 →
      MvPolynomial.eval₂ φ.mvpolyPolySuppDef_80 (fun i => δ' (f i)) (μ.polynomial β γ h_step_hyp_18264 ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.mvpolyPolySuppDef_80 (𝒟.base W) ^ (p * g) *
          μ'.mvpolyPolyMatrixDef_126 (RingHom.id R') β γ fun a => μ'.mvpolyPolyCoeffDef (RingHom.id R') (h_step_hyp_49572 a)

def IsMatrixLinearEqPred1488 : Prop := IsPrimeEqZeroPred2 → IsMatrixLinearExistsPred6 → IsMatrixDetSumEqPred → IsSubmoduleLePred28 → PolynomialRingsRepresentsNs

def IsPrimeEqPred132 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [IsDomain R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (μ : 𝒟.MatrixLinearNs1306 J L)
    (f f' : σ → B) (W W' : B) (F : SchemesCurvesNs160 ℤ f W) (F' : SchemesCurvesNs160 ℤ f' W') (δ : B → R)
    (h_step_hyp_18264 h_step_hyp_14386 : Fin g → 𝒟.forms) (ϖ h_step_hyp_49572 : σ → Fin g → 𝒟.forms) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R (𝒟.submoduleDef_2 n) ≤ r + 1 →
    CoreArithmeticNs1076 p 𝒟.base 1 δ → 𝒟.IsSchemesCurvesPropPred106 p F δ h_step_hyp_18264 ϖ → 𝒟.IsSchemesCurvesPropPred106 p F' δ h_step_hyp_14386 h_step_hyp_49572 →
    CoreArithmeticNs1076 p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * MvPolynomial.eval₂ y (fun i => η (f i)) (μ.polynomial β γ h_step_hyp_18264 ϖ) =
        y (𝒟.base W) ^ (p * g) *
          MvPolynomial.eval₂ y (fun i => η (f' i)) (μ.polynomial β γ h_step_hyp_14386 h_step_hyp_49572)

def IsMatrixLinearEqPred1932 : Prop := IsPrimeEqZeroPred2 → IsMatrixLinearExistsPred6 → IsMatrixDetSumEqPred → IsSubmoduleLePred28 → IsPrimeEqPred132

end Arithmetic2.AbelianHeights.MatrixLinearNs24
