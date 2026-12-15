module
public import Proofs.MatrixLinear.MatrixLinearNs24MatrixLinearNs708

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

def ArtinGaloisNs80.IsMvpolyPolyPropPred210 {k : Type} [Field k] {𝒮 : MatrixLinearNs708 k} {R : Type} [CommRing R]
    [Algebra k R] (M : ArtinGaloisNs80 𝒮 R) (p : ℕ) (P : 𝒮.ArtinGaloisNs38 → 𝒮.Frame → MvPolynomial 𝒮.Coord R) :
    Prop :=
  ∃ (δ : M.val_fld_1912 → R) (h_step_hyp_18264 : 𝒮.Frame → Fin 𝒮.dim → M.schemesCurvesDef_320.forms)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.schemesCurvesDef_320.forms), CoreArithmeticNs1076 p M.schemesCurvesDef_320.base 1 δ ∧
    (∀ f, M.schemesCurvesDef_320.IsSchemesCurvesPropPred106 p (M.schemesCurvesDef_726 f) δ (h_step_hyp_18264 f) (ϖ f)) ∧
    ∀ l f, P l f = M.schemesCurvesDef_750.polynomial l.1 l.2 (h_step_hyp_18264 f) (ϖ f)

def MatrixLinearNs52.IsCoreArithmeticPropPred10 {k : Type} [Field k] {𝒮 : MatrixLinearNs708 k} (𝒜 : MatrixLinearNs52 𝒮) (p : ℕ)
    (P : 𝒮.ArtinGaloisNs38 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop :=
  𝒜.gen.IsMvpolyPolyPropPred210 p (fun l f => map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) (P l f)) ∧
    ∀ a, (𝒜.loc a).IsMvpolyPolyPropPred210 p fun l f => map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (P l f)

def PolynomialRingsNs1744 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (ε : R)
    (δ : B → R), CoreArithmeticNs1076 p 𝒟.base ε δ → ∃ ϖ, 𝒟.SchemesCurvesNs68 p ε δ ϖ

theorem polynomial_rings_eq_lem_1328 (h : IsPrimeExistsPred22) (h' : IsPrimeExistsPred192) : PolynomialRingsNs1744 := by
  intro p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  obtain ⟨δ', prop_fld_1140⟩ := h p g n n' ι B S R K 𝒟 ε δ hδ
  exact h' p g n n' ι B S R K 𝒟 ε δ δ' prop_fld_1140

def IsPrimeExistsPred182 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : MatrixLinearNs708 k) (R : Type)
    [CommRing R] [Nontrivial R] [Algebra k R] (M : ArtinGaloisNs80 𝒮 R), ∃ P, M.IsMvpolyPolyPropPred210 p P

def IsPolynomialRingsEqPred152 : Prop := IsPrimeExistsPred228 → IsPrimeEqZeroPred2 → PolynomialRingsNs1744 → IsPrimeExistsPred182

def IsMvpolyPolyPrimeEqPred14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : MatrixLinearNs708 k)
    (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] (M : ArtinGaloisNs80 𝒮 R)
    (P : 𝒮.ArtinGaloisNs38 → 𝒮.Frame → MvPolynomial 𝒮.Coord R) (l : 𝒮.ArtinGaloisNs38) (f : 𝒮.Frame)
    (Q : MvPolynomial 𝒮.Coord R) (κ : R), M.IsMvpolyPolyPropPred210 p P →
    IsUnit (M.coord (𝒮.red (𝒮.jacobian f))) →
    (∀ δ ϖ, CoreArithmeticNs1076 p M.schemesCurvesDef_320.base 1 δ → M.schemesCurvesDef_320.SchemesCurvesNs68 p 1 δ ϖ →
      eval (fun i => δ (algebraMap _ _ (𝒮.frame f i))) Q =
        κ * M.coord (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * M.schemesCurvesDef_750.mvpolyPolyMatrixDef_126 (RingHom.id R)
          l.1 l.2 fun a => M.schemesCurvesDef_750.mvpolyPolyCoeffDef (RingHom.id R) (ϖ a)) → Q = C κ * P l f

def IsPolynomialRingsEqPred1414 : Prop :=
  IsPrimeEqZeroPred2 → PolynomialRingsNs1744 → IsPrimeEqPred → IsMvpolyPolyEqPred50 → IsMvpolyPolyPrimeEqPred14

def PolynomialRingsNs70 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : MatrixLinearNs708 k)
    (𝒜 : MatrixLinearNs52 𝒮), ∃ P, 𝒜.IsCoreArithmeticPropPred10 p P

def AbelianHeightsNs386 : Prop := IsPrimeExistsPred182 → IsMvpolyPolyPrimeEqPred14 → IsPrimeEqPred → PolynomialRingsNs70

def IsMvpolyPolyPrimeEqPred10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : MatrixLinearNs708 k)
    (𝒜 : MatrixLinearNs52 𝒮) (P : 𝒮.ArtinGaloisNs38 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.IsCoreArithmeticPropPred10 p P →
    ∀ (t : kˣ) (z : k) l f,
      eval₂ (C.comp ((𝒜.matrixLinearDef_136 t).val_fld_4256 : 𝒮.Red →+* 𝒮.Red))
        (fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p)) (P l f) =
          (t : k) ^ 𝒮.mvpolyPolyIdealDef p • P l f

def IsPolynomialRingsEqPred484 : Prop := IsPrimeDegExistsPred → IsPrimeEqPred → IsMvpolyPolyPrimeEqPred14 → IsMvpolyPolyPrimeEqPred10

def IsMvpolyPolyPrimeExistsPred86 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : MatrixLinearNs708 k)
    (𝒜 : MatrixLinearNs52 𝒮) (P : 𝒮.ArtinGaloisNs38 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.IsCoreArithmeticPropPred10 p P →
    ∀ l f, (P l f).totalDegree ≤ 𝒮.dim ∧
      (∀ I : 𝒮.Coord →₀ ℕ, (P l f).coeff I = 0 ∨
        ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.mvpolyPolyIdealDef p ∧ (P l f).coeff I ∈ 𝒮.grade d) ∧
      ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
        eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P l f) = eval₂ x t (P l f)

def IsPolynomialRingsEqPred192 : Prop :=
  MvpolyPolyMatrixStruct42 → SubmoduleStruct90 → IsMvpolyPolyEqPred136 → IsMvpolyPolyPrimeEqPred10 → IsMvpolyPolyPrimeExistsPred86

def IsMvpolyPolyPrimeEqPred8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : MatrixLinearNs708 k)
    (𝒜 : MatrixLinearNs52 𝒮) (P : 𝒮.ArtinGaloisNs38 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.IsCoreArithmeticPropPred10 p P →
    ∀ l (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.CoreArithmeticNs150 x →
      CoreArithmeticNs1076 p (x.comp 𝒮.red) 1 δ → ∀ f f',
        x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.value_2 x δ f (P l f) =
          x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.value_2 x δ f' (P l f')

def IsPolynomialRingsEqPred1222 : Prop := IsPrimeExistsPred228 → IsPrimeEqPred16 → IsMvpolyPolyPrimeEqPred8

def IsMvpolyPolyPrimeExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : MatrixLinearNs708 k)
    (𝒜 : MatrixLinearNs52 𝒮) (P : 𝒮.ArtinGaloisNs38 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.IsCoreArithmeticPropPred10 p P →
    ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.Regular2 x →
      x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def IsPolynomialRingsEqPred854 : Prop := IsPrimeEqPred58 → IsMvpolyPolyPrimeExistsPred

def IsPolynomialRingsEqPred962 : Prop := IsSumExistsPred22 → IsMvpolyPolyPrimeExistsPred16 → IsPrimeExistsPred174

theorem polynomial_rings_prop_lem_986 (h₁ : PolynomialRingsNs70) (h₂ : IsMvpolyPolyPrimeExistsPred86) (h₃ : IsMvpolyPolyPrimeEqPred8)
    (h₄ : IsMvpolyPolyPrimeExistsPred) : IsMvpolyPolyPrimeExistsPred16 := by
  intro p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := h₁ p k 𝒮 𝒜
  exact ⟨P, fun l => ⟨fun f => (h₂ p k 𝒮 𝒜 P hP l f).1, fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.1,
    fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.2, h₃ p k 𝒮 𝒜 P hP l⟩, h₄ p k 𝒮 𝒜 P hP⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs24
