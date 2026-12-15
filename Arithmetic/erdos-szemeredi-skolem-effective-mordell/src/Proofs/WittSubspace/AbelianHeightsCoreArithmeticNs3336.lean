module
public import Proofs.MatrixLinear.MatrixLinearNs24MatrixLinearNs708
public import Proofs.WittSubspace.AbelianHeightsCone

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial MatrixLinearNs24

structure Cone.CoreArithmeticNs3336 (𝒞 : Cone) {k : Type} [Field k] {𝒮 : MatrixLinearNs708 k} (𝒜 : MatrixLinearNs52 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  mvpoly_poly_fld : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  surj_eq_lem_6 : Function.Surjective toBase
  surj_fld_4 : Function.Surjective mvpoly_poly_fld
  prop_fld_2384 : RingHom.ker toBase = 𝒞.I
  prop_fld_774 : RingHom.ker mvpoly_poly_fld = 𝒞.I.map (map (Int.castRingHom k))
  prop_fld_1686 : ∀ G, 𝒮.red (toBase G) = mvpoly_poly_fld (map (Int.castRingHom k) G)
  sum_exists_lem_64 : ∀ d, ∀ c ∈ 𝒮.grade d, ∃ G, G.IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef d ∧ mvpoly_poly_fld G = c
  index : 𝒮.Frame ↪ 𝒞.Φ
  convexMeasureDef_638 : 𝒮.Frame → 𝒮.Coord → 𝒞.θ
  frame_eq : ∀ f i, 𝒮.frame f i = toBase (X (.inl (convexMeasureDef_638 f i)))
  deriv_eq_lem_320 : ∀ f, 𝒮.jacobian f = toBase (𝒞.W (index f))
  prop_fld_908 : ∀ φ, φ ∉ Set.range index → mvpoly_poly_fld (map (Int.castRingHom k) (𝒞.W φ)) = 0
  covers : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (α : 𝒞.A),
    IsUnit (x (𝒮.red (toBase (𝒞.Δ α)))) → 𝒜.CoreArithmeticNs150 x
  regular : ∀ (x : 𝒮.Red →ₐ[k] k) (α : 𝒞.A), x (𝒮.red (toBase (𝒞.Δ α))) ≠ 0 →
    𝒜.Regular2 (x : 𝒮.Red →+* k) ∧ ∃ f, x (𝒮.red (𝒮.jacobian f)) ≠ 0

def Cone.IsPrimeExistsPred198 (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∃ (𝒮 : MatrixLinearNs708 (MatrixLinearNs370.AlgClosureLoc6 p)) (𝒜 : MatrixLinearNs52 𝒮), Nonempty (𝒞.CoreArithmeticNs3336 𝒜) ∧ 𝒮.dim = g ∧
      𝒮.mvpolyPolyIdealDef p = (p * e + b : ℕ)

namespace MatrixLinearNs24

def IsWittSubspaceLtPred4 : Prop := ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.IsPrimeExistsPred198 g e b → 𝒞.IsWeightedHomogPrimeTotDegExistsPred g e b

def IsMvpolyPolyWeightedHomogExistsPred30 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (k : Type) [CommRing k] (d : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k),
    G.IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef d → ∃ G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k,
      G'.IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef d ∧ G'.totalDegree ≤ d + c ∧
        G - G' ∈ 𝒞.I.map (map (Int.castRingHom k))

def IsPrimeCoeffExistsPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone) (𝒮 : MatrixLinearNs708 k)
    (𝒜 : MatrixLinearNs52 𝒮) (ρ : 𝒞.CoreArithmeticNs3336 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), CoreArithmeticNs1076 p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.mvpoly_poly_fld (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def IsWittSubspaceEqPred1052 : Prop := IsWittPrimeCoeffEqPred → IsPrimeCoeffExistsPred2

def IsMvpolyPolyWeightedHomogExistsPred50 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (𝒮 : MatrixLinearNs708 k)
    (𝒜 : MatrixLinearNs52 𝒮) (ρ : 𝒞.CoreArithmeticNs3336 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : CoreArithmeticNs16 k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.mvpoly_poly_fld (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.convexMeasureDef_638 f i))).coeff 1) P

def IsWittSubspaceEqPred1594 : Prop := IsMvpolyPolyWeightedHomogExistsPred30 → IsMvpolyPolyWeightedHomogExistsPred50

def IsWittSubspaceEqPred622 : Prop :=
  IsWittPrimeCoeffEqPred → IsPrimeCoeffExistsPred2 → IsMvpolyPolyWeightedHomogExistsPred50 → IsPrimeExistsPred174 → IsWittSubspaceLtPred4

end MatrixLinearNs24

end Arithmetic2.AbelianHeights
