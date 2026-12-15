module
public import Proofs.WittSubspace.AbelianHeightsCoreArithmeticNs3336

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial MatrixLinearNs24

structure Cone.MvpolyPolyStruct84 (𝒞 : Cone) {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) {𝒮 : MatrixLinearNs708 k} (𝒜 : MatrixLinearNs52 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  mvpoly_poly_fld : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  surj_eq_lem_6 : Function.Surjective toBase
  surj_fld_4 : Function.Surjective mvpoly_poly_fld
  prop_fld_2384 : RingHom.ker toBase = 𝒞.I
  prop_fld_774 : RingHom.ker mvpoly_poly_fld = 𝒞.I.map (map (Int.castRingHom k)) ⊔ J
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

def Cone.CoreArithmeticNs3336.wittSubspaceDef_228 {𝒞 : Cone} {k : Type} [Field k] {𝒮 : MatrixLinearNs708 k} {𝒜 : MatrixLinearNs52 𝒮}
    (ρ : 𝒞.CoreArithmeticNs3336 𝒜) : 𝒞.MvpolyPolyStruct84 ⊥ 𝒜 :=
  { ρ with prop_fld_774 := by rw [sup_bot_eq, ρ.prop_fld_774] }

def Cone.mvpolyPolyIdealDef_192 (𝒞 : Cone) (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) {k : Type} [Field k] (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  Ideal.span {map (Int.castRingHom k) root - C ω}

def Cone.IsMvpolyPolyWeightedHomogExistsPred (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (p₀ : ℕ),
    root.IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → (q.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p))).Separable ∧
      ∀ ω : MatrixLinearNs370.AlgClosureLoc6 p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : MatrixLinearNs708 (MatrixLinearNs370.AlgClosureLoc6 p)) (𝒜 : MatrixLinearNs52 𝒮),
          Nonempty (𝒞.MvpolyPolyStruct84 (𝒞.mvpolyPolyIdealDef_192 root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.mvpolyPolyIdealDef p = (p * e + b : ℕ)

def Cone.IsMvpolyPolyPropPred168 (𝒞 : Cone) (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (g w c : ℕ) : Prop :=
  ∀ (D : Type) [Finite D] (x : D → ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.IsWittSubspacePropPred52 (x j)) →
    (∀ j, ∀ G ∈ J, aeval (fun l => (x j l).coeff 0) G = 0) →
      ∃ P : 𝒞.Φ → CoreArithmeticNs16 k 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2) w ∧
          (P f).totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0) ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A), 𝒞.IsWittSubspacePropPred52 y →
          (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')) ∧
          ∀ f (t : WittVector p A), t.coeff 0 = 1 →
            ev k _ (fun l => t ^ 𝒞.mvpolyPolyIdealDef l * y l) (P f) = ev k _ y (P f)

namespace MatrixLinearNs24

def IsWittSubspaceLtPred20 : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.IsMvpolyPolyWeightedHomogExistsPred g e b → 𝒞.IsWeightedHomogPrimeTotDegExistsPred g e b

def IsMvpolyPolyIdealExistsPred12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone)
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : MatrixLinearNs708 k) (𝒜 : MatrixLinearNs52 𝒮)
    (ρ : 𝒞.MvpolyPolyStruct84 J 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
    (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), CoreArithmeticNs1076 p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.mvpoly_poly_fld (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def IsWittSubspaceEqPred676 : Prop := IsWittPrimeCoeffEqPred → IsMvpolyPolyIdealExistsPred12

def IsMvpolyPolyWeightedHomogExistsPred18 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : MatrixLinearNs708 k) (𝒜 : MatrixLinearNs52 𝒮)
    (ρ : 𝒞.MvpolyPolyStruct84 J 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : CoreArithmeticNs16 k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.mvpoly_poly_fld (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.convexMeasureDef_638 f i))).coeff 1) P

def IsWittSubspaceEqPred1062 : Prop := IsMvpolyPolyWeightedHomogExistsPred30 → IsMvpolyPolyWeightedHomogExistsPred18

def IsMvpolyPolyIdealExistsPred102 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : MatrixLinearNs708 k) (𝒜 : MatrixLinearNs52 𝒮) (w : ℕ),
    Nonempty (𝒞.MvpolyPolyStruct84 J 𝒜) → 0 < 𝒮.dim → 𝒮.mvpolyPolyIdealDef p = w →
      𝒞.IsMvpolyPolyPropPred168 p J 𝒮.dim w c

def IsWittSubspaceEqPred1016 : Prop :=
  IsWittPrimeCoeffEqPred → IsMvpolyPolyIdealExistsPred12 → IsMvpolyPolyWeightedHomogExistsPred18 → IsPrimeExistsPred174 → IsMvpolyPolyIdealExistsPred102

def IsWittSubspaceEqPred784 : Prop := IsMvpolyPolyIdealExistsPred102 → IsWittSubspaceLtPred20

end MatrixLinearNs24

end Arithmetic2.AbelianHeights
