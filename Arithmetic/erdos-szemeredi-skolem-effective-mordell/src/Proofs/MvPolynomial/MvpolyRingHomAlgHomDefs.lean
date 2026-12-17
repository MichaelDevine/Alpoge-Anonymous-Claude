module
public import Proofs.MvPolynomial.MvpolyDetSubmoduleDefs
public import Proofs.WittVector.WittNumberFieldMvpoly11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs60

structure Cone.AuxNs5676 (𝒞 : Cone) {k : Type} [Field k] {𝒮 : AuxNs1802 k} (𝒜 : AuxStruct20 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  mvpoly_alg_hom_fld : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  aux_sym_2146 : Function.Surjective toBase
  fld_1298 : Function.Surjective mvpoly_alg_hom_fld
  ring_hom_fld_8 : RingHom.ker toBase = 𝒞.I
  ring_hom_fld : RingHom.ker mvpoly_alg_hom_fld = 𝒞.I.map (map (Int.castRingHom k))
  fld_2137 : ∀ G, 𝒮.red (toBase G) = mvpoly_alg_hom_fld (map (Int.castRingHom k) G)
  aux_sym_3218 : ∀ d, ∀ c ∈ 𝒮.grade d, ∃ G, G.IsWeightedHomogeneous 𝒞.aux_sym_257 d ∧ mvpoly_alg_hom_fld G = c
  index : 𝒮.Frame ↪ 𝒞.Φ
  aux_sym_7810 : 𝒮.Frame → 𝒮.Coord → 𝒞.θ
  frame_eq : ∀ f i, 𝒮.frame f i = toBase (X (.inl (aux_sym_7810 f i)))
  aux_sym_3578 : ∀ f, 𝒮.jacobian f = toBase (𝒞.W (index f))
  fld_1176 : ∀ φ, φ ∉ Set.range index → mvpoly_alg_hom_fld (map (Int.castRingHom k) (𝒞.W φ)) = 0
  covers : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (α : 𝒞.A),
    IsUnit (x (𝒮.red (toBase (𝒞.Δ α)))) → 𝒜.AuxNs295 x
  regular : ∀ (x : 𝒮.Red →ₐ[k] k) (α : 𝒞.A), x (𝒮.red (toBase (𝒞.Δ α))) ≠ 0 →
    𝒜.AuxNs315 (x : 𝒮.Red →+* k) ∧ ∃ f, x (𝒮.red (𝒮.jacobian f)) ≠ 0

def Cone.auxDef_11317 (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∃ (𝒮 : AuxNs1802 (aux_sym_1256.aux_sym_7932 p)) (𝒜 : AuxStruct20 𝒮), Nonempty (𝒞.AuxNs5676 𝒜) ∧ 𝒮.dim = g ∧
      𝒮.aux_sym_257 p = (p * e + b : ℕ)

namespace AuxNs60

def auxDef_887 : Prop := ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.auxDef_11317 g e b → 𝒞.auxDef_208 g e b

def mvpolyDef_203 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (k : Type) [CommRing k] (d : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k),
    G.IsWeightedHomogeneous 𝒞.aux_sym_257 d → ∃ G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k,
      G'.IsWeightedHomogeneous 𝒞.aux_sym_257 d ∧ G'.totalDegree ≤ d + c ∧
        G - G' ∈ 𝒞.I.map (map (Int.castRingHom k))

def ringHomAlgHomPrimeDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone) (𝒮 : AuxNs1802 k)
    (𝒜 : AuxStruct20 𝒮) (ρ : 𝒞.AuxNs5676 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), AuxNs1965 p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.mvpoly_alg_hom_fld (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def auxDef_9325 : Prop := wittRingHomPrimeDef_4 → ringHomAlgHomPrimeDef_5

def mvpolyRingHomAlgHomDef_19 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (𝒮 : AuxNs1802 k)
    (𝒜 : AuxStruct20 𝒮) (ρ : 𝒞.AuxNs5676 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : AuxStruct4 k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.mvpoly_alg_hom_fld (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.aux_sym_7810 f i))).coeff 1) P

def auxDef_14238 : Prop := mvpolyDef_203 → mvpolyRingHomAlgHomDef_19

def auxDef_5316 : Prop :=
  wittRingHomPrimeDef_4 → ringHomAlgHomPrimeDef_5 → mvpolyRingHomAlgHomDef_19 → ringHomAlgHomPrimeDef_4 → auxDef_887

end AuxNs60

end aux_sym_5167.aux_sym_6953
