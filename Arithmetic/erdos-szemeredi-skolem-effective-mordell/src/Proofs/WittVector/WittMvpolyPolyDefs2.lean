module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs60

structure Cone.MvpolyIdealRingHomStruct (𝒞 : Cone) {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) {𝒮 : AuxNs1802 k} (𝒜 : AuxStruct20 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  mvpoly_alg_hom_fld : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  aux_sym_2146 : Function.Surjective toBase
  fld_1298 : Function.Surjective mvpoly_alg_hom_fld
  ring_hom_fld_8 : RingHom.ker toBase = 𝒞.I
  ring_hom_fld : RingHom.ker mvpoly_alg_hom_fld = 𝒞.I.map (map (Int.castRingHom k)) ⊔ J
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

def Cone.AuxNs5676.auxDef_2697 {𝒞 : Cone} {k : Type} [Field k] {𝒮 : AuxNs1802 k} {𝒜 : AuxStruct20 𝒮}
    (ρ : 𝒞.AuxNs5676 𝒜) : 𝒞.MvpolyIdealRingHomStruct ⊥ 𝒜 :=
  { ρ with ring_hom_fld := by rw [sup_bot_eq, ρ.ring_hom_fld] }

def Cone.mvpolyIdealDef_42 (𝒞 : Cone) (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) {k : Type} [Field k] (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  Ideal.span {map (Int.castRingHom k) root - C ω}

def Cone.mvpolyPolyPrimeDef (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (p₀ : ℕ),
    root.IsWeightedHomogeneous 𝒞.aux_sym_257 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → (q.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p))).Separable ∧
      ∀ ω : aux_sym_1256.aux_sym_7932 p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : AuxNs1802 (aux_sym_1256.aux_sym_7932 p)) (𝒜 : AuxStruct20 𝒮),
          Nonempty (𝒞.MvpolyIdealRingHomStruct (𝒞.mvpolyIdealDef_42 root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.aux_sym_257 p = (p * e + b : ℕ)

def Cone.wittMvpolyIdealDef_10 (𝒞 : Cone) (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (g w c : ℕ) : Prop :=
  ∀ (D : Type) [Finite D] (x : D → aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.aux_decl_954 (x j)) →
    (∀ j, ∀ G ∈ J, aeval (fun l => (x j l).coeff 0) G = 0) →
      ∃ P : 𝒞.Φ → AuxStruct4 k 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) w ∧
          (P f).totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0) ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) A), 𝒞.aux_decl_954 y →
          (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')) ∧
          ∀ f (t : WittVector p A), t.coeff 0 = 1 →
            ev k _ (fun l => t ^ 𝒞.aux_sym_257 l * y l) (P f) = ev k _ y (P f)

namespace AuxNs60

def auxDef_2804 : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.mvpolyPolyPrimeDef g e b → 𝒞.auxDef_208 g e b

def mvpolyIdealRingHomDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone)
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : AuxNs1802 k) (𝒜 : AuxStruct20 𝒮)
    (ρ : 𝒞.MvpolyIdealRingHomStruct J 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
    (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), AuxNs1965 p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.mvpoly_alg_hom_fld (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def auxDef_5847 : Prop := wittRingHomPrimeDef_4 → mvpolyIdealRingHomDef_6

def mvpolyIdealRingHomDef_18 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : AuxNs1802 k) (𝒜 : AuxStruct20 𝒮)
    (ρ : 𝒞.MvpolyIdealRingHomStruct J 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : AuxStruct4 k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.mvpoly_alg_hom_fld (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.aux_sym_7810 f i))).coeff 1) P

def auxDef_9403 : Prop := mvpolyDef_203 → mvpolyIdealRingHomDef_18

def mvpolyIdealPrimeDef_8 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : AuxNs1802 k) (𝒜 : AuxStruct20 𝒮) (w : ℕ),
    Nonempty (𝒞.MvpolyIdealRingHomStruct J 𝒜) → 0 < 𝒮.dim → 𝒮.aux_sym_257 p = w →
      𝒞.wittMvpolyIdealDef_10 p J 𝒮.dim w c

def auxDef_8967 : Prop :=
  wittRingHomPrimeDef_4 → mvpolyIdealRingHomDef_6 → mvpolyIdealRingHomDef_18 → ringHomAlgHomPrimeDef_4 → mvpolyIdealPrimeDef_8

def auxDef_6736 : Prop := mvpolyIdealPrimeDef_8 → auxDef_2804

end AuxNs60

end aux_sym_5167.aux_sym_6953
