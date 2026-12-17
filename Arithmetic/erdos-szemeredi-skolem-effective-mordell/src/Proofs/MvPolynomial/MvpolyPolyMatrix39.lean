module
public import Proofs.WittVector.WittNumberFieldMvpoly11
public import Proofs.MvPolynomial.MvpolyMatrixIdeal8
public import Proofs.Derivation.DerivationKaehlerMvpolyDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g : ℕ}

def aux_sym_10545 (g : ℕ) : Type := FractionRing (aux_sym_765 g)

instance aux_sym_10545.h_step_4 : Field (aux_sym_10545 g) := inferInstanceAs (Field (FractionRing (aux_sym_765 g)))

instance aux_sym_10545.h_step_6 : Algebra (aux_sym_765 g) (aux_sym_10545 g) :=
  inferInstanceAs (Algebra (aux_sym_765 g) (FractionRing (aux_sym_765 g)))

instance aux_sym_10545.h_step_10208 : IsFractionRing (aux_sym_765 g) (aux_sym_10545 g) :=
  inferInstanceAs (IsFractionRing (aux_sym_765 g) (FractionRing (aux_sym_765 g)))

instance aux_sym_10545.h_step_24096 : Algebra ℂ (aux_sym_10545 g) :=
  ((algebraMap (aux_sym_765 g) (aux_sym_10545 g)).comp (algebraMap ℂ (aux_sym_765 g))).toAlgebra

instance aux_sym_10545.h_step_31951 : IsScalarTower ℂ (aux_sym_765 g) (aux_sym_10545 g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance aux_sym_10545.h_step_45486 : Algebra ℚ (aux_sym_10545 g) :=
  ((algebraMap (aux_sym_765 g) (aux_sym_10545 g)).comp (algebraMap ℚ (aux_sym_765 g))).toAlgebra

instance aux_sym_10545.h_step_39472 : IsScalarTower ℚ (aux_sym_765 g) (aux_sym_10545 g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def AuxNs4854 (d : ℕ) (x : aux_sym_10545 g) : Prop :=
  ∃ (e : ℕ) (P Q : aux_sym_765 g), Q ≠ 0 ∧ AuxNs6355 (d + e) P ∧ AuxNs6355 e Q ∧
    x * algebraMap (aux_sym_765 g) (aux_sym_10545 g) Q = algebraMap (aux_sym_765 g) (aux_sym_10545 g) P

namespace Cone

variable (𝒞 : Cone)

abbrev auxDef_10237 : Type := MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ ⧸ 𝒞.I

abbrev aux_sym_4193 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : 𝒞.auxDef_10237 := Ideal.Quotient.mk 𝒞.I G

abbrev auxDef_11 (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : Type := Localization.Away (𝒞.aux_sym_4193 u)

def auxDef_7928 {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) u - MvPolynomial.C ω}

abbrev aux_decl_682 {M : ℕ} (aux_sym_7857 : 𝒞.θ ≃ aux_sym_10374 g M) (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  𝒞.matrixComplexDef_16 aux_sym_7857 (fun y => value y τ) τ

end Cone

structure AuxNs4691 (g M : ℕ) where
  cone : Cone
  aux_sym_7857 : cone.θ ≃ aux_sym_10374 g M
  aux_sym_3847 : cone.Φ ≃ Frame g M
  value : cone.η → Matrix (Fin g) (Fin g) ℂ → ℂ
  c : ℕ
  aux_sym_5219 : 0 < c
  k₁_eq : cone.k₁ = auxDef_4242 g
  aux_sym_2615 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    (∀ G ∈ cone.I, aeval (cone.aux_decl_682 aux_sym_7857 value τ) G = 0) ∧
    (∃ α, aeval (cone.aux_decl_682 aux_sym_7857 value τ) (cone.Δ α) ≠ 0) ∧
    (∃ f, aeval (cone.aux_decl_682 aux_sym_7857 value τ) (cone.W f) ≠ 0) ∧
    ∀ f, aeval (cone.aux_decl_682 aux_sym_7857 value τ) (cone.W f) = c * auxDef_8630 M τ (aux_sym_3847 f)
  ρ : MvPolynomial (cone.θ ⊕ cone.η) ℤ →+* aux_sym_10545 g
  ring_hom_fld_2 : RingHom.ker ρ = cone.I
  alg_hom_fld_23 : ∀ a, ρ (X (Sum.inl a)) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (aux_sym_3115 M (aux_sym_7857 a))
  alg_hom_fld_18 : ∀ f, ρ (cone.W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M (aux_sym_3847 f))
  D : (Fin g → aux_sym_10374 g M) → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  fld_2192 : ∀ E, (D E).IsWeightedHomogeneous cone.aux_sym_257 (g + 2)
  alg_hom_fld_6 : ∀ E, ρ (D E) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M E)
  root : MvPolynomial (cone.θ ⊕ cone.η) ℤ
  fld_2856 : root.IsWeightedHomogeneous cone.aux_sym_257 0
  alg_hom_complex_fld_2 : ρ root = algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M)
  r : ℕ
  ch : Fin r → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  fld_1805 : ∀ k, (ch k).IsWeightedHomogeneous cone.aux_sym_257 (4 ^ g)
  fld_132 : ∀ k, ∃ n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ,
    (∀ σ, n σ ≠ 0 → auxDef_13019 σ) ∧
      ρ (ch k) = ∑ σ, (n σ : aux_sym_10545 g) *
        algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ).1
  fld_2481 : ∀ k, ch k ∉ cone.I
  mvpoly_fld_3 : ∀ F ∈ aux_sym_7552 g M, ∃ (n : ℕ) (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ),
    0 < n ∧ ρ G = n * algebraMap (aux_sym_765 g) (aux_sym_10545 g) F
  aux_sym_9397 : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) k, ∃ (m : ℕ) (F : aux_sym_765 g),
    F ∈ aux_sym_7552 g M ∧ ρ G * ρ (ch k) ^ m = algebraMap (aux_sym_765 g) (aux_sym_10545 g) F
  mvpoly_fld_8 : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) d,
    G.IsWeightedHomogeneous cone.aux_sym_257 d → AuxNs4854 d (ρ G)
  N₀ : ℕ
  fld_1744 : 0 < N₀
  smooth : ∀ N : ℕ, N₀ ∣ N → ∀ k, Algebra.Smooth ℤ (cone.auxDef_11 (C (N : ℤ) * ch k))
  aux_sym_2451 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun f =>
    algebraMap cone.auxDef_10237 (cone.auxDef_11 (C (N : ℤ) * ch k)) (cone.aux_sym_4193 (cone.W f))) = ⊤
  aux_sym_8416 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun E =>
    algebraMap cone.auxDef_10237 (cone.auxDef_11 (C (N : ℤ) * ch k)) (cone.aux_sym_4193 (D E))) = ⊤
  aux_sym_9004 : ∀ N : ℕ, N₀ ∣ N → ∀ k f, cone.W f ∉ cone.I →
    AuxNs60.AuxNs1260 ℤ (fun s => algebraMap cone.auxDef_10237 (cone.auxDef_11 (C (N : ℤ) * ch k))
      (cone.aux_sym_4193 (X (Sum.inl (aux_sym_7857.symm (aux_sym_3847 f s))))))
      (algebraMap cone.auxDef_10237 (cone.auxDef_11 (C (N : ℤ) * ch k)) (cone.aux_sym_4193 (cone.W f)))
  Φ : Polynomial ℤ
  poly_fld_11 : Φ.Monic
  poly_aeval_fld : Polynomial.aeval root Φ ∈ cone.I
  zmod_prime_fld : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → (Φ.map (Int.castRingHom (ZMod p))).Separable
  k₁ : Fin r
  k₂ : Fin r
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
    Polynomial.aeval ω Φ = 0 →
    (cone.auxDef_7928 root ω).IsPrime ∧
    (∀ k', ch k' ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ cone.auxDef_7928 root ω) ∧
    (∀ f, cone.W f ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (cone.W f) ∉ cone.auxDef_7928 root ω) ∧
    (∀ E, D E ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (D E) ∉ cone.auxDef_7928 root ω) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (cone.θ ⊕ cone.η) k ⧸ cone.auxDef_7928 root ω)
      [Ideal.Quotient.mk (cone.auxDef_7928 root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
        Ideal.Quotient.mk (cone.auxDef_7928 root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]
  fld_2583 : ∀ α, ∃ k f E, cone.W f ∉ cone.I ∧ D E ∉ cone.I ∧ ch k * D E * cone.W f ∣ cone.Δ α
  aux_sym_3634 : ∀ k f E,
    C (N₀ : ℤ) * ch k * D E * cone.W f ∈ (cone.I ⊔ Ideal.span (Set.range cone.Δ)).radical

def auxDef_13360 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → Nonempty (AuxNs4691 g M)

theorem AuxNs4691.aux_lem_261 {M : ℕ} (T : AuxNs4691 g M) : T.cone.AuxNs431 g M :=
  ⟨T.k₁_eq, T.aux_sym_7857, T.aux_sym_3847, T.value, T.c, by exact_mod_cast T.aux_sym_5219.ne', T.aux_sym_2615⟩

end aux_sym_5167.aux_sym_6953
