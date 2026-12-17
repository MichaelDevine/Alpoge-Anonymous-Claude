module
public import Proofs.WittVector.WittGaloisNumberField2
public import Proofs.WittVector.WittMvpolyPoly18

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.Core

def polyRingHomCoeffDef : Prop :=
  ∀ (B : Type) [CommRing B] (m a : B[X]), m.Monic → ∃ (t : B) (g : B[X]), g.natDegree ≤ m.natDegree ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R) (ι : Type) [Fintype ι] (ρ : ι → R),
      Function.Injective ρ → m.map χ = ∏ i, (X - C (ρ i)) →
      χ t = ∑ i, a.eval₂ χ (ρ i) ∧ g.map χ = ∏ i, (X - C (a.eval₂ χ (ρ i)))) ∧
    ∀ (R : Type) [CommRing R] (χ : B →+* R), IsUnit (χ (g.coeff 0)) → IsCoprime (m.map χ) (a.map χ)

structure aux_sym_2427 (R η ζ A : Type) (E : ζ → Type) where
  s : ∀ i, A → E i
  aux_sym_5344 : ∀ i, E i → R
  ep' : ∀ i, E i → R
  z : ∀ i, E i → R
  aux_sym_2 : A → R
  be : A → R
  aux_sym_7971 : A → R
  y : η → A → R
  ia : ζ → A → R
  ib : ζ → A → R
  vp : R
  β : R
  aux_sym_8261 : R

namespace aux_sym_2427
variable {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : aux_sym_2427 R η ζ A E)

def g' (i : ζ) (σ : E i) : R := ∏ σ' ∈ Finset.univ.erase σ, (T.aux_sym_5344 i σ - T.aux_sym_5344 i σ')

def aux_sym_9907 (i : ζ) (a : E i → R) : R[X] := ∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.aux_sym_5344 i σ'))

def aux_sym_6666 : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → R := fun j a => T.aux_sym_2 a *
  j.elim ![1, T.vp, T.aux_sym_7971 a] (Sum.elim (T.y · a) fun v => ![T.aux_sym_5344 v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)

def AuxNs149 (k₁ k₂ : ℕ) : Prop :=
  (∀ i a, T.ia i a * T.g' i (T.s i a) = T.vp ∧ T.ib i a * (T.ep' i (T.s i a) * T.g' i (T.s i a)) = T.vp) ∧
    (∀ a, T.aux_sym_7971 a * T.β * T.vp ^ (k₁ + 1) = T.be a) ∧ T.aux_sym_8261 * ∑ a, T.aux_sym_2 a ^ k₂ = T.vp

def aux_sym_4531 : Set R :=
  {t | t = T.aux_sym_8261 ∨
    (∃ i k, t = (∏ σ, (X - C (T.aux_sym_5344 i σ))).coeff k ∨ t = (T.aux_sym_9907 i (T.ep' i)).coeff k ∨
      t = (T.aux_sym_9907 i (T.ep' i * T.z i)).coeff k) ∨
    (∃ j k, t = (∏ a, (X - C (T.aux_sym_6666 j a))).coeff k) ∨
    ∃ μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ, (∀ j, μ j < Fintype.card A) ∧ t = ∑ a, ∏ j, T.aux_sym_6666 j a ^ μ j}
end aux_sym_2427

def finsetEvalDef : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) (i : ι),
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).eval (θ i) =
      a i * ∏ σ' ∈ Finset.univ.erase i, (θ i - θ σ')

def coeffSumProdDef : Prop :=
  ∀ (K S : Type) [Field K] [CommRing S] [Algebra K S] (aux_sym_5171 : ℕ → Submodule K S) (η ι : Type) [Fintype η] [Fintype ι]
    (y : η → ι → S), Monotone aux_sym_5171 → (1 : S) ∈ aux_sym_5171 0 → (∀ a b, aux_sym_5171 a * aux_sym_5171 b ≤ aux_sym_5171 (a + b)) →
    (∀ a k, (∏ i, (X - C (y a i))).coeff k ∈ aux_sym_5171 1) →
    (∀ μ : η → ℕ, (∀ a, μ a < Fintype.card ι) → ∑ i, ∏ a, y a i ^ μ a ∈ aux_sym_5171 1) →
    ∀ (b : S) (k : ℕ) (μ : η → ℕ), b ∈ aux_sym_5171 k → ∑ i, b * ∏ a, y a i ^ μ a ∈ aux_sym_5171 (k + ∑ a, μ a + 1)

def aux_sym_5555 (c aux_sym_6518 k : ℕ) : ℕ := 2 * c * (k + aux_sym_6518) + 1

def wittPrimeCardDef : Prop :=
  ∀ δ n : ℕ, ∃ aux_sym_10311 : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (aux_sym_6518 k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : aux_sym_2427 (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : AuxStruct4 K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.AuxNs149 (aux_sym_10311 * aux_sym_6518) (aux_sym_5555 aux_sym_10311 aux_sym_6518 k) → T.vp.coeff 0 ≠ 0 →
    T.aux_sym_4531 ⊆ Set.range r → R ∈ submoduleDef_45 p _ K 1 k → R ∈ submoduleDef_45 p _ K (Sum.elim 0 1) aux_sym_6518 →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ aux_sym_5167.V.aux_sym_280.submoduleDef_114 p K n r (2 * aux_sym_5555 aux_sym_10311 aux_sym_6518 k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

def mvpolyAevalDef_89 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) (R : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) fun _ : ζ => n) (Ω : Type) [Field Ω]
    [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) Ω] (j : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) →ₐ[aux_sym_4249.aux_sym_1256.aux_sym_7932 p] Ω)
    (y : aux_sym_3628 p ζ Ω), 0 < n → Function.Injective j →
    (MvPolynomial.aeval (aux_sym_3628.map j.toRingHom (aux_sym_3790 p _ _)) D).coeff 0 = 0 ∨
      ((∀ w, MvPolynomial.aeval (aux_sym_3628.map j.toRingHom (aux_sym_3790 p _ _)) D * y w =
          MvPolynomial.aeval (aux_sym_3628.map j.toRingHom (aux_sym_3790 p _ _)) (b w)) ∧
        ev _ _ (fun l => aux_sym_3628.map j.toRingHom (aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (.inl l)) Q₀ =
          (aux_sym_3628.map j.toRingHom (aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (.inr i)).coeff 0 ^ p ^ (n - 1) *
            ev _ _ y R) →
    mvpolyPrimeCoeffDef p n D b i Q₀ R

end aux_sym_5167.aux_sym_10678.Loc
