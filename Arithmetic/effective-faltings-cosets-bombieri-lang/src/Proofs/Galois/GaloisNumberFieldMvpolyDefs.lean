module
public import Proofs.Galois.GaloisNumberFieldPolyDefs
public import Proofs.WittVector.WittMvpolyPoly20

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial NumberField aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.Core

structure AuxNs2220 (B : Type) [CommRing B] (η ζ : Type) where
  D : B
  vp : B
  β : B
  W : B[X]
  be : B[X]
  e : B[X]
  y : η → B[X]
  aux_sym_5344 : ζ → B[X]
  aux_sym_7331 : ζ → B[X]
  aux_sym_5578 : ζ → B[X]
  θ : ζ → B[X]
  e' : ζ → B[X]

structure AuxNs2220.AuxNs4126 {B η ζ : Type} [CommRing B] (𝒞 : AuxNs2220 B η ζ) {R : Type} [CommRing R] (χ : B →+* R) (A : Type)
    (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] where
  Θ : A → R
  ρ : ∀ i, E i → R
  s : ∀ i, A → E i
  inj : Function.Injective Θ ∧ ∀ i, Function.Injective (ρ i)
  aux_sym_9828 : 𝒞.W.map χ = ∏ a, (X - C (Θ a)) ∧ ∀ i, (𝒞.aux_sym_7331 i).map χ = ∏ σ, (X - C (ρ i σ))
  aux_sym_5344 : ∀ i a, (𝒞.aux_sym_5344 i).eval₂ χ (Θ a) = ρ i (s i a)

section
variable {B η ζ R A : Type} {E : ζ → Type} [CommRing B] [CommRing R] [Fintype A] [∀ i, Fintype (E i)]
  {𝒞 : AuxNs2220 B η ζ} {χ : B →+* R} (S : 𝒞.AuxNs4126 χ A E)

def AuxNs2220.AuxNs4126.AuxNs1035 (T : aux_sym_2427 R η ζ A E) : Prop :=
  T.s = S.s ∧ T.vp = χ 𝒞.vp ∧ T.β = χ 𝒞.β ∧
    (∀ i σ, T.aux_sym_5344 i σ = (𝒞.θ i).eval₂ χ (S.ρ i σ) ∧ T.ep' i σ = (𝒞.e' i).eval₂ χ (S.ρ i σ) ∧
      χ 𝒞.D * T.z i σ = (𝒞.aux_sym_5578 i).eval₂ χ (S.ρ i σ)) ∧
    ∀ a, T.aux_sym_2 a = 𝒞.e.eval₂ χ (S.Θ a) ∧ χ 𝒞.D * T.be a = 𝒞.be.eval₂ χ (S.Θ a) ∧
      ∀ j, χ 𝒞.D * T.y j a = (𝒞.y j).eval₂ χ (S.Θ a)

def AuxNs2220.AuxNs4126.AuxStruct27 (k₂ : ℕ) : Prop :=
  χ 𝒞.D ≠ 0 ∧ χ 𝒞.vp ≠ 0 ∧ χ 𝒞.β ≠ 0 ∧ (∀ i, Function.Injective fun σ => (𝒞.θ i).eval₂ χ (S.ρ i σ)) ∧
    (∀ i σ, (𝒞.e' i).eval₂ χ (S.ρ i σ) ≠ 0) ∧ ∑ a, 𝒞.e.eval₂ χ (S.Θ a) ^ k₂ ≠ 0
end

def auxDef_1961 {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : AuxNs2220 B η ζ) (k₁ k₂ : ℕ) {M : ℕ} (D' : B) (N : ℕ)
    (b : Fin M → B) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R),
    (IsUnit (χ D') → IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.aux_sym_7331 i).map χ).Separable) ∧
    ∀ (A : Type) (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.AuxNs4126 χ A E),
      (S.AuxStruct27 k₂ → χ D' ≠ 0) ∧
      (IsUnit (χ D') → ∃ (T : aux_sym_2427 R η ζ A E) (r : Fin M → R), S.AuxNs1035 T ∧ T.AuxNs149 k₁ k₂ ∧
        (∀ a, χ D' ^ N * r a = χ (b a)) ∧ Set.range r = T.aux_sym_4531)

def AuxNs306 : Prop :=
  ∀ (B η ζ : Type) [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : AuxNs2220 B η ζ) (k₁ k₂ : ℕ), 𝒞.W.Monic → (∀ i, (𝒞.aux_sym_7331 i).Monic) →
    ∃ (D' : B) (M N : ℕ) (b : Fin M → B), auxDef_1961 𝒞 k₁ k₂ D' N b

def AuxNs2220.aux_sym_84 {B η ζ : Type} [CommRing B] (𝒞 : AuxNs2220 B η ζ) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) : AuxNs2220 B η ζ :=
  { 𝒞 with θ := θ, e' := e', e := e, vp := vp, β := β }

def AuxNs2220.AuxNs4126.aux_sym_84 {B η ζ : Type} [CommRing B] {𝒞 : AuxNs2220 B η ζ} {R : Type} [CommRing R] {χ : B →+* R} {A : Type}
    {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.AuxNs4126 χ A E) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) :
    (𝒞.aux_sym_84 θ e' e vp β).AuxNs4126 χ A E :=
  { Θ := S.Θ, ρ := S.ρ, s := S.s, inj := S.inj, aux_sym_9828 := S.aux_sym_9828, aux_sym_5344 := S.aux_sym_5344 }

def aux_sym_270 {ζ : Type} (δ : ℕ) (h : ℝ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : Prop :=
  (∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ ∧ ∀ k, Height.logHeight₁ (a.coeff k) ≤ h) ∧
    Height.logHeight₁ vp ≤ h ∧ Height.logHeight₁ β ≤ h

def aux_sym_905 (δ : ℕ) (aux_sym_6848 : Bool) : ℕ := if aux_sym_6848 then δ * (δ + 1) ^ 4 else 0

def galoisNumberFieldPolyDef_7 : Prop :=
  ∀ δ k₁ k₂ : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : AuxNs2220 ℚ η ζ)
    (S : 𝒞.AuxNs4126 (algebraMap ℚ L) A E) (a₀ : A) (aux_sym_6848 : Bool) (Ps : Finset ℕ) (w : ℕ → aux_sym_7730 L) (aux_sym_4879 : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ aux_sym_388 S.Θ (w q) q (aux_sym_4879 q) ∧ (∀ i, aux_sym_388 (S.ρ i) (w q) q (aux_sym_4879 q)) ∧
      (∀ a, aux_sym_10637 (w q) q (-aux_sym_4879 q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, aux_sym_10637 (w q) q (-aux_sym_4879 q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, aux_sym_10637 (w q) q (-aux_sym_4879 q) (v (𝒞.aux_sym_5578 i) (S.ρ i σ))) ∧
      (∀ j, aux_sym_10637 (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, aux_sym_10637 (w q) q 0 (v (𝒞.aux_sym_5578 i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ aux_sym_4879 q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (aux_sym_6848 = false → δ < q ∧ ∀ i, AuxNs4222 (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, aux_sym_270 δ (cN * (1 + ∑ q ∈ Ps, (aux_sym_4879 q + 1) * Real.log q)) θ e' e vp β ∧
      (S.aux_sym_84 θ e' e vp β).AuxStruct27 k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.aux_sym_84 θ e' e vp β).AuxNs1035 T → T.AuxNs149 k₁ k₂ → ∀ t ∈ T.aux_sym_4531, aux_sym_10637 (w q) q 0 t) ∧
        aux_sym_7136 (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - aux_sym_905 δ aux_sym_6848 * (k₁ + 1) ≤ padicValRat q β

def galoisNumberFieldPolyDef_4 : Prop :=
  ∀ δ k₁ k₂ c : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : AuxNs2220 ℚ η ζ)
    (S : 𝒞.AuxNs4126 (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.aux_sym_5578 i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.aux_sym_5578 i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, aux_sym_270 δ (cN * (B + 1)) θ e' e vp β ∧ (S.aux_sym_84 θ e' e vp β).AuxStruct27 k₂ ∧
      (∀ T, (S.aux_sym_84 θ e' e vp β).AuxNs1035 T → T.AuxNs149 k₁ k₂ → ∀ t ∈ T.aux_sym_4531, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

def numberFieldMvpolyPolyDef_11 : Prop :=
  ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k : ℕ), m.Monic → ∃ e : ℕ,
    ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, aux_sym_17 (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      aux_sym_7206 c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * aux_sym_7206 c (fun l => (t l : L)) x a) ∧
        house (V * aux_sym_7206 c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def numberFieldFinrankRingHomDef_9 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (δ : ℕ) (x : L) (H : ℝ), Module.finrank ℚ L ≤ δ → IsIntegral ℤ x → x ≠ 0 →
    0 ≤ H → house x ≤ Real.exp H →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ IsIntegral ℤ (N / x) ∧ ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ x‖

def numberFieldDef_212 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : aux_sym_7730 L) (q V : ℕ) (x : L), Over w q → 0 < V →
    IsIntegral ℤ ((V : L) * x) → aux_sym_10637 w q (-(padicValNat q V : ℤ)) x

def aux_sym_2669 : Prop :=
  ∀ (V : ℕ) (Ps : Finset ℕ), 0 < V → (∀ q ∈ Ps, q.Prime) → ∑ q ∈ Ps, (padicValNat q V : ℝ) * Real.log q ≤ Real.log V

def mvpolyDef_228 : Prop :=
  ∀ (γ ι : Type) [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ), ∃ k, ∀ Q, ∃ J₀ Q' : ℕ, ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J →
    (∀ g, Q' * aux_sym_17 (c g) ≤ J) → AuxNs296 k Q J (aux_sym_3563 c MvPolynomial.X F)

end aux_sym_5167.aux_sym_10678.Loc
