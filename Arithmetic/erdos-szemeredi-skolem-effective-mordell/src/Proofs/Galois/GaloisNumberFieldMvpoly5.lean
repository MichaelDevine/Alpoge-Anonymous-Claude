module
public import Proofs.General.AuxLemmas67
public import Proofs.WittVector.WittGaloisNumberField

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial NumberField aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.Core

def mvpolyPolyPrimeDef_3 (δ n aux_sym_10311 : ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ) (aux_sym_6518 k M N : ℕ)
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (aux_sym_1256.aux_sym_7932 p) Ω]
    (x : aux_sym_3628 p (σ ⊕ aux_sym_4414 ν ζ φ δ) Ω) (r : aux_sym_3628 p (Fin M) Ω) (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n)
    (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.aux_sym_7331 (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    auxDef_1961 (mvpolyOptionSumDef_2 𝒜 δ f) (aux_sym_10311 * aux_sym_6518) (aux_sym_5555 aux_sym_10311 aux_sym_6518 k) D' N b → 𝒜.AuxNs1608 c →
    R ∈ submoduleDef_45 p _ _ 1 k → R ∈ submoduleDef_45 p _ _ (Sum.elim 0 1) aux_sym_6518 → 𝒜.AuxNs781 c p n (f.getD 𝒜.inf) Q₀ R →
    (aux_sym_3563 c x D').coeff 0 ≠ 0 → (∀ a, aux_sym_3563 c x D' ^ N * r a = aux_sym_3563 c x (b a)) →
    ∃ R' ∈ submoduleDef_45 p (fun _ : Fin M => n) (aux_sym_1256.aux_sym_7932 p) 1 (2 * aux_sym_5555 aux_sym_10311 aux_sym_6518 k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (aux_sym_2944 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'

def galoisNumberFieldPolyDef_8 {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    aux_decl_575 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (aux_decl_542 𝒜 g c t).AuxNs4126 (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : aux_sym_7730 L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((aux_decl_542 𝒜 g c t).D : L)
        aux_sym_388 S.Θ w q (padicValNat q V) ∧ (∀ i, aux_sym_388 (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, aux_sym_10637 w q (-(padicValNat q V : ℤ)) (v (aux_decl_542 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, aux_sym_10637 w q (-(padicValNat q V : ℤ)) (v ((aux_decl_542 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, aux_sym_10637 w q (-(padicValNat q V : ℤ)) (v ((aux_decl_542 𝒜 g c t).aux_sym_5578 i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (aux_decl_542 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((aux_decl_542 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (aux_decl_542 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((aux_decl_542 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((aux_decl_542 𝒜 g c t).aux_sym_5578 i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (aux_decl_542 𝒜 g c t).be (S.Θ a₀)

def galoisNumberFieldMvpolyDef {γ σ ν η ζ φ : Type} (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ) (δ k k₁ : ℕ) {M : ℕ} (N : ℕ) (g : φ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → aux_sym_7730 L),
      aux_decl_575 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.aux_sym_5721 c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.aux_sym_529 c t ϑ g i) ≤ 1) ∧
        (𝒜.aux_sym_6848 g = false → δ < (q : ℕ) ∧ ∀ i, AuxNs4222 (w q) (𝒜.aux_sym_1878 c t ϑ g i))) →
      ∃ Y : aux_sym_3093 ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, aux_sym_7136 (w q) q (𝒜.aux_decl_460 c t ϑ g) - 1 - aux_sym_905 δ (𝒜.aux_sym_6848 g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ aux_sym_4414 ν ζ φ δ → ℚ, t' ∘ aux_sym_6542 = t → (∀ v, t' (aux_sym_2944 (some g) v) = Y v) →
          aux_sym_3563 c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (aux_sym_3563 c t' (b a) / aux_sym_3563 c t' D' ^ N)

def galoisNumberFieldMvpolyDef_2 {γ σ ν η ζ φ : Type} (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) {M : ℕ} (N : ℕ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      aux_decl_575 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.aux_sym_5721 c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.aux_sym_529 c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : aux_sym_3093 ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.aux_decl_460 c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ aux_sym_4414 ν ζ φ δ → ℚ, t' ∘ aux_sym_6542 = t → (∀ v, t' (aux_sym_2944 none v) = Y v) →
          aux_sym_3563 c t' D' ≠ 0 ∧ ∀ a, |((aux_sym_3563 c t' (b a) / aux_sym_3563 c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

def cardDef_114 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ)
    (δ k G : ℕ) (g : φ), AuxNs239.auxDef_5707 G 𝒜 →
    δ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G → galoisNumberFieldPolyDef_8 𝒜 δ k g (e G)

def mvpolyCardDef (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ), AuxNs239.auxDef_5707 G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → auxDef_1961 (mvpolyOptionSumDef_2 𝒜 δ (some g)) k₁ k₂ D' N b → galoisNumberFieldMvpolyDef 𝒜 δ k k₁ N g D' b (e G)

def mvpolyCardDef_19 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ), AuxNs239.auxDef_5707 G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → auxDef_1961 (mvpolyOptionSumDef_2 𝒜 δ none) k₁ k₂ D' N b → galoisNumberFieldMvpolyDef_2 𝒜 δ k N D' b (e G)

def AuxNs2220.aux_sym_388 {ι η ζ : Type} (𝒞 : AuxNs2220 (MvPolynomial ι ℤ) η ζ) (G : ℕ) : Prop :=
  (AuxNs239.aux_sym_388 G 𝒞.D ∧ AuxNs239.aux_sym_388 G 𝒞.vp ∧ AuxNs239.aux_sym_388 G 𝒞.β) ∧
    (AuxNs239.AuxNs4315 G 𝒞.W ∧ AuxNs239.AuxNs4315 G 𝒞.be ∧ AuxNs239.AuxNs4315 G 𝒞.e) ∧ (∀ j, AuxNs239.AuxNs4315 G (𝒞.y j)) ∧
    ∀ i, AuxNs239.AuxNs4315 G (𝒞.aux_sym_5344 i) ∧ AuxNs239.AuxNs4315 G (𝒞.aux_sym_7331 i) ∧ AuxNs239.AuxNs4315 G (𝒞.aux_sym_5578 i) ∧
      AuxNs239.AuxNs4315 G (𝒞.θ i) ∧ AuxNs239.AuxNs4315 G (𝒞.e' i)

def auxDef_8966 (ce : ℕ → ℕ) : Prop :=
  ∀ (ι η ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : AuxNs2220 (MvPolynomial ι ℤ) η ζ) (k₁ k₂ G : ℕ), 𝒞.W.Monic →
    (∀ i, (𝒞.aux_sym_7331 i).Monic) → k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G → 𝒞.aux_sym_388 G →
    ∃ (D' : MvPolynomial ι ℤ) (M N : ℕ) (b : Fin M → MvPolynomial ι ℤ), auxDef_1961 𝒞 k₁ k₂ D' N b ∧ M ≤ ce G ∧ N ≤ ce G ∧
      AuxNs239.aux_sym_388 (ce G) D' ∧ ∀ a, AuxNs239.aux_sym_388 (ce G) (b a)

end aux_sym_5167.aux_sym_10678.Loc
