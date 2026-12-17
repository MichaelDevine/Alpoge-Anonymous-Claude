module
public import Proofs.WittVector.WittMvpolyAlgHomEq2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs60

def mvpolyPolyFinsetDef_9 : Prop :=
  ∀ (σ k : Type) [CommRing k] (w w' : σ → ℕ) (q : σ → Polynomial ℤ) (s : Finset σ),
    (∀ v, w v = 0 → v ∈ s ∧ (q v).Monic ∧ w' v = 0) →
    ∀ (d : ℕ) (G : MvPolynomial σ k), G.IsWeightedHomogeneous w d →
      ∃ G' : MvPolynomial σ k, G'.IsWeightedHomogeneous w d ∧
        G'.totalDegree ≤ d + ∑ v ∈ s, (q v).natDegree ∧
        G'.weightedTotalDegree w' ≤ G.weightedTotalDegree w' ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (z : σ → A),
          (∀ v, w v = 0 → Polynomial.aeval (z v) (q v) = 0) → aeval z G' = aeval z G

def mvpolyPolyAevalDef_12 : Prop :=
  ∀ (𝒞 : Cone) (y : 𝒞.η) (q : Polynomial (MvPolynomial 𝒞.θ ℤ)), 𝒞.wt y = 0 →
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I →
    ∀ (A : Type) [CommRing A] (z : 𝒞.θ ⊕ 𝒞.η → A), (∀ G ∈ 𝒞.I, aeval z G = 0) →
      Polynomial.aeval (z (.inr y)) (q.map constantCoeff) = 0

def aevalDef_5 : Prop :=
  ∀ (𝒞 : Cone) (k : Type) [Field k] (z : 𝒞.θ ⊕ 𝒞.η → k), (∀ G ∈ 𝒞.I, aeval z G = 0) →
    (∀ m, z (.inl m) = 0) → ∀ y, 0 < 𝒞.wt y → z (.inr y) = 0

def mvpolyPrimeDef_12 : Prop :=
  ∀ (𝒞 : Cone) (c : ℕ), 𝒞.mvpolyPolyEvalDef_13 c →
    ∀ (p : ℕ) [Fact p.Prime] (k D : Type) [Field k] (x : D → aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ)
      (P : 𝒞.Φ → AuxStruct4 k 𝒞.depth), (∀ j, 𝒞.aux_decl_954 (x j)) → 𝒞.WittPrimeCoeffStruct x g w P →
      ∃ P' : 𝒞.Φ → AuxStruct4 k 𝒞.depth, 𝒞.WittPrimeCoeffStruct x g w P' ∧ ∀ f, (P' f).totalDegree ≤ w + c

def auxDef_6419 : Prop := mvpolyPolyFinsetDef_9 → mvpolyPolyAevalDef_12 → mvpolyPrimeDef_12

def primeCoeffAevalDef_3 : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (x : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ)
    (P : AuxStruct4 k 𝒞.depth), (∀ G ∈ 𝒞.I, aeval x G = 0) →
    P.IsWeightedHomogeneous (fun v => 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) w →
    weightedTotalDegree (fun v => v.1.2) P ≤ g → ev k _ x P ≠ 0 → ¬ p ∣ w ∨ p * g < w →
      ∃ m, (x (.inl m)).coeff 0 ≠ 0

def auxDef_7460 : Prop := aevalDef_5 → primeCoeffAevalDef_3

def primeCoeffDef_7 : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k D : Type) [Field k] [Infinite k] [Finite D]
    (x : D → aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) k) (g w m : ℕ) (P : 𝒞.Φ → AuxStruct4 k 𝒞.depth),
    (∀ j, ∃ a, (x j (.inl a)).coeff 0 ≠ 0) → 𝒞.WittPrimeCoeffStruct x g w P →
      ∃ P' : 𝒞.Φ → AuxStruct4 k 𝒞.depth, 𝒞.WittPrimeCoeffStruct x g (w + m) P'

def auxDef_8473 : Prop := sumDef_35 → primeCoeffDef_7

def mvpolyPolyPrimeDef_9 : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (g w c : ℕ),
    root.IsWeightedHomogeneous 𝒞.aux_sym_257 0 → q.Monic → Polynomial.aeval root q ∈ 𝒞.I →
    (q.map (Int.castRingHom k)).Separable →
    (∀ ω : k, Polynomial.aeval ω q = 0 → 𝒞.wittMvpolyIdealDef_10 p (𝒞.mvpolyIdealDef_42 root ω) g w c) →
    ∀ (D : Type) [Finite D] (x : D → aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.aux_decl_954 (x j)) →
      ∃ P : 𝒞.Φ → AuxStruct4 k 𝒞.depth, 𝒞.WittPrimeCoeffStruct x g w P

end aux_sym_5167.aux_sym_6953.AuxNs3439
