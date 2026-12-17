module
public import Proofs.WittVector.WittMvpolyPolyDefs2
public import Proofs.WittVector.WittMvpolyPoly38

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs60

namespace Cone

variable (𝒞 : Cone)

def mvpolyPolyEvalDef_13 (c : ℕ) : Prop :=
  ∃ q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ),
    (∀ y, 𝒞.wt y = 0 →
      (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) ∧
    ∑ y with 𝒞.wt y = 0, (q y).natDegree ≤ c

def mvpolyPolyPrimeDef_7 (g e b p₁ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ),
    root.IsWeightedHomogeneous 𝒞.aux_sym_257 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₁ < p → (q.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p))).Separable ∧
      ∀ ω : aux_sym_1256.aux_sym_7932 p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : AuxNs1802 (aux_sym_1256.aux_sym_7932 p)) (𝒜 : AuxStruct20 𝒮),
          Nonempty (𝒞.MvpolyIdealRingHomStruct (𝒞.mvpolyIdealDef_42 root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.aux_sym_257 p = (p * e + b : ℕ)

structure WittPrimeCoeffStruct {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ) (P : 𝒞.Φ → AuxStruct4 k 𝒞.depth) : Prop where
  homogeneous : ∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) w
  aux_sym_10940 : ∀ f, weightedTotalDegree (fun v => v.1.2) (P f) ≤ g
  exists_ne_zero : ∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0
  cross : ∀ (S : Type) [CommRing S] [Algebra k S] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.aux_decl_954 y →
    ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')
  scale : ∀ (S : Type) [CommRing S] [Algebra k S] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.aux_decl_954 y →
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev k _ (fun l => t ^ 𝒞.aux_sym_257 l * y l) (P f) = ev k _ y (P f)

end Cone

namespace AuxNs3439

def auxDef_7125 (p₁ b c : ℕ) : ℕ := max p₁ (b + c)

def auxDef_13160 (p₁ b s : ℕ) : ℕ := auxDef_7125 p₁ b (s * s)

def auxDef_6855 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ c : ℕ), 0 < g → 𝒞.mvpolyPolyPrimeDef_7 g e b p₁ →
    𝒞.mvpolyPolyEvalDef_13 c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.wittMvpolyPrimeDef_17 g e b' fun _ => p₀ p₁ b' c

def auxDef_1227 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ s : ℕ), 0 < g → 𝒞.mvpolyPolyPrimeDef_7 g e b p₁ →
    𝒞.AuxNs597 s → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.wittMvpolyPrimeDef_17 g e b' fun _ => p₀ p₁ b' s

def auxDef_13266 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' c : ℕ) (p₁ : ℕ → ℕ), 𝒞.wittMvpolyPrimeDef_17 g e b p₁ →
    𝒞.mvpolyPolyEvalDef_13 c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.wittMvpolyPrimeDef_17 g e b' fun d => p₀ (p₁ d) b' c

end AuxNs3439

end aux_sym_5167.aux_sym_6953
