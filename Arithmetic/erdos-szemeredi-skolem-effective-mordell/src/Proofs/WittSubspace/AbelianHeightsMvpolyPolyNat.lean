module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyStruct84
public import Proofs.WittSubspace.AbelianHeightsAbelianHeightsNs38

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial MatrixLinearNs24

namespace Cone

variable (𝒞 : Cone)

def IsMvpolyPolyNatDegExistsPred12 (c : ℕ) : Prop :=
  ∃ q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ),
    (∀ y, 𝒞.wt y = 0 →
      (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) ∧
    ∑ y with 𝒞.wt y = 0, (q y).natDegree ≤ c

def IsMvpolyPolyWeightedHomogExistsPred44 (g e b p₁ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ),
    root.IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₁ < p → (q.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p))).Separable ∧
      ∀ ω : MatrixLinearNs370.AlgClosureLoc6 p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : MatrixLinearNs708 (MatrixLinearNs370.AlgClosureLoc6 p)) (𝒜 : MatrixLinearNs52 𝒮),
          Nonempty (𝒞.MvpolyPolyStruct84 (𝒞.mvpolyPolyIdealDef_192 root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.mvpolyPolyIdealDef p = (p * e + b : ℕ)

structure PrimeStruct148 {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ) (P : 𝒞.Φ → CoreArithmeticNs16 k 𝒞.depth) : Prop where
  homogeneous : ∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2) w
  discr_log_abs_le_lem_54 : ∀ f, weightedTotalDegree (fun v => v.1.2) (P f) ≤ g
  exists_ne_zero : ∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0
  cross : ∀ (S : Type) [CommRing S] [Algebra k S] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsWittSubspacePropPred52 y →
    ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')
  scale : ∀ (S : Type) [CommRing S] [Algebra k S] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsWittSubspacePropPred52 y →
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev k _ (fun l => t ^ 𝒞.mvpolyPolyIdealDef l * y l) (P f) = ev k _ y (P f)

end Cone

namespace ExplicitInequalities

def wittSubspaceDef_546 (p₁ b c : ℕ) : ℕ := max p₁ (b + c)

def wittSubspaceDef_972 (p₁ b s : ℕ) : ℕ := wittSubspaceDef_546 p₁ b (s * s)

def IsWittSubspaceLePred108 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ c : ℕ), 0 < g → 𝒞.IsMvpolyPolyWeightedHomogExistsPred44 g e b p₁ →
    𝒞.IsMvpolyPolyNatDegExistsPred12 c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b' fun _ => p₀ p₁ b' c

def IsWittSubspaceLePred22 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ s : ℕ), 0 < g → 𝒞.IsMvpolyPolyWeightedHomogExistsPred44 g e b p₁ →
    𝒞.AbelianHeightsNs38 s → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b' fun _ => p₀ p₁ b' s

def IsWittSubspaceLePred196 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' c : ℕ) (p₁ : ℕ → ℕ), 𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b p₁ →
    𝒞.IsMvpolyPolyNatDegExistsPred12 c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b' fun d => p₀ (p₁ d) b' c

end ExplicitInequalities

end Arithmetic2.AbelianHeights
