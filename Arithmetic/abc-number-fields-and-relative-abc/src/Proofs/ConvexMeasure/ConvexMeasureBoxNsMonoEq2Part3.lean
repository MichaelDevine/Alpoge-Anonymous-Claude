import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part5
import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSitesPart3
import Proofs.ConvexMeasure.Chain2IdealNormIdealPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart26
import Proofs.ConvexMeasure.ConvexMeasureNs1908ConvexMeasureLePart4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1988Part2
import Proofs.ConvexMeasure.MatrixLinearNs370Zmod46Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart30

section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.ConvexMeasureBoxNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

section WittSubspaceNs138
variable [K : ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}

theorem mono_eq_lem_2 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in val_eq_lem_8,
    (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [convex_measure_lt_lem_288, convex_measure_le_lem_2518] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem ConvexMeasureNs1472.mono {j a a' c c' : ℕ} (h : ConvexMeasureNs1472 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') :
    ConvexMeasureNs1472 d n C₀ j a' c' := by
  filter_upwards [h, mono_eq_lem_2 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem ConvexMeasureNs136.mono {C₁ : ℝ} {j a c c' : ℕ} (h : ConvexMeasureNs136 d n C₀ C₁ j a c) (hc : c ≤ c') :
    ConvexMeasureNs136 d n C₀ C₁ j a c' := by
  filter_upwards [h, mono_eq_lem_2 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

variable [AbelianHeightsNs314 (n : ℝ)] [AbelianHeightsNs314 (C₀ : ℝ)] [AbelianHeightsNs314 C]

end WittSubspaceNs138

open Classical in
def ArtinGaloisNs1272 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ConvexMeasureNs280 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ConvexMeasureNs280 (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').IsCardZmodLePred ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : towerBound → ℤ), C * t ≤ z → z ≤ C₁ * J → ConvexMeasureNs40 J z L →
        ∃ (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ), A.ConvexMeasureReductionNs2 y ∧ y.integrable_integral_eq_of_tendsto_lem = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * absDef_16 (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (schemes_curves_prop_lem_1272.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ schemes_curves_prop_lem_1272 → ∀ (E : towerBound → ZMod ((p : ℕ) ^ n)) (I : Finset CombinatoricsGraphNs16),
              MatrixLinearNs1134 E →
            ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker E) I → ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker L) I →
            convexMeasureDef_588 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.primeDef_126 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 =
                (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

end Arithmetic2.ConvexMeasureBoxNs
