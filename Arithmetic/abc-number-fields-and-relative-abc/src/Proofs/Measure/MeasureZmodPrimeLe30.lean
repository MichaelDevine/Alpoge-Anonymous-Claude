import Proofs.Topology.ZmodPrimeFilter
import Proofs.Measure.MeasureZmodEventually
import Proofs.Measure.MeasureZmodEventually8
import Proofs.Measure.MeasurePrimeEventuallyDefs4
import Proofs.Measure.MeasureZmodPrimeEq22
import Proofs.Measure.MeasureEventuallyFilterLe43
import Proofs.Measure.MeasureEventuallyFilterLe40
import Proofs.Measure.MeasureZmodEventually7
import Proofs.Measure.MeasureZmodEventuallyLe18
import Proofs.Measure.MeasureFilterEnnreal5

section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_2357
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

section AuxNs896
variable [K : AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}

theorem aux_lem_201 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in aux_decl_282,
    (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_lt_lem_7, eventually_lem_13] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem AuxNs4656.mono {j a a' c c' : ℕ} (h : AuxNs4656 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') :
    AuxNs4656 d n C₀ j a' c' := by
  filter_upwards [h, aux_lem_201 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem AuxNs606.mono {C₁ : ℝ} {j a c c' : ℕ} (h : AuxNs606 d n C₀ C₁ j a c) (hc : c ≤ c') :
    AuxNs606 d n C₀ C₁ j a c' := by
  filter_upwards [h, aux_lem_201 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

variable [aux_sym_5701 (n : ℝ)] [aux_sym_5701 (C₀ : ℝ)] [aux_sym_5701 C]

end AuxNs896

open Classical in
def AuxNs2910 {A : aux_sym_279} (d : AuxNs273 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), AuxNs1114 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        AuxNs1114 (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').zmodDistNnrealDef_4 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : aux_sym_1797 → ℤ), C * t ≤ z → z ≤ C₁ * J → AuxNs131 J z L →
        ∃ (y : A.M.F) (aux_sym_8494 : Finset ℕ), A.AuxNs1526 y ∧ y.aux_sym_181 = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * aux_sym_197 (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (aux_sym_8494.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ aux_sym_8494 → ∀ (E : aux_sym_1797 → ZMod ((p : ℕ) ^ n)) (I : Finset aux_sym_247),
              AuxNs2909 E →
            aux_sym_384.aux_sym_7508 (Setoid.ker E) I → aux_sym_384.aux_sym_7508 (Setoid.ker L) I →
            finsetDef_295 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.auxDef_6224 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 =
                (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

end aux_sym_5167.aux_sym_2357
