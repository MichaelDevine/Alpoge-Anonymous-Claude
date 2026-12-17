import Proofs.NumberField.NumberFieldPolyPowerSeries3

section

noncomputable section
namespace aux_sym_5167.AuxNs108
open Polynomial aux_sym_5167.One aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

section Defs
variable {L : Type} [Field L] [CharZero L]

def powerSeriesCoeffDef_2 (w : AbsoluteValue L ℝ) (N : ℝ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ aux_decl_197 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (coeffDef_21 s - ρ * e) < 1

def polyPowerSeriesCoeffDef_6 (w : AbsoluteValue L ℝ) (q : ℕ) (N : ℝ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → powerSeriesCoeffDef_9 w n g →
      powerSeriesCoeffDef_2 w N ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧
      w (coeffDef_21 x - ρ * e) < 1
end Defs

def primeDef_59 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ), q.Prime →
    IsNonarchimedean w →
  w (q : L) < 1 → ¬ q ∣ m → w (m : L) = 1

def primeFinsetSumDef_5 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ) (N : ℝ)
    (c : ℕ → L) (e : ℕ → ℚ)
  (y : L), q.Prime → m < q → IsNonarchimedean w → 1 < N → y ≠ 0 → c m ≠ 0 →
  ∑ k ∈ Finset.range (m + 1), c k * y ^ k = 0 →
  (∀ k ≤ m, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = N ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = N ^ (-(f : ℝ))

def primeFinsetSumDef_3 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q m : ℕ)
    (N : ℝ) (ρ j : L)
  (z aux_sym_4731 : ℕ → L) (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) < 1 → 1 < N →
      w ρ ≤ 1 →
  ¬ q ∣ f.den → ∑ i ∈ Finset.range (m + 1), z i = 0 → ∑ i ∈ Finset.range (m + 1),
      (i : L) * z i ≠ 0 →
  (∀ k ≤ m, w (z k) ≤ w (∑ i ∈ Finset.range (m + 1), (i : L) * z i)) →
  (∀ k ≤ m, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = N ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (aux_sym_4731 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (m + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (m + 1), z i * aux_sym_4731 i = 0 →
  w (j - ρ * (f : L)) < 1

def primeDef_12 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (q n : ℕ)
  (N : ℝ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) < 1 → 1 < N → w ρ ≤ 1 →
    polyPowerSeriesCoeffDef_6 w q N ρ n → polyPowerSeriesCoeffDef_6 w q N ρ (n + 1)

def AuxNs6827 : Prop := primeDef_59 → AuxNs4157 → AuxNs1092 → polyPowerSeriesFinsetDef_3 → AuxNs6629 →
    polyPowerSeriesCoeffDef_9 →
  primeFinsetSumDef_5 → primeFinsetSumDef_3 → primeDef_12

end aux_sym_5167.AuxNs108
