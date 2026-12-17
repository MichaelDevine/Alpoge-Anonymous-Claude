module
public import Proofs.NumberField.NumberFieldFinrankIdeal6
public import Proofs.NumberField.NumberFieldPolyFinrank3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly116

@[expose] public section

namespace AuxNs3019.AuxNs2755

open aux_sym_4157 Real Filter Topology Polynomial

def polyCoeffDef_28 : Prop :=
  ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * aux_decl_911 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ H ^ A * (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ)

open Classical in
noncomputable def polyFinsetCardDef_16 (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card

def polyDef_145 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    |(polyFinsetCardDef_16 f X : ℝ) - polyIInfDef f 2 * X| ≤ C * (X : ℝ) ^ (1 - η)

def polyPrimeEvalDef_19 (f : ℤ[X]) : Prop :=
  ∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)

def polyPrimeEvalDef_7 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → polyPrimeEvalDef_19 f →
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def auxDef_11653 : Prop := polyCoeffDef_28 → auxDef_917

def auxDef_1344 : Prop := polyCoeffDef_28 → polyDef_145

def auxDef_6372 : Prop := polyCoeffDef_28 → polyPrimeEvalDef_7

def polyEvalDef_16 (f : ℤ[X]) (X : ℝ) (m : ℤ) : Prop :=
  ∃ d : ℕ, Squarefree d ∧ X ^ (1 / 2 : ℝ) < d ∧ (d : ℤ) ^ 2 ∣ f.eval m

def polyDef_24 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ (l : ℕ) (X₀ : ℝ),
    ∀ X : ℝ, X₀ ≤ X → ∀ m₁ m₂ m₃ : ℤ, X ≤ m₁ → m₁ + l < m₂ → m₂ + l < m₃ → (m₃ : ℝ) ≤ 2 * X →
      ((m₃ - m₁ : ℤ) : ℝ) ≤ X ^ η →
        ¬ (polyEvalDef_16 f X m₁ ∧ polyEvalDef_16 f X m₂ ∧ polyEvalDef_16 f X m₃)

def auxDef_12037 : Prop := polyCoeffDef_28 → polyDef_24

open Classical in
noncomputable def polyFinsetCardDef_8 (f : ℤ[X]) (X : ℝ) : ℕ :=
  ((Finset.Icc ⌈X⌉ ⌊2 * X⌋).filter fun m : ℤ => polyEvalDef_16 f X m).card

def polyDef_155 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    (polyFinsetCardDef_8 f X : ℝ) ≤ C * X ^ (1 - η)

def auxDef_9690 : Prop := polyDef_24 → polyDef_155

open Classical in
noncomputable def aux_sym_4560 (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => polyEvalDef_16 f X m).card

def polyDef_182 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    (aux_sym_4560 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

def auxDef_1018 : Prop := polyDef_155 → polyDef_182

def polyDef_180 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ d : ℕ, Squarefree d →
    (polyFinsetCardDef_14 f (d ^ 2) : ℝ) ≤ C * (d : ℝ) ^ ε

open Classical in
def polyFinsetCardDef_12 : Prop :=
  ∀ (f : ℤ[X]) (q X : ℕ), 1 ≤ q →
    |(((Finset.Icc 1 X).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card : ℝ) -
        (polyFinsetCardDef_14 f q : ℝ) * X / q| ≤ polyFinsetCardDef_14 f q

def polyFinsetSumDef_12 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * polyFinsetCardDef_14 f (d ^ 2) / (d : ℝ) ^ 2 -
        polyIInfDef f 2| ≤ C * (Y : ℝ) ^ (-(1 / 2 : ℝ))

def AuxNs6130 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε

def auxDef_5294 : Prop :=
  polyDef_180 → polyFinsetCardDef_12 → polyDef_182 → polyFinsetSumDef_12 → AuxNs6130 →
    polyDef_145

open Classical in
def primeLogFinsetDef_8 : Prop :=
  ∀ l : ℕ, l.Prime → ∀ a : ℤ, IsCoprime a l → ∀ X : ℕ, 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD (l : ℤ) ^ 2]),
        Real.log p ≤ ((X : ℝ) / (l : ℝ) ^ 2 + 1) * (Real.log ((l : ℝ) ^ 2) + 5) + Real.log X

open Classical in
def polyPrimeLogDef : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z X : ℕ, 2 ≤ z → 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter
        (fun p : ℕ => p.Prime ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ l ^ 2 ≤ X ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)),
      Real.log p ≤ C * ((X : ℝ) * Real.log z / z + Real.sqrt X * Real.log X + 1)

def auxDef_10098 : Prop := primeLogFinsetDef_8 → polyPrimeLogDef

open Classical in
noncomputable def primeLogSumDef (S : ℕ → Prop) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ S p then Real.log p / (p : ℝ) ^ s else 0

def polyPrimeLogDef_3 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z : ℕ, 2 ≤ z → ∃ C' : ℝ,
    ∀ s : ℝ, 1 < s → s ≤ 2 →
      primeLogSumDef (fun p => ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)) s ≤
        C * (Real.log z / z) / (s - 1) + C'

def auxDef_11745 : Prop := polyPrimeLogDef → polyDef_182 → polyPrimeLogDef_3

open Classical in
def polyPrimeCoprimeDef : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → polyPrimeEvalDef_19 f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, c₀ * (Nat.totient (primeFinsetProdDef_2 2 z) : ℝ) ≤
      (((Finset.range (primeFinsetProdDef_2 2 z)).filter fun a : ℕ => a.Coprime (primeFinsetProdDef_2 2 z) ∧
        ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (a : ℤ))).card : ℝ)

def polyPrimeEvalDef_17 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → polyPrimeEvalDef_19 f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      c₀ / (s - 1) - C ≤
        primeLogSumDef (fun p => ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (p : ℤ))) s

def auxDef_14149 : Prop := polyPrimeCoprimeDef → polyPrimeEvalDef_17

def auxDef_6480 : Prop :=
  polyPrimeLogDef_3 → polyPrimeEvalDef_17 → polyPrimeEvalDef_7

theorem aux_lem_9836 (hC : auxDef_12037)
    (hD : auxDef_9690) (hL : auxDef_1018) (hR : polyDef_180)
    (hK : polyFinsetCardDef_12) (hP : polyFinsetSumDef_12) (hT : AuxNs6130)
    (hA : auxDef_5294) : auxDef_1344 :=
  fun hM => hA hR hK (hL (hD (hC hM))) hP hT

theorem aux_lem_14761 (hC : auxDef_12037)
    (hD : auxDef_9690) (hL : auxDef_1018) (h_step_24630 : primeLogFinsetDef_8)
    (h_step_8966 : auxDef_10098) (hB : auxDef_11745) (hS : polyPrimeCoprimeDef)
    (aux_sym_1012 : auxDef_14149) (hF : auxDef_6480) :
    auxDef_6372 :=
  fun hM => hF (hB (h_step_8966 h_step_24630) (hL (hD (hC hM)))) (aux_sym_1012 hS)

end AuxNs3019.AuxNs2755
