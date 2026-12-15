module
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.TorusFourierNs14
open UnitAddTorus MeasureTheory

def cubicVinogradovTorusSum (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) : ℂ :=
  ∑ n ∈ I, a n * mFourier ![n, n ^ 3] t

def cardSumDef_4 (I : Finset ℤ) (s c : ℤ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 4 => I).filter fun x => ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c).card

def normSumDef_12 (I : Finset ℤ) (a : ℤ → ℂ) : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2

def IsTorusFourierLePred (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ s c : ℤ,
  (cardSumDef_4 (Finset.Icc (N : ℤ) (2 * N)) s c : ℝ) ≤ C ε * (N : ℝ) ^ ε

def IsNcardAbsLePred6 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ s : ℕ, 1 ≤ s → ∀ m : ℤ,
  ({p : ℤ × ℤ × ℤ | 3 * |p.1| ≤ s ∧ 3 * |p.2.1| ≤ s ∧ 3 * |p.2.2| ≤ s ∧
    s * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) + 2 * p.1 * p.2.1 * p.2.2 = m}.ncard : ℝ) ≤ C ε * (s : ℝ) ^ ε

def IsNormIntegralLePred (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ a : ℤ → ℂ,
  ∫ t, ‖cubicVinogradovTorusSum (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8 ≤
    K ε * (N : ℝ) ^ ε * normSumDef_12 (Finset.Icc (-(N : ℤ)) N) a ^ 4

def TorusFourierNs20 : Prop := ∀ (I : Finset ℤ) (a : ℤ → ℂ) (R : ℝ), (∀ s c, (cardSumDef_4 I s c : ℝ) ≤ R) →
  ∫ t, ‖cubicVinogradovTorusSum I a t‖ ^ 8 ≤ R * normSumDef_12 I a ^ 4

def FinrankCardStruct2 : Prop := ∀ (J : ℕ) (I : Finset ℤ) (P : Fin J → Finset ℤ) (a : ℤ → ℂ),
  (∀ j k, j ≠ k → Disjoint (P j) (P k)) → (∀ j, P j ⊆ I) → (∀ n ∈ I, ∃ j, n ∈ P j) →
    ∫ t, ‖cubicVinogradovTorusSum I a t‖ ^ 8 ≤ (J : ℝ) ^ 7 * ∑ j, ∫ t, ‖cubicVinogradovTorusSum (P j) a t‖ ^ 8

def TorusFourierNs : Prop := ∀ (I : Finset ℤ) (a : ℤ → ℂ),
  ∫ t, ‖cubicVinogradovTorusSum (I.image fun n => -n) a t‖ ^ 8 = ∫ t, ‖cubicVinogradovTorusSum I (fun n => a (-n)) t‖ ^ 8

def IsTorusFourierLePred2 : Prop := ∀ (I I' : Finset ℤ) (s c : ℤ), I ⊆ I' → cardSumDef_4 I s c ≤ cardSumDef_4 I' s c

def CoreArithmeticNs986 : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
  (((2 * Nat.log 2 N + 3 : ℕ) : ℝ)) ^ 7 ≤ (14 / (ε * Real.log 2) + 3) ^ 7 * (N : ℝ) ^ ε

def CombinatoricsGraphNs582 : Prop := ∀ C : ℝ → ℝ, IsTorusFourierLePred C →
  IsNormIntegralLePred fun ε => (28 / (ε * Real.log 2) + 3) ^ 7 * max (C (ε / 2)) 0

def SchemesCurvesNs798 : Prop := ∀ (N : ℕ) (x : Fin 4 → ℤ), (∀ i, x i ∈ Finset.Icc (N : ℤ) (2 * N)) →
  3 * |x 0 + x 1 - x 2 - x 3| ≤ ∑ i, x i ∧ 3 * |x 0 - x 1 + x 2 - x 3| ≤ ∑ i, x i ∧
    3 * |x 0 - x 1 - x 2 + x 3| ≤ ∑ i, x i ∧
    3 * ((∑ i, x i) * ((x 0 + x 1 - x 2 - x 3) ^ 2 + (x 0 - x 1 + x 2 - x 3) ^ 2 + (x 0 - x 1 - x 2 + x 3) ^ 2) +
      2 * (x 0 + x 1 - x 2 - x 3) * (x 0 - x 1 + x 2 - x 3) * (x 0 - x 1 - x 2 + x 3)) =
      16 * ∑ i, x i ^ 3 - (∑ i, x i) ^ 3

def IsTorusFourierEqPred : Prop := ∀ C : ℝ → ℝ, IsNcardAbsLePred6 C →
  IsTorusFourierLePred fun ε => max (C ε) 0 * 8 ^ ε

end Arithmetic2.TorusFourierNs28.TorusFourierNs14
