import Proofs.LinearRecurrence.AbelianHeightsNs338SymbolsPolyMatrixCoeff

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
open Polynomial PolynomialRingsNs1930.AbelianHeightsNs338

section Defs
variable {L : Type} [Field L] [CharZero L]

def IsCoeffEqZeroPred10 (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ AbelianHeightsNs338.coeffAbsDef n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffDef_40 s) ≤ 1

def IsCoeffExistsPred6 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ AbelianHeightsNs338.coeffAbsDef n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (coeffDef_40 s - ρ * e) < 1

def IsNatDegNeZeroPred2 (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → IsCoeffEqZeroPred10 w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (coeffDef_40 x) ≤ B

def IsCoeffNatDegExistsPred (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → IsCoeffEqZeroPred10 w n g →
    IsCoeffExistsPred6 w q ρ n g → ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧ w (coeffDef_40 x - ρ * e) < 1

end Defs

def CoeffNatDegSumStruct4 : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
    PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
        (∑ k ∈ Finset.range (g.natDegree + 1), (k : L) * (PowerSeries.coeff 0
            ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) * coeffDef_40 y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * coeffDef_40
            ((hasseDeriv k g).eval a) = 0

def CoreArithmeticNs572 : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
  P.Monic → (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0

def CoreArithmeticNs3858 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k

def DerivCoeffNatDegStruct : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ AbelianHeightsNs338.coeffAbsDef (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (derivDef_54 n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (coeffAbsDef_4 n k g).eval ((hasseDeriv k g).eval a) = 0)

def CoreArithmeticNs2168 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
  (m d : ℕ), m ≤ d → max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹

def PrimeSumStruct10 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
  (e : ℕ → ℚ) (y : L), q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 →
      ∑ k ∈ Finset.range (N + 1), c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))

def PrimeSumStruct2 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z matrixDetDef_42 : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (matrixDetDef_42 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * matrixDetDef_42 i = 0 →
  w (j - ρ * (f : L)) < 1

def CoreArithmeticStruct408 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → IsNatDegNeZeroPred2 w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    IsNatDegNeZeroPred2 w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))

def CoreArithmeticStruct390 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → IsNatDegNeZeroPred2 w n 1 →
      IsNatDegNeZeroPred2 w (n + 1) 1

def PrimeStruct124 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (q n : ℕ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    IsCoeffNatDegExistsPred w q ρ n → IsCoeffNatDegExistsPred w q ρ (n + 1)

def LinearRecurrenceNs60 : Prop := CoeffNatDegProdStruct → ProdStruct6 → CoreArithmeticNs572 → DerivCoeffNatDegStruct
def CombinatoricsGraphNs632 : Prop := CombinatoricsGraphNs658 → CoreArithmeticNs572 → CoeffNatDegSumStruct4 → CoreArithmeticNs3858 → DerivCoeffNatDegStruct →
    CoreArithmeticNs2168 → CoreArithmeticStruct408
def LinearRecurrenceRingNs : Prop := CombinatoricsGraphNs658 → CoreArithmeticNs572 → CoeffNatDegSumStruct4 → CoreArithmeticNs3858 → DerivCoeffNatDegStruct →
    CoreArithmeticStruct390
def LinearRecurrenceValuesNs : Prop :=
  CombinatoricsGraphNs658 → CoreArithmeticNs572 → CoeffNatDegSumStruct4 → CoreArithmeticNs3858 → DerivCoeffNatDegStruct → PrimeSumStruct10 → PrimeSumStruct2 →
      PrimeStruct124

section ArtinGaloisNs760
variable {L : Type} [Field L] [CharZero L]

private theorem poly_nat_deg_eq_lem_12 (w : AbsoluteValue L ℝ) (B : ℝ) : IsNatDegNeZeroPred2 w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

private theorem poly_nat_deg_eq_lem_8 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    IsCoeffNatDegExistsPred w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

end ArtinGaloisNs760

theorem core_arithmetic_prop_lem_2966 (h₁ : CoeffNatDegSumStruct4) (h₂ : CoreArithmeticNs572) (h₃ : CoreArithmeticNs3858)
    (h₄ : LinearRecurrenceNs60)
    (h₅ : CoreArithmeticNs2168) (h₆ : PrimeSumStruct10) (h₇ : PrimeSumStruct2) (h₈ : CombinatoricsGraphNs632) (h₉ : LinearRecurrenceRingNs)
    (h₁₀ : LinearRecurrenceValuesNs) :
    IsLinearRecurrenceEqPred182 := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have core_arithmetic_eq_lem_17954 := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg IsPolyCoeffNatDegLePred6 hx hx0 hsym
    have bound : ∀ m ≤ d, IsNatDegNeZeroPred2 w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact poly_nat_deg_eq_lem_12 w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have polynomial_rings_prop_of_mvpoly_poly_lem_702 : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 → ∀ m ≤ d, IsCoeffNatDegExistsPred w q ρ m := by
      intro q ρ hq h_diff_hyp_96 hna hwq hρ m
      induction m with
      | zero => intro _; exact poly_nat_deg_eq_lem_8 w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg IsPolyCoeffNatDegLePred6 hsym x hx hx0, ?_⟩
    intro q ρ hq h_diff_hyp_96 hna hwq hρ hcong
    exact polynomial_rings_prop_of_mvpoly_poly_lem_702 q ρ hq h_diff_hyp_96 hna hwq hρ n hn g hg IsPolyCoeffNatDegLePred6 hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg IsPolyCoeffNatDegLePred6 hx hna hd hsym
    have core_arithmetic_prop_of_prime_lem_8 : ∀ m ≤ d, IsNatDegNeZeroPred2 w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact poly_nat_deg_eq_lem_12 w _
      | succ m ih => intro hm; exact core_arithmetic_eq_lem_17954 L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [coeffDef_40]
    · exact core_arithmetic_prop_of_prime_lem_8 n hn g hg IsPolyCoeffNatDegLePred6 hsym x hx hx0

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
