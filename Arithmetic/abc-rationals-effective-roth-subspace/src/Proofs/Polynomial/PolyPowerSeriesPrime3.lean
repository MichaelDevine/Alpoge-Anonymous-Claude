import Proofs.MvPolynomial.MvpolyPolyPowerSeries16

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs276
open Polynomial aux_sym_9190.AuxNs4048

section Defs
variable {L : Type} [Field L] [CharZero L]

def powerSeriesCoeffDef_9 (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ AuxNs4048.aux_decl_197 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffDef_21 s) ≤ 1

def powerSeriesCoeffDef_3 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ AuxNs4048.aux_decl_197 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (coeffDef_21 s - ρ * e) < 1

def polyPowerSeriesEvalDef_2 (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → powerSeriesCoeffDef_9 w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (coeffDef_21 x) ≤ B

def polyPowerSeriesCoeffDef_3 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → powerSeriesCoeffDef_9 w n g →
    powerSeriesCoeffDef_3 w q ρ n g → ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧ w (coeffDef_21 x - ρ * e) < 1

end Defs

def polyPowerSeriesFinsetDef_3 : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
    PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
        (∑ k ∈ Finset.range (g.natDegree + 1), (k : L) * (PowerSeries.coeff 0
            ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) * coeffDef_21 y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * coeffDef_21
            ((hasseDeriv k g).eval a) = 0

def AuxNs1092 : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
  P.Monic → (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0

def AuxNs6629 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k

def polyPowerSeriesCoeffDef_9 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ AuxNs4048.aux_decl_197 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (polyDef_59 n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (polyAevalDef_10 n k g).eval ((hasseDeriv k g).eval a) = 0)

def AuxNs3707 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
  (m d : ℕ), m ≤ d → max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹

def primeFinsetSumDef_4 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
  (e : ℕ → ℚ) (y : L), q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 →
      ∑ k ∈ Finset.range (N + 1), c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))

def primeFinsetSumDef : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z aux_sym_4731 : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (aux_sym_4731 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * aux_sym_4731 i = 0 →
  w (j - ρ * (f : L)) < 1

def auxDef_10775 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → polyPowerSeriesEvalDef_2 w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    polyPowerSeriesEvalDef_2 w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))

def auxDef_10627 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → polyPowerSeriesEvalDef_2 w n 1 →
      polyPowerSeriesEvalDef_2 w (n + 1) 1

def primeDef_138 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (q n : ℕ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    polyPowerSeriesCoeffDef_3 w q ρ n → polyPowerSeriesCoeffDef_3 w q ρ (n + 1)

def AuxNs2562 : Prop := polyPowerSeriesCoeffDef_10 → polyAevalEvalDef → AuxNs1092 → polyPowerSeriesCoeffDef_9
def AuxNs4014 : Prop := AuxNs4157 → AuxNs1092 → polyPowerSeriesFinsetDef_3 → AuxNs6629 → polyPowerSeriesCoeffDef_9 →
    AuxNs3707 → auxDef_10775
def AuxNs2158 : Prop := AuxNs4157 → AuxNs1092 → polyPowerSeriesFinsetDef_3 → AuxNs6629 → polyPowerSeriesCoeffDef_9 →
    auxDef_10627
def AuxNs1501 : Prop :=
  AuxNs4157 → AuxNs1092 → polyPowerSeriesFinsetDef_3 → AuxNs6629 → polyPowerSeriesCoeffDef_9 → primeFinsetSumDef_4 → primeFinsetSumDef →
      primeDef_138

section AuxNs1830
variable {L : Type} [Field L] [CharZero L]

private theorem aux_sym_3683 (w : AbsoluteValue L ℝ) (B : ℝ) : polyPowerSeriesEvalDef_2 w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

private theorem aux_sym_2274 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    polyPowerSeriesCoeffDef_3 w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

end AuxNs1830

theorem aux_lem_25256 (h₁ : polyPowerSeriesFinsetDef_3) (h₂ : AuxNs1092) (h₃ : AuxNs6629)
    (h₄ : AuxNs2562)
    (h₅ : AuxNs3707) (h₆ : primeFinsetSumDef_4) (h₇ : primeFinsetSumDef) (h₈ : AuxNs4014) (h₉ : AuxNs2158)
    (h₁₀ : AuxNs1501) :
    auxDef_10992 := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have aux_sym_7758 := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg aux_sym_8921 hx hx0 hsym
    have bound : ∀ m ≤ d, polyPowerSeriesEvalDef_2 w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact aux_sym_3683 w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have aux_sym_6874 : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 → ∀ m ≤ d, polyPowerSeriesCoeffDef_3 w q ρ m := by
      intro q ρ hq h_step_49406 hna hwq hρ m
      induction m with
      | zero => intro _; exact aux_sym_2274 w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg aux_sym_8921 hsym x hx hx0, ?_⟩
    intro q ρ hq h_step_49406 hna hwq hρ hcong
    exact aux_sym_6874 q ρ hq h_step_49406 hna hwq hρ n hn g hg aux_sym_8921 hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg aux_sym_8921 hx hna hd hsym
    have aux_sym_939 : ∀ m ≤ d, polyPowerSeriesEvalDef_2 w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact aux_sym_3683 w _
      | succ m ih => intro hm; exact aux_sym_7758 L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [coeffDef_21]
    · exact aux_sym_939 n hn g hg aux_sym_8921 hsym x hx hx0

end aux_sym_4781.aux_sym_9190.AuxNs276
