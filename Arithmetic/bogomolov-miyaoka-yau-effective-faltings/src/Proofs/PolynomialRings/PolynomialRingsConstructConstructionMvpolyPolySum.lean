import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsConstructionNs
open HahnSeries (single)

variable {R : Type} [CommRing R]

def mvpolyPolySumDef_94 (b M : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  ∑ w ∈ Finset.range (M + 1), single ((w : ℤ) - b) (if w = 0 then 1 else c w)

open Classical in
def IsMvpolyPolyCoprimeLtPred (hF : WittMvpolyPolyStruct18) (a b : ℕ) (y u : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  if h : 0 < a ∧ 0 < b ∧ a.Coprime b ∧ CoreArithmeticEchelonNs2 a y ∧ CoreArithmeticEchelonNs2 b u then
    (hF R a b y u h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

open Classical in
def IsPolynomialRingsLtPred130 (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) (a b : ℕ) (ta : R) (y u : R⸨X⸩) : R⸨X⸩ :=
  if h : 0 < a ∧ 0 < b ∧ (a : R) * ta = 1 ∧ CoreArithmeticEchelonNs2 a y ∧ IsMvpolyPolySuppLtPred4 a b (IsMvpolyPolyCoprimeLtPred hF a b y u) then
    (hP R a b ta y (IsMvpolyPolyCoprimeLtPred hF a b y u) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

def absDef_396 (g : ℕ) (t : R) (a : ℕ) : R := ((small g / a : ℕ) : R) * t

section Construction
variable (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R)

def log_card_sum_le_lem : ℕ → R⸨X⸩
  | 0 => single (-(2 * g : ℕ) : ℤ) 1
  | k + 1 => IsPolynomialRingsLtPred130 hF hP (2 * g + k) (2 * g + k + 1) (absDef_396 g t (2 * g + k)) (log_card_sum_le_lem k)
      (mvpolyPolySumDef_94 (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))

def polynomialRingsDef_292 (h : ℕ) : R⸨X⸩ :=
  IsPolynomialRingsLtPred130 hF hP (2 * g) (2 * g + 1) (absDef_396 g t (2 * g)) (log_card_sum_le_lem hF hP g t x 0)
    (mvpolyPolySumDef_94 (2 * g + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1)))

def ArtinGaloisStruct12 (j : ℕ) : R⸨X⸩ :=
  if j = 0 then 1 else if j ∈ S then 0 else if j < 2 * g then polynomialRingsDef_292 hF hP g t x j - log_card_sum_le_lem hF hP g t x 1
    else log_card_sum_le_lem hF hP g t x (j - 2 * g)

end Construction

def IsCoeffSumEqZeroPred2 (g : ℕ) (b : ℕ → R⸨X⸩) (j : ℕ) : R⸨X⸩ :=
  if g = 0 ∨ j ≤ 4 * g + 1 then b j else
    b (2 * g) * IsCoeffSumEqZeroPred2 g b (j - 2 * g) -
      ∑ l : Fin j, (b (2 * g) * IsCoeffSumEqZeroPred2 g b (j - 2 * g)).coeff (-(l : ℤ)) • IsCoeffSumEqZeroPred2 g b l
termination_by j
decreasing_by all_goals omega

section Basic

theorem coeff_sum_eq_zero_lem_24 (b M : ℕ) (c : ℕ → R) : CoreArithmeticEchelonNs2 b (mvpolyPolySumDef_94 b M c) := by
  have key : ∀ n : ℤ, (mvpolyPolySumDef_94 b M c).coeff n = ∑ w ∈ Finset.range (M + 1),
      if n = (w : ℤ) - b then (if w = 0 then 1 else c w) else 0 := fun n => by
    unfold mvpolyPolySumDef_94
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : n = (w : ℤ) - b
    · subst h
      simp
    · simp only [h, ↓reduceIte]
      exact HahnSeries.coeff_single_of_ne h
  refine ⟨?_, fun n hn => ?_⟩
  · rw [key, Finset.sum_eq_single 0]
    · simp
    · intro w _ hw
      simp only [show ¬(-(b : ℤ) = (w : ℤ) - b) by omega, ↓reduceIte]
    · simp
  · rw [key]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [show ¬(n = (w : ℤ) - b) by omega, ↓reduceIte]

theorem coeff_eq_lem_210 (b M : ℕ) (c : ℕ → R) {w : ℕ} (hw : 1 ≤ w) (h_mem_hyp_3364 : w ≤ M) :
    (mvpolyPolySumDef_94 b M c).coeff ((w : ℤ) - b) = c w := by
  unfold mvpolyPolySumDef_94
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single w]
  · rw [HahnSeries.coeff_single_same]
    simp only [show w ≠ 0 by omega, ↓reduceIte]
  · intro w' _ hw'
    exact HahnSeries.coeff_single_of_ne (by omega)
  · intro hw'
    exact absurd (Finset.mem_range.2 (by omega)) hw'

theorem polynomial_rings_prop_of_coprime_lem_6 (hF : WittMvpolyPolyStruct18) {a b : ℕ} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hy : CoreArithmeticEchelonNs2 a y) (hu : CoreArithmeticEchelonNs2 b u) : IsCoeffMvpolyPolyEqZeroPred a b y u (IsMvpolyPolyCoprimeLtPred hF a b y u) := by
  unfold IsMvpolyPolyCoprimeLtPred
  split
  · exact (hF R a b y u ha hb hab hy hu).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, hab, hy, hu⟩ hn

theorem polynomial_rings_prop_of_coprime_lem (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : CoreArithmeticEchelonNs2 a y) (hu : CoreArithmeticEchelonNs2 b u) :
    CoreArithmeticEchelonNs2 b (IsPolynomialRingsLtPred130 hF hP a b ta y u) ∧ IsMvpolyPolySuppEqZeroPred a b y (IsPolynomialRingsLtPred130 hF hP a b ta y u) (IsMvpolyPolyCoprimeLtPred hF a b y u) := by
  have hs := (polynomial_rings_prop_of_coprime_lem_6 hF ha hb hab hy hu).1
  unfold IsPolynomialRingsLtPred130
  split
  · exact (hP R a b ta y (IsMvpolyPolyCoprimeLtPred hF a b y u) ha hb ht hy hs).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, ht, hy, hs⟩ hn

theorem polynomial_rings_eq_lem_4670 {g a : ℕ} {t : R} (ht : small g * t = 1) (ha : 0 < a) (ha' : a ≤ 4 * g + 2) :
    (a : R) * absDef_396 g t a = 1 := by
  have hdvd : a ∣ small g := Nat.dvd_factorial ha
    (ha'.trans (Nat.le_self_pow (by norm_num) _))
  unfold absDef_396
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  exact ht

theorem polynomial_rings_prop_lem_1274 (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g + 1) : CoreArithmeticEchelonNs2 (2 * g + k) (log_card_sum_le_lem hF hP g t x k) := by
  induction k with
  | zero =>
    refine ⟨?_, fun n hn => ?_⟩
    · simp [log_card_sum_le_lem, HahnSeries.coeff_single_same]
    · exact HahnSeries.coeff_single_of_ne (by push_cast at hn ⊢; omega)
  | succ k ih =>
    exact (polynomial_rings_prop_of_coprime_lem hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
      (polynomial_rings_eq_lem_4670 ht (by omega) (by omega)) (ih (by omega)) (coeff_sum_eq_zero_lem_24 _ _ _)).1

theorem polynomial_rings_eq_lem_6420 (hF : WittMvpolyPolyStruct18) (hP : MvpolyPolyCoeffStruct50) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g) :
    IsMvpolyPolySuppEqZeroPred (2 * g + k) (2 * g + k + 1) (log_card_sum_le_lem hF hP g t x k) (log_card_sum_le_lem hF hP g t x (k + 1))
      (IsMvpolyPolyCoprimeLtPred hF (2 * g + k) (2 * g + k + 1) (log_card_sum_le_lem hF hP g t x k)
        (mvpolyPolySumDef_94 (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))) := by
  exact (polynomial_rings_prop_of_coprime_lem hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
    (polynomial_rings_eq_lem_4670 ht (by omega) (by omega)) (polynomial_rings_prop_lem_1274 hF hP x hg ht (by omega))
    (coeff_sum_eq_zero_lem_24 _ _ _)).2

theorem coeff_sum_eq_zero_lem_12 {g j : ℕ} (b : ℕ → R⸨X⸩) (hj : j ≤ 4 * g + 1) : IsCoeffSumEqZeroPred2 g b j = b j := by
  rw [IsCoeffSumEqZeroPred2]
  simp only [show g = 0 ∨ j ≤ 4 * g + 1 from Or.inr hj, ↓reduceIte]

theorem coeff_sum_mem_lem_40 {g j : ℕ} (b : ℕ → R⸨X⸩) (hg : 0 < g) (hj : 4 * g + 1 < j) :
    IsCoeffSumEqZeroPred2 g b j = b (2 * g) * IsCoeffSumEqZeroPred2 g b (j - 2 * g) - ∑ l ∈ Finset.range j,
      (b (2 * g) * IsCoeffSumEqZeroPred2 g b (j - 2 * g)).coeff (-(l : ℤ)) • IsCoeffSumEqZeroPred2 g b l := by
  rw [IsCoeffSumEqZeroPred2]
  simp only [show ¬(g = 0 ∨ j ≤ 4 * g + 1) by omega, ↓reduceIte]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l => (b (2 * g) * IsCoeffSumEqZeroPred2 g b (j - 2 * g)).coeff (-(l : ℤ)) •
    IsCoeffSumEqZeroPred2 g b l) j

end Basic

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsConstructionNs
