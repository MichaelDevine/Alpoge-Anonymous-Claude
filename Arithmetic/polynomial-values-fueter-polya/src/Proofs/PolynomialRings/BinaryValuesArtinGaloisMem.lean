module

public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial

namespace PolynomialRingsNs1650

lemma artin_galois_mem_lem_24 (p q : BinaryPolynomial) (z : ℤ × ℤ) : val (p * q) z = val p z * val q z := by
  simp [val, ev]

lemma prod_mem_lem_162 {ι : Type*} (s : Finset ι) (p : ι → BinaryPolynomial) (z : ℤ × ℤ) :
    val (∏ i ∈ s, p i) z = ∏ i ∈ s, val (p i) z := by
  unfold val ev
  exact map_prod (MvPolynomial.eval _) _ _

lemma polynomial_rings_eq_lem_7062 (z : ℤ × ℤ) : val (X 0) z = z.1 := by simp [val, ev]

lemma polynomial_rings_eq_lem_2148 (z : ℤ × ℤ) : val (X 1) z = z.2 := by simp [val, ev]

def IsDerivSuppLtPred (i : Fin 2) (k : ℕ) (p : BinaryPolynomial) : Prop := ∀ s ∈ p.support, s i < k

lemma deriv_prop_lem_66 (i j : Fin 2) (k : ℕ) (p : BinaryPolynomial) (hp : IsDerivSuppLtPred j k p) :
    IsDerivSuppLtPred j k (pderiv i p) := by
  intro s hs
  rw [mem_support_iff, coeff_pderiv] at hs
  have h1 : s + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    intro h
    exact hs (by rw [h, zero_mul])
  calc s j ≤ (s + Finsupp.single i 1 : Fin 2 →₀ ℕ) j := by simp
    _ < k := hp _ h1

lemma deriv_prop_lem_12 (i : Fin 2) (k : ℕ) (p : BinaryPolynomial) (hp : IsDerivSuppLtPred i (k + 1) p) :
    IsDerivSuppLtPred i k (pderiv i p) := by
  intro s hs
  rw [mem_support_iff, coeff_pderiv] at hs
  have h1 : s + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    intro h
    exact hs (by rw [h, zero_mul])
  have := hp _ h1
  simp at this
  omega

lemma deriv_prop_lem_4 (i j : Fin 2) (k m : ℕ) (p : BinaryPolynomial) (hp : IsDerivSuppLtPred j k p) :
    IsDerivSuppLtPred j k ((pderiv i)^[m] p) := by
  induction m generalizing p with
  | zero => exact hp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (deriv_prop_lem_66 i j k p hp)

lemma deriv_eq_zero_lem_40 (i : Fin 2) (k : ℕ) (p : BinaryPolynomial) (hp : IsDerivSuppLtPred i k p) :
    (pderiv i)^[k] p = 0 := by
  induction k generalizing p with
  | zero =>
    exact support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun m hm =>
      Nat.not_lt_zero _ (hp m hm))
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (deriv_prop_lem_12 i k p hp)

lemma deriv_eq_zero_lem_108 (i : Fin 2) (k m : ℕ) (p : BinaryPolynomial) (hp : IsDerivSuppLtPred i k p)
    (hm : k ≤ m) :
    (pderiv i)^[m] p = 0 :=
  deriv_eq_zero_lem_40 i m p (fun s hs => (hp s hs).trans_le hm)

lemma deriv_deg_abs_exists_lem (i : Fin 2) (k : ℕ) (p : BinaryPolynomial) (hk : degreeOf i p < k) : IsDerivSuppLtPred i k p :=
  fun _ hs => (monomial_le_degreeOf i hs).trans_lt hk

lemma matrix_linear_prop_of_surj_lem_4 (matrix_eq_zero_lem_168 : complexAnalyticDef_28) (ε : ℝ) (hε : 0 < ε) (g : BinaryPolynomial) : ∃ (H : BinaryPolynomial) (C : ℝ), H ≠ 0 ∧
    ∀ z, val H z ≠ 0 →
      |(val (pderiv 0 g) z : ℝ)| ≤ C * matrix_linear_le_lem_4 z ^ ε * (|(z.2 : ℝ)| * |(val g z : ℝ)|) := by
  obtain ⟨H, C, hH, hb⟩ := matrix_eq_zero_lem_168 g (X 1) ε hε
  refine ⟨H, C, hH, fun z hz => ?_⟩
  have h := hb z hz
  rw [pderiv_X_self, pderiv_X_of_ne (by decide), mul_one, mul_zero, sub_zero, artin_galois_mem_lem_24,
    polynomial_rings_eq_lem_2148] at h
  calc _ ≤ _ := h
    _ = _ := by push_cast; rw [abs_mul]; ring

lemma core_arithmetic_prop_lem_2390 (matrix_eq_zero_lem_168 : complexAnalyticDef_28) (ε : ℝ) (hε : 0 < ε) (g : BinaryPolynomial) : ∃ (H : BinaryPolynomial) (C : ℝ), H ≠ 0 ∧
    ∀ z, val H z ≠ 0 →
      |(val (pderiv 1 g) z : ℝ)| ≤ C * matrix_linear_le_lem_4 z ^ ε * (|(z.1 : ℝ)| * |(val g z : ℝ)|) := by
  obtain ⟨H, C, hH, hb⟩ := matrix_eq_zero_lem_168 (X 0) g ε hε
  refine ⟨H, C, hH, fun z hz => ?_⟩
  have h := hb z hz
  rw [pderiv_X_self, pderiv_X_of_ne (by decide), one_mul, zero_mul, sub_zero, artin_galois_mem_lem_24,
    polynomial_rings_eq_lem_7062] at h
  calc _ ≤ _ := h
    _ = _ := by push_cast; rw [abs_mul]

lemma polynomial_rings_le_lem_444 (z : ℤ × ℤ) : 1 ≤ matrix_linear_le_lem_4 z := by
  unfold matrix_linear_le_lem_4
  have := abs_nonneg (z.1 : ℝ)
  have := abs_nonneg (z.2 : ℝ)
  linarith

end PolynomialRingsNs1650

open PolynomialRingsNs1650 in
theorem coreArithmeticDef_296 : IsCoreArithmeticEqPred972 := by
  intro matrix_eq_zero_lem_168 f ε hε
  choose H0 C0 h_ne_zero_hyp_280 polynomial_rings_eq_lem_496 using matrix_linear_prop_of_surj_lem_4 matrix_eq_zero_lem_168 ε hε
  choose H1 C1 h_le_hyp_1782 hb1 using core_arithmetic_prop_lem_2390 matrix_eq_zero_lem_168 ε hε
  set n := degreeOf 0 f + degreeOf 1 f + 1 with hn
  set G : ℕ → ℕ → BinaryPolynomial := fun a b => (pderiv 0)^[a] ((pderiv 1)^[b] f) with hG
  set F : ℕ → BinaryPolynomial := fun b => (pderiv 1)^[b] f with hF
  have hF0 : ∀ b, n ≤ b → F b = 0 := fun b hb =>
    deriv_eq_zero_lem_108 1 n b f (deriv_deg_abs_exists_lem 1 n f (by omega)) hb
  have h_ne_zero_hyp_1506 : ∀ a b, n ≤ a → G a b = 0 := fun a b ha =>
    deriv_eq_zero_lem_108 0 n a _ (deriv_prop_lem_4 1 0 n b f (deriv_deg_abs_exists_lem 0 n f (by omega))) ha
  set C : ℝ := 1 + ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| +
    ∑ b ∈ Finset.range n, |C1 (F b)| with hC
  have hS0 : 0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| := by positivity
  have hS1 : 0 ≤ ∑ b ∈ Finset.range n, |C1 (F b)| := by positivity
  have val_fld_5594 : ∀ a b, a < n → b < n → C0 (G a b) ≤ C := by
    intro a b ha hb
    have h1 : |C0 (G a b)| ≤ ∑ b ∈ Finset.range n, |C0 (G a b)| :=
      Finset.single_le_sum (f := fun b => |C0 (G a b)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hb)
    have h2 : ∑ b ∈ Finset.range n, |C0 (G a b)| ≤
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| :=
      Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range n, |C0 (G a b)|)
        (fun _ _ => by positivity) (Finset.mem_range.2 ha)
    have := le_abs_self (C0 (G a b))
    linarith
  have val_fld_5610 : ∀ b, b < n → C1 (F b) ≤ C := by
    intro b hb
    have h1 : |C1 (F b)| ≤ ∑ b ∈ Finset.range n, |C1 (F b)| :=
      Finset.single_le_sum (f := fun b => |C1 (F b)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hb)
    have := le_abs_self (C1 (F b))
    linarith
  refine ⟨(∏ a ∈ Finset.range n, ∏ b ∈ Finset.range n, H0 (G a b)) *
    ∏ b ∈ Finset.range n, H1 (F b), C, ?_, by linarith, ?_⟩
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2
      fun b _ => h_ne_zero_hyp_280 _) (Finset.prod_ne_zero_iff.2 fun b _ => h_le_hyp_1782 _)
  intro z hz i j
  rw [artin_galois_mem_lem_24, prod_mem_lem_162, prod_mem_lem_162] at hz
  simp_rw [prod_mem_lem_162] at hz
  obtain ⟨h_step_hyp_21172, matrix_linear_eq_lem_13028⟩ := mul_ne_zero_iff.1 hz
  have abs_sum_le_lem_246 : ∀ a b, a < n → b < n → val (H0 (G a b)) z ≠ 0 := fun a b ha hb =>
    Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 h_step_hyp_21172 a (Finset.mem_range.2 ha)) b
      (Finset.mem_range.2 hb)
  have hv1 : ∀ b, b < n → val (H1 (F b)) z ≠ 0 := fun b hb =>
    Finset.prod_ne_zero_iff.1 matrix_linear_eq_lem_13028 b (Finset.mem_range.2 hb)
  set s := matrix_linear_le_lem_4 z ^ ε with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by linarith [polynomial_rings_le_lem_444 z]) _
  have hK : 0 ≤ C * s := mul_nonneg (by linarith) hs0
  have hu : 0 ≤ 1 + |(z.1 : ℝ)| := by positivity
  have core_arithmetic_eq_lem_15176 : 0 ≤ 1 + |(z.2 : ℝ)| := by positivity
  have c1 : ∀ b, |(val (F b) z : ℝ)| ≤
      (C * s) ^ b * (1 + |(z.1 : ℝ)|) ^ b * |(val f z : ℝ)| := by
    intro b
    induction b with
    | zero => simp [hF]
    | succ b ih =>
      by_cases hb : b < n
      · have hFs : F (b + 1) = pderiv 1 (F b) := Function.iterate_succ_apply' _ _ _
        rw [hFs]
        calc _ ≤ C1 (F b) * s * (|(z.1 : ℝ)| * |(val (F b) z : ℝ)|) := hb1 _ z (hv1 b hb)
          _ ≤ C * s * ((1 + |(z.1 : ℝ)|) * |(val (F b) z : ℝ)|) := by
            gcongr
            · exact val_fld_5610 b hb
            · linarith
          _ ≤ C * s * ((1 + |(z.1 : ℝ)|) *
              ((C * s) ^ b * (1 + |(z.1 : ℝ)|) ^ b * |(val f z : ℝ)|)) := by gcongr
          _ = _ := by ring
      · rw [hF0 (b + 1) (by omega)]
        simp only [val, ev, map_zero, Rat.cast_zero, abs_zero]
        positivity
  have c0 : ∀ a b, |(val (G a b) z : ℝ)| ≤
      (C * s) ^ a * (1 + |(z.2 : ℝ)|) ^ a * |(val (F b) z : ℝ)| := by
    intro a b
    induction a with
    | zero => simp [hG, hF]
    | succ a ih =>
      by_cases hab : a < n ∧ b < n
      · have h_le_hyp_6126 : G (a + 1) b = pderiv 0 (G a b) := Function.iterate_succ_apply' _ _ _
        rw [h_le_hyp_6126]
        calc _ ≤ C0 (G a b) * s * (|(z.2 : ℝ)| * |(val (G a b) z : ℝ)|) :=
              polynomial_rings_eq_lem_496 _ z (abs_sum_le_lem_246 a b hab.1 hab.2)
          _ ≤ C * s * ((1 + |(z.2 : ℝ)|) * |(val (G a b) z : ℝ)|) := by
            gcongr
            · exact val_fld_5594 a b hab.1 hab.2
            · linarith
          _ ≤ C * s * ((1 + |(z.2 : ℝ)|) *
              ((C * s) ^ a * (1 + |(z.2 : ℝ)|) ^ a * |(val (F b) z : ℝ)|)) := by gcongr
          _ = _ := by ring
      · have hz : G (a + 1) b = 0 := by
          rcases not_and_or.1 hab with ha | hb
          · exact h_ne_zero_hyp_1506 _ _ (by omega)
          · have : F b = 0 := hF0 b (by omega)
            simp only [hG]
            rw [show (pderiv 1)^[b] f = F b from rfl, this]
            exact Function.iterate_fixed (map_zero _) _
        rw [hz]
        simp only [val, ev, map_zero, Rat.cast_zero, abs_zero]
        positivity
  calc _ ≤ (C * s) ^ i * (1 + |(z.2 : ℝ)|) ^ i * |(val (F j) z : ℝ)| := c0 i j
    _ ≤ (C * s) ^ i * (1 + |(z.2 : ℝ)|) ^ i *
        ((C * s) ^ j * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|) := by gcongr; exact c1 j
    _ = _ := by ring

end Arithmetic2.Deduction.BinaryValues
