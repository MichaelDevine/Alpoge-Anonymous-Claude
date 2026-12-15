module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
namespace PolynomialRingsNs1030
open MvPolynomial

theorem abs_lt_lem_308 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x⌋₊ = ⌊y⌋₊) : |x - y| < 1 := by
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one x
  have h3 := Nat.floor_le hy
  have h4 := Nat.lt_floor_add_one y
  have e : (⌊x⌋₊ : ℝ) = ⌊y⌋₊ := by rw [h]
  rw [abs_sub_lt_iff]
  constructor <;> linarith

theorem abs_le_lem_2062 {p q t₀ l : ℝ} (hl : 0 < l) (hp : t₀ ≤ p) (hq : t₀ ≤ q)
    (h : ⌊(p - t₀) / l⌋₊ = ⌊(q - t₀) / l⌋₊) : |p - q| ≤ l := by
  have hlt := abs_lt_lem_308 (div_nonneg (sub_nonneg.2 hp) hl.le)
    (div_nonneg (sub_nonneg.2 hq) hl.le) h
  have e : p - q = l * ((p - t₀) / l - (q - t₀) / l) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos hl]
  calc l * |(p - t₀) / l - (q - t₀) / l| ≤ l * 1 := by gcongr
    _ = l := mul_one l

theorem polynomial_rings_le_of_card_abs_lem (a CoreArithmeticNs3844 : ℝ)
    (hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ CoreArithmeticNs3844 * (1 + l * (w + w))) : 0 ≤ CoreArithmeticNs3844 := by
  have h := hR 0 0 0 1 ∅ le_rfl le_rfl (by simp)
  simpa using h

theorem polynomial_rings_prop_of_card_abs_lem_4 (a a' b b' CoreArithmeticNs3844 : ℝ) (ha : a' ≠ a)
    (hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ CoreArithmeticNs3844 * (1 + l * (w + w)))
    (S : Finset (ℤ × ℤ)) (l w : ℝ) (hw : 0 ≤ w)
    (hS : ∀ z ∈ S, ∀ z' ∈ S,
      |((z.1 : ℝ) - a * z.2 - b) - ((z'.1 : ℝ) - a * z'.2 - b)| ≤ w ∧
        |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| ≤ l) :
    (S.card : ℝ) ≤ CoreArithmeticNs3844 * (1 + max 1 ((l + w) / |a' - a|) * (w + w)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have zmodDef_324 := polynomial_rings_le_of_card_abs_lem a CoreArithmeticNs3844 hR
    have hM : 0 ≤ max 1 ((l + w) / |a' - a|) := le_trans zero_le_one (le_max_left _ _)
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg zmodDef_324 (add_nonneg zero_le_one (mul_nonneg hM (by linarith)))
  refine hR (b + ((z₀.1 : ℝ) - a * z₀.2 - b)) z₀.2 w _ S hw (le_max_left _ _) ?_
  intro z hz
  obtain ⟨h1, h2⟩ := hS z hz z₀ hz₀
  constructor
  · have e : (z.1 : ℝ) - a * z.2 - (b + ((z₀.1 : ℝ) - a * z₀.2 - b)) =
        ((z.1 : ℝ) - a * z.2 - b) - ((z₀.1 : ℝ) - a * z₀.2 - b) := by ring
    rw [e]
    exact h1
  · refine le_max_of_le_right ?_
    have hpos : 0 < |a' - a| := abs_pos.mpr (sub_ne_zero.mpr ha)
    rw [le_div_iff₀ hpos, ← abs_mul]
    have e : ((z.2 : ℝ) - z₀.2) * (a' - a) =
        (((z.1 : ℝ) - a * z.2 - b) - ((z₀.1 : ℝ) - a * z₀.2 - b)) -
          (((z.1 : ℝ) - a' * z.2 - b') - ((z₀.1 : ℝ) - a' * z₀.2 - b')) := by ring
    rw [e]
    obtain ⟨h_step_hyp_62540, h1b⟩ := abs_le.mp h1
    obtain ⟨h_step_hyp_34306, h2b⟩ := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith
theorem polynomial_rings_prop_of_card_abs_lem_6 (a a' b b' CoreArithmeticNs3844 : ℝ) (ha : a' ≠ a)
    (hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ CoreArithmeticNs3844 * (1 + l * (w + w)))
    (T : Finset (ℤ × ℤ)) (t₀ L l w : ℝ) (hl : 0 < l) (hw : 0 ≤ w) (hL : 0 ≤ L)
    (ht : ∀ z ∈ T, t₀ ≤ (z.1 : ℝ) - a' * z.2 - b' ∧ (z.1 : ℝ) - a' * z.2 - b' ≤ t₀ + L)
    (hs : ∀ z ∈ T, ∀ z' ∈ T,
      |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| ≤ l →
        |((z.1 : ℝ) - a * z.2 - b) - ((z'.1 : ℝ) - a * z'.2 - b)| ≤ w) :
    (T.card : ℝ) ≤ (L / l + 1) * (CoreArithmeticNs3844 * (1 + max 1 ((l + w) / |a' - a|) * (w + w))) := by
  classical
  set j : ℤ × ℤ → ℕ := fun z => ⌊((z.1 : ℝ) - a' * z.2 - b' - t₀) / l⌋₊
  have mvpoly_poly_coeff_eq_lem_106 : ∀ z ∈ T, j z ∈ Finset.range (⌊L / l⌋₊ + 1) := by
    intro z hz
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    gcongr
    linarith [(ht z hz).2]
  have zmodDef_324 := polynomial_rings_le_of_card_abs_lem a CoreArithmeticNs3844 hR
  have hM : 0 ≤ max 1 ((l + w) / |a' - a|) := le_trans zero_le_one (le_max_left _ _)
  have hB : 0 ≤ CoreArithmeticNs3844 * (1 + max 1 ((l + w) / |a' - a|) * (w + w)) :=
    mul_nonneg zmodDef_324 (add_nonneg zero_le_one (mul_nonneg hM (by linarith)))
  have h_step_hyp_26934 : ∀ k ∈ Finset.range (⌊L / l⌋₊ + 1),
      (((T.filter (fun z => j z = k)).card : ℕ) : ℝ) ≤
        CoreArithmeticNs3844 * (1 + max 1 ((l + w) / |a' - a|) * (w + w)) := by
    intro k _
    refine polynomial_rings_prop_of_card_abs_lem_4 a a' b b' CoreArithmeticNs3844 ha hR _ l w hw ?_
    intro z hz z' hz'
    rw [Finset.mem_filter] at hz hz'
    have core_arithmetic_prop_lem_1342 : |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| ≤ l :=
      abs_le_lem_2062 hl (ht z hz.1).1 (ht z' hz'.1).1 (hz.2.trans hz'.2.symm)
    exact ⟨hs z hz.1 z' hz'.1 core_arithmetic_prop_lem_1342, core_arithmetic_prop_lem_1342⟩
  have hN : ((⌊L / l⌋₊ + 1 : ℕ) : ℝ) ≤ L / l + 1 := by
    push_cast
    linarith [Nat.floor_le (div_nonneg hL hl.le)]
  rw [Finset.card_eq_sum_card_fiberwise mvpoly_poly_coeff_eq_lem_106, Nat.cast_sum]
  calc ∑ k ∈ Finset.range (⌊L / l⌋₊ + 1), (((T.filter (fun z => j z = k)).card : ℕ) : ℝ)
      ≤ ∑ _k ∈ Finset.range (⌊L / l⌋₊ + 1), CoreArithmeticNs3844 * (1 + max 1 ((l + w) / |a' - a|) * (w + w)) :=
        Finset.sum_le_sum h_step_hyp_26934
    _ = ((⌊L / l⌋₊ + 1 : ℕ) : ℝ) * (CoreArithmeticNs3844 * (1 + max 1 ((l + w) / |a' - a|) * (w + w))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (L / l + 1) * (CoreArithmeticNs3844 * (1 + max 1 ((l + w) / |a' - a|) * (w + w))) :=
        mul_le_mul_of_nonneg_right hN hB

end PolynomialRingsNs1030
end Arithmetic2.Deduction.BinaryValues
