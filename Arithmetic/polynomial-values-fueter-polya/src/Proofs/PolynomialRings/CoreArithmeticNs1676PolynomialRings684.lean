module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1676Sum454

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues.CoreArithmeticNs1676
open MvPolynomial

def polynomialRingsDef_684 (r : ℝ) : ℕ → ℕ → ℝ := fun i j =>
  if i = 3 ∧ j = 1 then 1 else if i = 0 ∧ j = 3 then -r else 0

def mvpolyPolyCoeffDef_42 (g : BinaryPolynomial) : ℕ → ℕ → ℝ := fun i j =>
  ((g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℚ) : ℝ)

theorem polynomial_rings_eq_lem_5786 (r : ℝ) : CombinatoricsGraphNs552 (polynomialRingsDef_684 r) 54 := by
  intro i j h
  simp only [polynomialRingsDef_684] at h
  split_ifs at h with h1 h2
  · omega
  · omega
  · exact absurd rfl h

theorem polynomial_rings_eq_lem_4902 (r u v : ℝ) : sumDef_454 (polynomialRingsDef_684 r) u v = u ^ 3 * v - r * v ^ 3 := by
  simp [sumDef_454, polynomialRingsDef_684, Finset.sum_range_succ]
  ring

theorem polynomial_rings_eq_lem_4726 (r u v : ℝ) :
    absDef_358 (polynomialRingsDef_684 r) 1 0 u v = 3 * u ^ 2 * v := by
  simp [absDef_358, polynomialRingsDef_684, Finset.sum_range_succ]

theorem polynomial_rings_eq_lem_2168 (r u v : ℝ) :
    absDef_358 (polynomialRingsDef_684 r) 0 1 u v = u ^ 3 - 3 * r * v ^ 2 := by
  simp [absDef_358, polynomialRingsDef_684, Finset.sum_range_succ]
  ring

theorem polynomial_rings_eq_lem_3846 (r u v : ℝ) :
    absDef_358 (polynomialRingsDef_684 r) 2 0 u v = 3 * u * v := by
  simp [absDef_358, polynomialRingsDef_684, Finset.sum_range_succ]

theorem polynomial_rings_eq_lem_5878 (r u v : ℝ) :
    absDef_358 (polynomialRingsDef_684 r) 1 1 u v = 3 * u ^ 2 := by
  simp [absDef_358, polynomialRingsDef_684, Finset.sum_range_succ]

theorem polynomial_rings_eq_lem_890 (r u v : ℝ) :
    absDef_358 (polynomialRingsDef_684 r) 0 2 u v = -(3 * r * v) := by
  simp only [absDef_358, polynomialRingsDef_684, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  exact Or.inl (mul_comm r 3)

theorem polynomial_rings_eq_lem_5692 (i j : ℕ) :
    (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = i ∧
      (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by
  simp

theorem polynomial_rings_prop_of_supp_lem {g : BinaryPolynomial} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) :
    CombinatoricsGraphNs552 (mvpolyPolyCoeffDef_42 g) 48 := by
  intro i j h
  have hc : g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := by
    intro h0
    exact h (by simp [mvpolyPolyCoeffDef_42, h0])
  have hm := hg _ (MvPolynomial.mem_support_iff.mpr hc)
  obtain ⟨h0, h1⟩ := polynomial_rings_eq_lem_5692 i j
  rw [h0, h1] at hm
  omega

theorem polynomial_rings_prop_of_mvpoly_poly_lem_8 {g : BinaryPolynomial} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (a b : ℚ) :
    eval ![a, b] g = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 4,
      g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j := by
  classical
  set e : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  have he : Set.InjOn e ↑(Finset.range 5 ×ˢ Finset.range 4) := by
    intro p _ q _ h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp only [e, (polynomial_rings_eq_lem_5692 _ _).1, (polynomial_rings_eq_lem_5692 _ _).2] at h0 h1
    exact Prod.ext h0 h1
  have hsub : g.support ⊆ (Finset.range 5 ×ˢ Finset.range 4).image e := by
    intro m hm
    have := hg m hm
    refine Finset.mem_image.mpr ⟨(m 0, m 1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · ext k
      fin_cases k <;> simp [e]
  rw [MvPolynomial.eval_eq', ← Finset.sum_product' (f := fun i j =>
    g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j)]
  rw [Finset.sum_subset hsub, Finset.sum_image he]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [e, Fin.prod_univ_two, (polynomial_rings_eq_lem_5692 _ _).1,
      (polynomial_rings_eq_lem_5692 _ _).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]

theorem matrix_linear_eq_lem_226 {g : BinaryPolynomial} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (r : ℚ) (z : ℤ × ℤ) :
    ((val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z : ℚ) : ℝ) =
      sumDef_454 (polynomialRingsDef_684 r + mvpolyPolyCoeffDef_42 g) (z.1 : ℝ) (z.2 : ℝ) := by
  rw [combinatorics_graph_eq_lem_5290, polynomial_rings_eq_lem_4902]
  have zmodDef_48 : val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z =
      (z.2 : ℚ) * ((z.1 : ℚ) ^ 3 - r * (z.2 : ℚ) ^ 2) + eval ![(z.1 : ℚ), (z.2 : ℚ)] g := by
    simp [val, ev]
  rw [zmodDef_48, polynomial_rings_prop_of_mvpoly_poly_lem_8 hg]
  simp only [sumDef_454, mvpolyPolyCoeffDef_42]
  push_cast
  ring

def PolynomialRingsNs2160 (e s u v : ℝ) : Prop :=
  e * s ^ 12 ≤ u ∧ e * u ≤ s ^ 12 ∧ e * s ^ 18 ≤ v ∧ e * v ≤ s ^ 18

theorem abs_le_lem_1086 {e t x : ℝ} (he : 0 < e) (ht : 0 ≤ t) (hx : e * t ≤ x)
    (hx' : e * x ≤ t) : |x| ≤ (1 + 1 / e) * t := by
  have hx0 : 0 ≤ x := le_trans (mul_nonneg he.le ht) hx
  rw [abs_of_nonneg hx0]
  have h1 : x ≤ 1 / e * t := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ he, mul_comm]
    exact hx'
  nlinarith

theorem PolynomialRingsNs2160.norm_abs_le_of_card_lem {e s u v : ℝ} (he : 0 < e) (hs : 1 ≤ s) (h : PolynomialRingsNs2160 e s u v) :
    |u| ≤ (1 + 1 / e) * s ^ 12 ∧ |v| ≤ (1 + 1 / e) * s ^ 18 := by
  have hs0 : 0 ≤ s := by linarith
  exact ⟨abs_le_lem_1086 he (pow_nonneg hs0 _) h.1 h.2.1,
    abs_le_lem_1086 he (pow_nonneg hs0 _) h.2.2.1 h.2.2.2⟩

theorem abs_le_lem_94 {γ : ℕ → ℕ → ℝ} (hγ : CombinatoricsGraphNs552 γ 48) {e : ℝ} (he : 0 < e) (r : ℝ) :
    ∃ K₁ : ℝ, ∀ s u v : ℝ, 1 ≤ s → PolynomialRingsNs2160 e s u v → |sumDef_454 (polynomialRingsDef_684 r + γ) u v| ≤ s ^ 27 →
      |u ^ 3 - r * v ^ 2| ≤ K₁ * s ^ 30 := by
  set K : ℝ := 1 + 1 / e with h_step_hyp_26958
  set B : ℝ := cardSuppSumDef γ * K ^ 7 with h_step_hyp_21066
  refine ⟨(1 + B) / e, fun s u v hs prod_prop_lem zmodDef_48 => ?_⟩
  obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := prod_prop_lem.norm_abs_le_of_card_lem he hs
  have hK : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hP : |sumDef_454 γ u v| ≤ B * s ^ 48 := by
    have := abs_le_lem_1038 hγ 0 0 hK hs hu core_arithmetic_eq_lem_15176
    simpa [combinatorics_graph_eq_lem_3520, h_step_hyp_21066] using this
  have hsplit : sumDef_454 (polynomialRingsDef_684 r + γ) u v = v * (u ^ 3 - r * v ^ 2) + sumDef_454 γ u v := by
    rw [combinatorics_graph_eq_lem_5290, polynomial_rings_eq_lem_4902]
    ring
  have hs0 : 0 < s := by linarith
  have core_arithmetic_eq_lem_4516 : 0 < e * s ^ 18 := by positivity
  have abs_sum_le_lem_246 : 0 < v := lt_of_lt_of_le core_arithmetic_eq_lem_4516 prod_prop_lem.2.2.1
  have h_eq_hyp_3496 : s ^ 27 ≤ s ^ 48 := pow_le_pow_right₀ hs (by norm_num)
  have h_eq_hyp_1326 : v * |u ^ 3 - r * v ^ 2| ≤ (1 + B) * s ^ 48 := by
    have habs : |v * (u ^ 3 - r * v ^ 2)| ≤
        |sumDef_454 (polynomialRingsDef_684 r + γ) u v| + |sumDef_454 γ u v| := by
      have : v * (u ^ 3 - r * v ^ 2) = sumDef_454 (polynomialRingsDef_684 r + γ) u v - sumDef_454 γ u v := by
        rw [hsplit]
        ring
      rw [this]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos abs_sum_le_lem_246] at habs
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : e * s ^ 18 * |u ^ 3 - r * v ^ 2| ≤ v * |u ^ 3 - r * v ^ 2| :=
    mul_le_mul_of_nonneg_right prod_prop_lem.2.2.1 (abs_nonneg _)
  have hgoal : |u ^ 3 - r * v ^ 2| * (e * s ^ 18) ≤ (1 + B) / e * s ^ 30 * (e * s ^ 18) := by
    have coreArithmeticDef_2274 : (1 + B) / e * s ^ 30 * (e * s ^ 18) = (1 + B) * s ^ 48 := by
      field_simp
    rw [coreArithmeticDef_2274]
    linarith
  exact le_of_mul_le_mul_right hgoal core_arithmetic_eq_lem_4516

end Arithmetic2.Deduction.BinaryValues.CoreArithmeticNs1676
