module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51
public import Proofs.Finset.FinsetSum26

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518.AuxNs2855
open MvPolynomial

def auxDef_7760 (r : ℝ) : ℕ → ℕ → ℝ := fun i j =>
  if i = 3 ∧ j = 1 then 1 else if i = 0 ∧ j = 3 then -r else 0

def coeffDef_31 (g : aux_sym_3199) : ℕ → ℕ → ℝ := fun i j =>
  ((g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℚ) : ℝ)

theorem aux_lem_25810 (r : ℝ) : aux_sym_5568 (auxDef_7760 r) 54 := by
  intro i j h
  simp only [auxDef_7760] at h
  split_ifs at h with h1 h2
  · omega
  · omega
  · exact absurd rfl h

theorem aux_eq_lem_10991 (r u v : ℝ) : sumDef_162 (auxDef_7760 r) u v = u ^ 3 * v - r * v ^ 3 := by
  simp [sumDef_162, auxDef_7760, Finset.sum_range_succ]
  ring

theorem aux_eq_lem_10641 (r u v : ℝ) :
    auxDef_8631 (auxDef_7760 r) 1 0 u v = 3 * u ^ 2 * v := by
  simp [auxDef_8631, auxDef_7760, Finset.sum_range_succ]

theorem aux_eq_lem_4961 (r u v : ℝ) :
    auxDef_8631 (auxDef_7760 r) 0 1 u v = u ^ 3 - 3 * r * v ^ 2 := by
  simp [auxDef_8631, auxDef_7760, Finset.sum_range_succ]
  ring

theorem aux_eq_lem_8619 (r u v : ℝ) :
    auxDef_8631 (auxDef_7760 r) 2 0 u v = 3 * u * v := by
  simp [auxDef_8631, auxDef_7760, Finset.sum_range_succ]

theorem aux_eq_lem_13033 (r u v : ℝ) :
    auxDef_8631 (auxDef_7760 r) 1 1 u v = 3 * u ^ 2 := by
  simp [auxDef_8631, auxDef_7760, Finset.sum_range_succ]

theorem aux_eq_lem_2222 (r u v : ℝ) :
    auxDef_8631 (auxDef_7760 r) 0 2 u v = -(3 * r * v) := by
  simp only [auxDef_8631, auxDef_7760, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  exact Or.inl (mul_comm r 3)

theorem finsupp_eq_lem_136 (i j : ℕ) :
    (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = i ∧
      (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by
  simp

theorem aux_lem_5043 {g : aux_sym_3199} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) :
    aux_sym_5568 (coeffDef_31 g) 48 := by
  intro i j h
  have hc : g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := by
    intro h0
    exact h (by simp [coeffDef_31, h0])
  have hm := hg _ (MvPolynomial.mem_support_iff.mpr hc)
  obtain ⟨h0, h1⟩ := finsupp_eq_lem_136 i j
  rw [h0, h1] at hm
  omega

theorem eval_sum_eq_lem {g : aux_sym_3199} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (a b : ℚ) :
    eval ![a, b] g = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 4,
      g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j := by
  classical
  set e : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  have he : Set.InjOn e ↑(Finset.range 5 ×ˢ Finset.range 4) := by
    intro p _ q _ h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp only [e, (finsupp_eq_lem_136 _ _).1, (finsupp_eq_lem_136 _ _).2] at h0 h1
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
    simp only [e, Fin.prod_univ_two, (finsupp_eq_lem_136 _ _).1,
      (finsupp_eq_lem_136 _ _).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]

theorem aux_lem_611 {g : aux_sym_3199} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (r : ℚ) (z : ℤ × ℤ) :
    ((val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z : ℚ) : ℝ) =
      sumDef_162 (auxDef_7760 r + coeffDef_31 g) (z.1 : ℝ) (z.2 : ℝ) := by
  rw [aux_eq_lem_13903, aux_eq_lem_10991]
  have aux_sym_1515 : val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z =
      (z.2 : ℚ) * ((z.1 : ℚ) ^ 3 - r * (z.2 : ℚ) ^ 2) + eval ![(z.1 : ℚ), (z.2 : ℚ)] g := by
    simp [val, ev]
  rw [aux_sym_1515, eval_sum_eq_lem hg]
  simp only [sumDef_162, coeffDef_31]
  push_cast
  ring

def AuxNs6425 (e s u v : ℝ) : Prop :=
  e * s ^ 12 ≤ u ∧ e * u ≤ s ^ 12 ∧ e * s ^ 18 ≤ v ∧ e * v ≤ s ^ 18

theorem aux_le_lem_4813 {e t x : ℝ} (he : 0 < e) (ht : 0 ≤ t) (hx : e * t ≤ x)
    (hx' : e * x ≤ t) : |x| ≤ (1 + 1 / e) * t := by
  have hx0 : 0 ≤ x := le_trans (mul_nonneg he.le ht) hx
  rw [abs_of_nonneg hx0]
  have h1 : x ≤ 1 / e * t := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ he, mul_comm]
    exact hx'
  nlinarith

theorem AuxNs6425.aux_lem_262 {e s u v : ℝ} (he : 0 < e) (hs : 1 ≤ s) (h : AuxNs6425 e s u v) :
    |u| ≤ (1 + 1 / e) * s ^ 12 ∧ |v| ≤ (1 + 1 / e) * s ^ 18 := by
  have hs0 : 0 ≤ s := by linarith
  exact ⟨aux_le_lem_4813 he (pow_nonneg hs0 _) h.1 h.2.1,
    aux_le_lem_4813 he (pow_nonneg hs0 _) h.2.2.1 h.2.2.2⟩

theorem aux_le_lem_368 {γ : ℕ → ℕ → ℝ} (hγ : aux_sym_5568 γ 48) {e : ℝ} (he : 0 < e) (r : ℝ) :
    ∃ K₁ : ℝ, ∀ s u v : ℝ, 1 ≤ s → AuxNs6425 e s u v → |sumDef_162 (auxDef_7760 r + γ) u v| ≤ s ^ 27 →
      |u ^ 3 - r * v ^ 2| ≤ K₁ * s ^ 30 := by
  set K : ℝ := 1 + 1 / e with h_step_23840
  set B : ℝ := auxDef_8181 γ * K ^ 7 with h_step_18648
  refine ⟨(1 + B) / e, fun s u v hs aux_sym_903 aux_sym_1515 => ?_⟩
  obtain ⟨hu, aux_sym_6589⟩ := aux_sym_903.aux_lem_262 he hs
  have hK : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hP : |sumDef_162 γ u v| ≤ B * s ^ 48 := by
    have := aux_le_lem_4590 hγ 0 0 hK hs hu aux_sym_6589
    simpa [aux_eq_lem_9504, h_step_18648] using this
  have hsplit : sumDef_162 (auxDef_7760 r + γ) u v = v * (u ^ 3 - r * v ^ 2) + sumDef_162 γ u v := by
    rw [aux_eq_lem_13903, aux_eq_lem_10991]
    ring
  have hs0 : 0 < s := by linarith
  have aux_sym_2136 : 0 < e * s ^ 18 := by positivity
  have aux_sym_10642 : 0 < v := lt_of_lt_of_le aux_sym_2136 aux_sym_903.2.2.1
  have h_step_19903 : s ^ 27 ≤ s ^ 48 := pow_le_pow_right₀ hs (by norm_num)
  have h_step_7688 : v * |u ^ 3 - r * v ^ 2| ≤ (1 + B) * s ^ 48 := by
    have habs : |v * (u ^ 3 - r * v ^ 2)| ≤
        |sumDef_162 (auxDef_7760 r + γ) u v| + |sumDef_162 γ u v| := by
      have : v * (u ^ 3 - r * v ^ 2) = sumDef_162 (auxDef_7760 r + γ) u v - sumDef_162 γ u v := by
        rw [hsplit]
        ring
      rw [this]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos aux_sym_10642] at habs
    linarith
  have aux_sym_8976 : e * s ^ 18 * |u ^ 3 - r * v ^ 2| ≤ v * |u ^ 3 - r * v ^ 2| :=
    mul_le_mul_of_nonneg_right aux_sym_903.2.2.1 (abs_nonneg _)
  have hgoal : |u ^ 3 - r * v ^ 2| * (e * s ^ 18) ≤ (1 + B) / e * s ^ 30 * (e * s ^ 18) := by
    have aux_sym_8526 : (1 + B) / e * s ^ 30 * (e * s ^ 18) = (1 + B) * s ^ 48 := by
      field_simp
    rw [aux_sym_8526]
    linarith
  exact le_of_mul_le_mul_right hgoal aux_sym_2136

end aux_sym_5167.AuxNs288.AuxNs4518.AuxNs2855
