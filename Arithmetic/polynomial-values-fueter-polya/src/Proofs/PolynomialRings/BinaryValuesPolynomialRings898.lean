module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial

namespace PolynomialRingsNs298

def polynomialRingsDef_898 : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial := renameEquiv ℚ (Equiv.swap 0 1)

lemma polynomial_rings_eq_zero_lem_258 (z : ℚ × ℚ) : CombinatoricsGraphNs350 polynomialRingsDef_898 z = (z.2, z.1) := by
  simp [CombinatoricsGraphNs350, polynomialRingsDef_898, ev]

lemma polynomial_rings_eq_zero_lem_442 : CombinatoricsGraphNs350 polynomialRingsDef_898 0 = 0 := by
  simp [polynomial_rings_eq_zero_lem_258]

lemma tot_deg_eq_lem_30 (f : BinaryPolynomial) : polynomialRingsDef_898 (polynomialRingsDef_898 f) = f := by
  simp only [polynomialRingsDef_898, renameEquiv_apply, rename_rename]
  convert rename_id_apply f
  ext i
  simp

lemma tot_deg_eq_lem_2 (f : BinaryPolynomial) : (polynomialRingsDef_898 f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h := totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1) (polynomialRingsDef_898 f)
  rwa [show rename (Equiv.swap (0 : Fin 2) 1) (polynomialRingsDef_898 f) = f from tot_deg_eq_lem_30 f] at h

lemma deg_eq_lem_106 (f : BinaryPolynomial) : (polynomialRingsDef_898 f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa [polynomialRingsDef_898] using h

lemma sum_mem_lem_2 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma tot_deg_eq_lem_12 {f : BinaryPolynomial} (hf : f ≠ 0) : CoreArithmeticNs54 f 1 f.totalDegree := by
  refine ⟨fun m hm => ?_, ?_⟩
  · have h := le_totalDegree hm
    rw [sum_mem_lem_2] at h
    simp only [wt, mul_one]
    exact_mod_cast h
  · have coeff_ne_zero_of_val_lem : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty])
    obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup f.support coeff_ne_zero_of_val_lem (fun s => s.sum fun _ e => e)
    refine ⟨m, hm, ?_⟩
    rw [totalDegree, h, sum_mem_lem_2]
    simp [wt]

lemma polynomial_rings_ne_zero_lem_450 {g : BinaryPolynomial} {lam μ : ℚ} (h : CoreArithmeticNs54 g lam μ) : g ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm, -⟩ := h.2
  simp at hm

lemma polynomial_rings_iff_lem_250 {z : ℚ × ℚ} {κ c : ℝ} :
    z ∈ MatrixLinearNs2836 1 κ c ↔ 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * z.2 ∧ c < z.2 := by
  simp [MatrixLinearNs2836]

lemma abs_iff_lem_148 {z : ℚ × ℚ} {a κ c : ℝ} :
    z ∈ IsMatrixLinearExistsPred266 1 a κ c ↔ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < z.2 := by
  simp [IsMatrixLinearExistsPred266]

lemma polynomial_rings_le_of_deg_lem {f : BinaryPolynomial} (h : f.degreeOf 1 ≤ 1) : IsPrimeZmodLtPred8 f CoreArithmeticNs2110 := by
  refine ⟨polynomialRingsDef_898, 0, polynomial_rings_eq_zero_lem_442, by rw [deg_eq_lem_106]; exact h,
    fun c hc => ⟨0, fun t ht => ?_⟩⟩
  rw [polynomial_rings_eq_zero_lem_258]
  exact ⟨hc.le, ht.le⟩

lemma abs_le_lem_1312 {lam : ℚ} {a κ κ' c c' : ℝ} (hκ : κ ≤ κ') (hc : c' ≤ c) (hc0 : 0 ≤ c) :
    IsMatrixLinearExistsPred266 lam a κ c ⊆ IsMatrixLinearExistsPred266 lam a κ' c' := by
  rintro z ⟨h1, h2⟩
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg (by linarith) _)),
    hc.trans_lt h2⟩

lemma abs_exists_lem_376 (hL : IsAbsLePred84) (f : BinaryPolynomial) {ι : Type*} (R : Finset ι) (T : ι → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, IsAbsEqZeroPred28 f (T a)) : IsAbsEqZeroPred28 f (⋃ a ∈ R, T a) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    exact (hL f).1 _ _ (by simp) ((hL f).2.2 0).1
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma polynomial_rings_le_lem_1284 (hL : IsAbsLePred84) (f : BinaryPolynomial) (lam : ℚ) (R : Finset ℝ)
    (h : ∀ a ∈ R, CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 lam a) (IsAbsEqZeroPred28 f)) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ a ∈ R, IsAbsEqZeroPred28 f (IsMatrixLinearExistsPred266 lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨κ, c, hκ, hc, hs⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨h_eq_hyp_5694, matrix_deriv_coeff_eq_lem, h_step_hyp_23748, hca, hA⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min κ h_eq_hyp_5694, max c matrix_deriv_coeff_eq_lem, lt_min hκ h_step_hyp_23748, lt_max_of_lt_left hc, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact (hL f).1 _ _ (abs_le_lem_1312 (min_le_right _ _) (le_max_right _ _)
        (le_max_of_le_right hca.le)) hA
    · exact (hL f).1 _ _ (abs_le_lem_1312 (min_le_left _ _) (le_max_left _ _)
        (le_max_of_le_left hc.le)) (hs b hb)

end PolynomialRingsNs298

open PolynomialRingsNs298 in
theorem deg_le_lem_56 : IsArtinGaloisEqPred566 := by
  intro hL hA hM hT hS h_step_hyp_25732 f hf
  by_cases mvpoly_poly_submodule_exists_lem_6 : WittSubspaceNs904 f CoreArithmeticNs2110
  · exact Or.inr mvpoly_poly_submodule_exists_lem_6
  left
  by_cases hd : f.degreeOf 1 ≤ 1
  · exact absurd (Or.inl (polynomial_rings_le_of_deg_lem hd)) mvpoly_poly_submodule_exists_lem_6
  have has_deriv_eq_lem_62 : 2 ≤ f.degreeOf 1 := by omega
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have htop : CoreArithmeticNs54 f 1 (f.totalDegree : ℚ) := tot_deg_eq_lem_12 core_arithmetic_eq_zero_lem_46
  obtain ⟨h_mem_hyp_2270, c1, h_le_hyp_2576, hc1, h1⟩ : CoreArithmeticNs2236 (MatrixLinearNs2836 1) (IsAbsEqZeroPred28 f) := by
    have hsub : CoreArithmeticNs2236 (MatrixLinearNs2836 1) (· ⊆ CoreArithmeticNs2110) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [polynomial_rings_iff_lem_250] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      exact ⟨hz.1.le, by exact_mod_cast h0⟩⟩
    rcases h_step_hyp_25732 f 1 core_arithmetic_eq_zero_lem_46 one_pos CoreArithmeticNs2110 hsub (Or.inl ⟨hf, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd h mvpoly_poly_submodule_exists_lem_6
    · exact absurd ⟨hf, le_rfl⟩ h.1
  obtain ⟨h_le_hyp_9606, c2, h_step_hyp_44066, norm_le_lem_26, h2⟩ : CoreArithmeticNs2236 (MatrixLinearNs2836 1) (IsAbsEqZeroPred28 (polynomialRingsDef_898 f)) := by
    have hg0 : polynomialRingsDef_898 f ≠ 0 := by
      intro h
      exact core_arithmetic_eq_zero_lem_46 (by simpa using congrArg polynomialRingsDef_898.symm h)
    have hgd : 3 ≤ (polynomialRingsDef_898 f).totalDegree := by rwa [tot_deg_eq_lem_2]
    have hsub : CoreArithmeticNs2236 (MatrixLinearNs2836 1) (· ⊆ CombinatoricsGraphNs350 polynomialRingsDef_898 ⁻¹' CoreArithmeticNs2110) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [polynomial_rings_iff_lem_250] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      rw [Set.mem_preimage, polynomial_rings_eq_zero_lem_258]
      exact ⟨by exact_mod_cast h0, hz.1.le⟩⟩
    rcases h_step_hyp_25732 _ 1 hg0 one_pos _ hsub (Or.inl ⟨hgd, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd ((hT polynomialRingsDef_898 f CoreArithmeticNs2110 polynomial_rings_eq_zero_lem_442).2.2.2.2.2.1 h) mvpoly_poly_submodule_exists_lem_6
    · exact absurd ⟨hgd, le_rfl⟩ h.1
  have h2' : IsAbsEqZeroPred28 f (CombinatoricsGraphNs350 polynomialRingsDef_898 '' MatrixLinearNs2836 1 h_le_hyp_9606 c2) :=
    (hT polynomialRingsDef_898 f (MatrixLinearNs2836 1 h_le_hyp_9606 c2) polynomial_rings_eq_zero_lem_442).2.2.2.2.2.2
      (fun z => ⟨(z.2, z.1), by simp [polynomial_rings_eq_zero_lem_258]⟩) h2
  set p := (core_arithmetic_eq_lem_258 f 1 (f.totalDegree : ℚ)).map (algebraMap ℚ ℝ)
  set R := p.roots.toFinset.filter (fun a => 0 < a ∧ 0 < sumDef_10 f 1 (f.totalDegree : ℚ) a) with hR
  have h_mem_hyp_2030 : ∀ a : ℝ, 0 < a → 0 < sumDef_10 f 1 (f.totalDegree : ℚ) a → a ∈ R := by
    intro a ha hm
    have hm' := hm
    simp only [sumDef_10] at hm'
    rw [Polynomial.rootMultiplicity_pos'] at hm'
    rw [hR, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots']
    exact ⟨hm', ha, hm⟩
  have h_mem_hyp_1770 : ∀ a ∈ R, CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 1 a) (IsAbsEqZeroPred28 f) := by
    intro a ha
    obtain ⟨-, ha0, hm⟩ := Finset.mem_filter.1 ha
    have hsub : CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 1 a) (· ⊆ CoreArithmeticNs2110) := ⟨a / 2, 1, by positivity, one_pos, fun z hz => by
      rw [abs_iff_lem_148] at hz
      have h' := (abs_le.1 hz.1).1
      have core_arithmetic_eq_lem_15176 : (0 : ℝ) < z.2 := by linarith [hz.2]
      have hav : 0 < a / 2 * (z.2 : ℝ) := by positivity
      have hu : (0 : ℝ) ≤ z.1 := by linarith
      exact ⟨by exact_mod_cast hu, by exact_mod_cast core_arithmetic_eq_lem_15176.le⟩⟩
    rcases hS f 1 _ a CoreArithmeticNs2110 htop one_pos ha0 hm hsub hf has_deriv_eq_lem_62 (Or.inl le_rfl)
      (fun g n ν hg hn _ _ => h_step_hyp_25732 g n (polynomial_rings_ne_zero_lem_450 hg) (by exact_mod_cast hn)) with h | h
    · exact h
    · exact absurd h mvpoly_poly_submodule_exists_lem_6
  obtain ⟨h_le_hyp_266, matrix_linear_eq_lem_12938, h_step_hyp_32334, hc3, h3⟩ := polynomial_rings_le_lem_1284 hL f 1 R h_mem_hyp_1770
  have h_eq_hyp_9622 : IsAbsEqZeroPred28 f (⋃ a ∈ R, IsMatrixLinearExistsPred266 1 a h_le_hyp_266 matrix_linear_eq_lem_12938) := abs_exists_lem_376 hL f R _ h3
  set A : ℚ := (⌈1 / h_le_hyp_9606⌉₊ : ℚ) with h_step_hyp_60346
  have hA1 : 1 / h_le_hyp_9606 ≤ (A : ℝ) := by
    rw [h_step_hyp_60346, Rat.cast_natCast]
    exact Nat.le_ceil _
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := by
    rw [h_step_hyp_60346, Rat.cast_natCast]
    positivity
  have hκ : 0 < min h_mem_hyp_2270 h_le_hyp_266 := lt_min h_le_hyp_2576 h_step_hyp_32334
  obtain ⟨combinatoricsGraphDef_634, h_eq_hyp_1426, hdom⟩ := hA f 1 _ (min h_mem_hyp_2270 h_le_hyp_266) A htop one_pos hκ
  have h4 : IsAbsEqZeroPred28 f
      (MatrixLinearNs2836 1 A combinatoricsGraphDef_634 \ (MatrixLinearNs2836 1 (min h_mem_hyp_2270 h_le_hyp_266) combinatoricsGraphDef_634 ∪ IsMatrixLinearExistsPred354 f 1 f.totalDegree (min h_mem_hyp_2270 h_le_hyp_266) combinatoricsGraphDef_634)) := by
    refine hM f _ hdom (fun z hz => ?_) hf has_deriv_eq_lem_62 (Or.inr ⟨A, fun z hz => ?_⟩)
    · have hz' := polynomial_rings_iff_lem_250.1 hz.1
      have core_arithmetic_eq_lem_15176 : (0 : ℝ) < z.2 := by linarith [hz'.2.2]
      exact ⟨hz'.1, by exact_mod_cast core_arithmetic_eq_lem_15176⟩
    · have hz' := (polynomial_rings_iff_lem_250.1 hz.1).2.1
      exact_mod_cast hz'
  set n : ℕ := ⌈max (max c1 c2) (max matrix_linear_eq_lem_12938 combinatoricsGraphDef_634)⌉₊
  have hnr : max (max c1 c2) (max matrix_linear_eq_lem_12938 combinatoricsGraphDef_634) ≤ (n : ℝ) := Nat.le_ceil _
  have hn1 : c1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnr
  have hn2 : c2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnr
  have hn3 : matrix_linear_eq_lem_12938 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnr
  have h_le_hyp_8176 : combinatoricsGraphDef_634 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnr
  have hcov : CoreArithmeticNs2110 ⊆ {z : ℚ × ℚ | |z.1| ≤ n} ∪ {z | |z.2| ≤ n} ∪ MatrixLinearNs2836 1 h_mem_hyp_2270 c1 ∪
      CombinatoricsGraphNs350 polynomialRingsDef_898 '' MatrixLinearNs2836 1 h_le_hyp_9606 c2 ∪
      (MatrixLinearNs2836 1 A combinatoricsGraphDef_634 \ (MatrixLinearNs2836 1 (min h_mem_hyp_2270 h_le_hyp_266) combinatoricsGraphDef_634 ∪ IsMatrixLinearExistsPred354 f 1 f.totalDegree (min h_mem_hyp_2270 h_le_hyp_266) combinatoricsGraphDef_634)) ∪
      ⋃ a ∈ R, IsMatrixLinearExistsPred266 1 a h_le_hyp_266 matrix_linear_eq_lem_12938 := by
    rintro z ⟨hu, core_arithmetic_eq_lem_15176⟩
    simp only [Set.mem_union]
    by_cases hu' : z.1 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (show |z.1| ≤ n by rwa [abs_of_nonneg hu])))))
    by_cases hv' : z.2 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (show |z.2| ≤ n by rwa [abs_of_nonneg core_arithmetic_eq_lem_15176])))))
    have complex_analytic_ne_zero_lem_68 : (n : ℝ) < z.1 := by exact_mod_cast not_le.1 hu'
    have h_step_hyp_868 : (n : ℝ) < z.2 := by exact_mod_cast not_le.1 hv'
    have hu0 : (0 : ℝ) < z.1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have abs_sum_le_lem_246 : (0 : ℝ) < z.2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    by_cases h31 : (z.1 : ℝ) ≤ h_mem_hyp_2270 * z.2
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        (polynomial_rings_iff_lem_250.2 ⟨by exact_mod_cast hu0, h31, by linarith⟩))))
    by_cases h42 : (z.2 : ℝ) ≤ h_le_hyp_9606 * z.1
    · refine Or.inl (Or.inl (Or.inr ⟨(z.2, z.1),
        polynomial_rings_iff_lem_250.2 ⟨by exact_mod_cast abs_sum_le_lem_246, h42, by simp; linarith⟩,
        by simp [polynomial_rings_eq_zero_lem_258]⟩))
    by_cases h_le_hyp_1552 : z ∈ IsMatrixLinearExistsPred354 f 1 f.totalDegree (min h_mem_hyp_2270 h_le_hyp_266) combinatoricsGraphDef_634
    · obtain ⟨a, ha, hm, hza⟩ := h_le_hyp_1552
      rw [abs_iff_lem_148] at hza
      refine Or.inr (Set.mem_iUnion₂.2 ⟨a, h_mem_hyp_2030 a ha hm, abs_iff_lem_148.2 ⟨?_, by linarith⟩⟩)
      exact hza.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) abs_sum_le_lem_246.le)
    · refine Or.inl (Or.inr ⟨polynomial_rings_iff_lem_250.2 ⟨by exact_mod_cast hu0, ?_, by linarith⟩, ?_⟩)
      · have hk : 1 ≤ (A : ℝ) * h_le_hyp_9606 := by rwa [div_le_iff₀ h_step_hyp_44066] at hA1
        have hlt : h_le_hyp_9606 * (z.1 : ℝ) < z.2 := lt_of_not_ge h42
        calc (z.1 : ℝ) ≤ (A * h_le_hyp_9606) * z.1 := le_mul_of_one_le_left hu0.le hk
          _ = A * (h_le_hyp_9606 * z.1) := by ring
          _ ≤ A * z.2 := mul_le_mul_of_nonneg_left hlt.le h_ne_zero_hyp_1368
      · rintro (hz | hz)
        · have hz' := (polynomial_rings_iff_lem_250.1 hz).2.1
          have : (min h_mem_hyp_2270 h_le_hyp_266) * (z.2 : ℝ) ≤ h_mem_hyp_2270 * z.2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) abs_sum_le_lem_246.le
          exact h31 (by linarith)
        · exact h_le_hyp_1552 hz
  refine (hL f).1 _ _ hcov ?_
  exact (hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _
    ((hL f).2.2 n).1 ((hL f).2.2 n).2) h1) h2') h4) h_eq_hyp_9622

end Arithmetic2.Deduction.BinaryValues
