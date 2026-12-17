module

public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open aux_sym_5167.aux_sym_6953.Dual IntermediateField
open scoped NNReal

namespace IntermediateFieldValuationNs46

theorem ne_zero_of_valuation_nnreal_lem_7 {K : Type} [Field K] (v : Valuation K ℝ≥0) {ι : Type} {s : Finset ι} {t : ι → K}
    (hs : ∑ i ∈ s, t i = 0) (aux_sym_8036 : ∃ i ∈ s, t i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (t i) = v (t j) ∧ t i ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀, h_step_4244⟩ := aux_sym_8036
  obtain ⟨k, hk, h_step_20580⟩ := Finset.exists_max_image s (fun i => v (t i)) ⟨i₀, hi₀⟩
  have aux_sym_6142 : t k ≠ 0 := by
    intro h0
    have h := h_step_20580 i₀ hi₀
    rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
    exact h_step_4244 h
  have h_step_12352 : ∑ i ∈ s.erase k, t i = -t k := by
    rw [← Finset.add_sum_erase s t hk] at hs
    linear_combination hs
  have h_step_23729 : (s.erase k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at h_step_12352
    exact aux_sym_6142 (neg_eq_zero.mp h_step_12352.symm)
  obtain ⟨j, hj, h_step_47892⟩ := Finset.exists_max_image (s.erase k) (fun i => v (t i)) h_step_23729
  have hle : v (t k) ≤ v (t j) := by
    have h := v.map_sum_le (s := s.erase k) (f := t) (g := v (t j)) h_step_47892
    rwa [h_step_12352, Valuation.map_neg] at h
  exact ⟨k, hk, j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm,
    le_antisymm hle (h_step_20580 j (Finset.mem_of_mem_erase hj)), aux_sym_6142⟩

variable [Algebra aux_sym_7787 ℂ]

theorem aux_exists_lem_320 (J : Type) [Finite J] : ∃ T : J → ℂ, AlgebraicIndependent aux_sym_7787 T := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis'.{0} aux_sym_7787 ℂ
  have hQ : Cardinal.mk aux_sym_7787 ≤ Cardinal.aleph0 := by
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ aux_sym_7787
  have : Infinite ι := by
    by_contra hι
    have : Finite ι := not_infinite_iff_finite.mp hι
    have hC : Cardinal.mk ℂ ≤ Cardinal.aleph0 := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · have : Algebra.IsAlgebraic aux_sym_7787 ℂ := hx.isEmpty_iff_isAlgebraic.mp hι
        exact (Algebra.IsAlgebraic.cardinalMk_le_max aux_sym_7787 ℂ).trans (max_le hQ le_rfl)
      · have h := hx.lift_cardinalMk_eq_max_lift
        simp only [Cardinal.lift_id] at h
        rw [h]
        exact max_le (max_le hQ Cardinal.mk_le_aleph0) le_rfl
    rw [Cardinal.mk_complex] at hC
    exact absurd hC (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  exact ⟨x ∘ (Infinite.natEmbedding ι ∘ Fin.val ∘ e),
    hx.1.comp _ ((Infinite.natEmbedding ι).injective.comp (Fin.val_injective.comp e.injective))⟩

theorem aux_lem_89 (k : AuxStruct341) (extend : valuationRingHomComplexDef) (s : aux_sym_3292) (n : ℕ) :
    ∃ (w : Valuation ℂ ℝ≥0) (T : Fin n → ℂ), valuationMvpolyComplexDef s w T := by
  obtain ⟨T₀, hT₀⟩ := aux_exists_lem_320 (Fin n)
  let F := adjoin aux_sym_7787 (Set.range T₀)
  let T : Fin n → F := fun i => ⟨T₀ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hT : AlgebraicIndependent aux_sym_7787 T := AlgebraicIndependent.of_comp F.val hT₀
  have htop : adjoin aux_sym_7787 (Set.range T) = ⊤ := by
    apply map_injective F.val
    rw [adjoin_map, ← Set.range_comp]
    ext x
    rw [mem_map]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact y.2
  obtain ⟨v, aux_sym_6589⟩ := k.aux_sym_7485 aux_sym_7787 F n T s.v hT htop
  obtain ⟨w, hw⟩ := extend F (algebraMap F ℂ) v
  refine ⟨w, T₀, fun P => ?_⟩
  have hP : MvPolynomial.aeval T₀ P = algebraMap F ℂ (MvPolynomial.aeval T P) := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  rw [hP, hw, aux_sym_6589]

variable {s : aux_sym_3292} {w : Valuation ℂ ℝ≥0}

theorem of_complex_lem_866 {n : ℕ} {T : Fin n → ℂ} (h : valuationMvpolyComplexDef s w T) {J : Type} (e : J ≃ Fin n) :
    valuationMvpolyComplexDef s w (T ∘ e) := by
  classical
  intro P
  rw [← MvPolynomial.aeval_rename, h, MvPolynomial.support_rename_of_injective e.injective, Finset.sup_image]
  refine Finset.sup_congr rfl fun d _ => ?_
  simp [MvPolynomial.coeff_rename_mapDomain _ e.injective]

variable {J : Type} {T : J → ℂ}

theorem aeval_eq_lem_55 (h : valuationMvpolyComplexDef s w T) (P : MvPolynomial J aux_sym_7787) : ∃ c, w (MvPolynomial.aeval T P) = s.v c := by
  rw [h]
  rcases P.support.eq_empty_or_nonempty with hP | hP
  · exact ⟨0, by simp [hP]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ hP fun d => s.v (P.coeff d)
    exact ⟨_, hd⟩

theorem eq_of_complex_lem_474 (h : valuationMvpolyComplexDef s w T) {x : ℂ} (hx : x ∈ adjoin aux_sym_7787 (Set.range T)) : ∃ c, w x = s.v c := by
  obtain ⟨r, hr, q, hq, rfl⟩ := mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hq
  obtain ⟨a, ha⟩ := aeval_eq_lem_55 h P
  obtain ⟨b, hb⟩ := aeval_eq_lem_55 h Q
  exact ⟨a / b, by rw [map_div₀, map_div₀]; exact congrArg₂ (· / ·) ha hb⟩

theorem eq_of_complex_lem_965 (h : valuationMvpolyComplexDef s w T) {y : ℂ} (hy : auxDef_11208 T y) : ∃ c, w y = s.v c := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  obtain ⟨p, hp0, hpy⟩ := hy
  let t : ℕ → ℂ := fun i => (p.coeff i : ℂ) * y ^ i
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), t i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hpy
    simpa [t, Algebra.smul_def] using hpy
  have aux_sym_8036 : ∃ i ∈ Finset.range (p.natDegree + 1), t i ≠ 0 :=
    ⟨p.natDegree, by simp, mul_ne_zero (by simpa using hp0) (pow_ne_zero _ hy0)⟩
  obtain ⟨i, -, j, -, hij, heq, hti⟩ := ne_zero_of_valuation_nnreal_lem_7 w hsum aux_sym_8036
  have aux_sym_3332 : t j ≠ 0 := by
    rw [← (map_ne_zero w), ← heq, map_ne_zero]
    exact hti
  have hwy : w y ≠ 0 := by rwa [map_ne_zero]
  have key : ∀ i j, i < j → w (t i) = w (t j) → t j ≠ 0 → ∃ c, w y = s.v c := by
    intro i j hlt heq aux_sym_3332
    have h_step_7165 : (p.coeff j : ℂ) ≠ 0 := left_ne_zero_of_mul aux_sym_3332
    obtain ⟨a, ha⟩ := eq_of_complex_lem_474 h (p.coeff i).2
    obtain ⟨b, hb⟩ := eq_of_complex_lem_474 h (p.coeff j).2
    have aux_sym_989 : s.v b ≠ 0 := by rw [← hb, map_ne_zero]; exact h_step_7165
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have e1 : s.v a = s.v b * w y ^ (m + 1) := by
      have h2 : s.v a * w y ^ i = s.v b * w y ^ (m + 1) * w y ^ i := by
        simp only [t, map_mul, map_pow, ha, hb] at heq
        rw [heq]
        ring
      exact mul_right_cancel₀ (pow_ne_zero _ hwy) h2
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) (Nat.pos_of_ne_zero hm)
    refine ⟨r, (pow_left_inj₀ zero_le zero_le hm).mp ?_⟩
    rw [← map_pow s.v, hr, map_div₀, e1, mul_div_cancel_left₀ _ aux_sym_989]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt heq aux_sym_3332
  · exact key j i hlt heq.symm hti

theorem aux_sym_2425 (h : valuationMvpolyComplexDef s w T) : AlgebraicIndependent aux_sym_7787 T := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra aux_sym_8036
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp aux_sym_8036
  have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.mpr hd)
  rw [← h, hP, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hle
  exact hd hle

theorem aux_lem_450 (h : valuationMvpolyComplexDef s w T) (c : aux_sym_7787) : w (algebraMap aux_sym_7787 ℂ c) = s.v c := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  have h1 := h (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h1
  rw [h1]
  simp [MvPolynomial.support_C, hc]

end IntermediateFieldValuationNs46

theorem IntermediateFieldValuationNs46.aux_le_lem_2217 (s : aux_sym_3292) {c : aux_sym_7787} (hc : IsIntegral ℤ c) : s.v c ≤ 1 :=
  (Valuation.integer.integers s.v).mem_of_integral (hc.tower_top (A := s.v.integer))

theorem aux_lem_22062 : AuxStruct341 → valuationRingHomComplexDef → algHomComplexDef_22 := by
  intro k extend _ s J _
  refine ⟨?_, fun w T h => ⟨IntermediateFieldValuationNs46.aux_sym_2425 h, IntermediateFieldValuationNs46.aux_lem_450 h,
    fun c hc => IntermediateFieldValuationNs46.aux_le_lem_2217 s hc, fun y hy => IntermediateFieldValuationNs46.eq_of_complex_lem_965 h hy⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨w, T, hT⟩ := IntermediateFieldValuationNs46.aux_lem_89 k extend s n
  exact ⟨w, T ∘ e, IntermediateFieldValuationNs46.of_complex_lem_866 hT e⟩

end aux_sym_5167.aux_sym_6953.AuxNs108
