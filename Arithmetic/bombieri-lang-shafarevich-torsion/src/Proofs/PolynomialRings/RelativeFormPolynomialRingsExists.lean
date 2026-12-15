module

public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open Arithmetic2.AbelianHeights.Dual IntermediateField
open scoped NNReal

namespace PolynomialRingsNs1574

theorem polynomial_rings_exists_of_sum_lem_6 {K : Type} [Field K] (v : Valuation K ℝ≥0) {ι : Type} {s : Finset ι} {t : ι → K}
    (hs : ∑ i ∈ s, t i = 0) (coeff_ne_zero_of_val_lem : ∃ i ∈ s, t i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (t i) = v (t j) ∧ t i ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀, h_step_hyp_4836⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨k, hk, h_step_hyp_23264⟩ := Finset.exists_max_image s (fun i => v (t i)) ⟨i₀, hi₀⟩
  have core_arithmetic_exists_lem_758 : t k ≠ 0 := by
    intro h0
    have h := h_step_hyp_23264 i₀ hi₀
    rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
    exact h_step_hyp_4836 h
  have h_prod_mem_hyp_4 : ∑ i ∈ s.erase k, t i = -t k := by
    rw [← Finset.add_sum_erase s t hk] at hs
    linear_combination hs
  have h_eq_hyp_4180 : (s.erase k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at h_prod_mem_hyp_4
    exact core_arithmetic_exists_lem_758 (neg_eq_zero.mp h_prod_mem_hyp_4.symm)
  obtain ⟨j, hj, h_step_hyp_54116⟩ := Finset.exists_max_image (s.erase k) (fun i => v (t i)) h_eq_hyp_4180
  have hle : v (t k) ≤ v (t j) := by
    have h := v.map_sum_le (s := s.erase k) (f := t) (g := v (t j)) h_step_hyp_54116
    rwa [h_prod_mem_hyp_4, Valuation.map_neg] at h
  exact ⟨k, hk, j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm,
    le_antisymm hle (h_step_hyp_23264 j (Finset.mem_of_mem_erase hj)), core_arithmetic_exists_lem_758⟩

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem polynomial_rings_prop_lem_1144 (J : Type) [Finite J] : ∃ T : J → ℂ, AlgebraicIndependent ArtinGaloisStruct462 T := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis'.{0} ArtinGaloisStruct462 ℂ
  have hQ : Cardinal.mk ArtinGaloisStruct462 ≤ Cardinal.aleph0 := by
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ ArtinGaloisStruct462
  have : Infinite ι := by
    by_contra hι
    have : Finite ι := not_infinite_iff_finite.mp hι
    have hC : Cardinal.mk ℂ ≤ Cardinal.aleph0 := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · have : Algebra.IsAlgebraic ArtinGaloisStruct462 ℂ := hx.isEmpty_iff_isAlgebraic.mp hι
        exact (Algebra.IsAlgebraic.cardinalMk_le_max ArtinGaloisStruct462 ℂ).trans (max_le hQ le_rfl)
      · have h := hx.lift_cardinalMk_eq_max_lift
        simp only [Cardinal.lift_id] at h
        rw [h]
        exact max_le (max_le hQ Cardinal.mk_le_aleph0) le_rfl
    rw [Cardinal.mk_complex] at hC
    exact absurd hC (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  exact ⟨x ∘ (Infinite.natEmbedding ι ∘ Fin.val ∘ e),
    hx.1.comp _ ((Infinite.natEmbedding ι).injective.comp (Fin.val_injective.comp e.injective))⟩

theorem polynomial_rings_exists_lem_2 (k : CoreArithmeticStruct526) (extend : ArtinGaloisStruct112) (s : ArtinGaloisDefsNs6) (n : ℕ) :
    ∃ (w : Valuation ℂ ℝ≥0) (T : Fin n → ℂ), IsMvpolyPolySuppEqPred s w T := by
  obtain ⟨T₀, hT₀⟩ := polynomial_rings_prop_lem_1144 (Fin n)
  let F := adjoin ArtinGaloisStruct462 (Set.range T₀)
  let T : Fin n → F := fun i => ⟨T₀ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hT : AlgebraicIndependent ArtinGaloisStruct462 T := AlgebraicIndependent.of_comp F.val hT₀
  have htop : adjoin ArtinGaloisStruct462 (Set.range T) = ⊤ := by
    apply map_injective F.val
    rw [adjoin_map, ← Set.range_comp]
    ext x
    rw [mem_map]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact y.2
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := k.core_arithmetic_eq_lem_17382 ArtinGaloisStruct462 F n T s.v hT htop
  obtain ⟨w, hw⟩ := extend F (algebraMap F ℂ) v
  refine ⟨w, T₀, fun P => ?_⟩
  have hP : MvPolynomial.aeval T₀ P = algebraMap F ℂ (MvPolynomial.aeval T P) := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  rw [hP, hw, core_arithmetic_eq_lem_15176]

variable {s : ArtinGaloisDefsNs6} {w : Valuation ℂ ℝ≥0}

theorem polynomial_rings_prop_lem_1818 {n : ℕ} {T : Fin n → ℂ} (h : IsMvpolyPolySuppEqPred s w T) {J : Type} (e : J ≃ Fin n) :
    IsMvpolyPolySuppEqPred s w (T ∘ e) := by
  classical
  intro P
  rw [← MvPolynomial.aeval_rename, h, MvPolynomial.support_rename_of_injective e.injective, Finset.sup_image]
  refine Finset.sup_congr rfl fun d _ => ?_
  simp [MvPolynomial.coeff_rename_mapDomain _ e.injective]

variable {J : Type} {T : J → ℂ}

theorem mvpoly_poly_supp_exists_lem_4 (h : IsMvpolyPolySuppEqPred s w T) (P : MvPolynomial J ArtinGaloisStruct462) : ∃ c, w (MvPolynomial.aeval T P) = s.v c := by
  rw [h]
  rcases P.support.eq_empty_or_nonempty with hP | hP
  · exact ⟨0, by simp [hP]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ hP fun d => s.v (P.coeff d)
    exact ⟨_, hd⟩

theorem polynomial_rings_exists_lem_366 (h : IsMvpolyPolySuppEqPred s w T) {x : ℂ} (hx : x ∈ adjoin ArtinGaloisStruct462 (Set.range T)) : ∃ c, w x = s.v c := by
  obtain ⟨r, hr, q, hq, rfl⟩ := mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hq
  obtain ⟨a, ha⟩ := mvpoly_poly_supp_exists_lem_4 h P
  obtain ⟨b, hb⟩ := mvpoly_poly_supp_exists_lem_4 h Q
  exact ⟨a / b, by rw [map_div₀, map_div₀]; exact congrArg₂ (· / ·) ha hb⟩

theorem polynomial_rings_exists_lem_724 (h : IsMvpolyPolySuppEqPred s w T) {y : ℂ} (hy : IsMvpolyPolyExistsPred264 T y) : ∃ c, w y = s.v c := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  obtain ⟨p, hp0, hpy⟩ := hy
  let t : ℕ → ℂ := fun i => (p.coeff i : ℂ) * y ^ i
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), t i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hpy
    simpa [t, Algebra.smul_def] using hpy
  have coeff_ne_zero_of_val_lem : ∃ i ∈ Finset.range (p.natDegree + 1), t i ≠ 0 :=
    ⟨p.natDegree, by simp, mul_ne_zero (by simpa using hp0) (pow_ne_zero _ hy0)⟩
  obtain ⟨i, -, j, -, hij, heq, hti⟩ := polynomial_rings_exists_of_sum_lem_6 w hsum coeff_ne_zero_of_val_lem
  have matrix_linear_eq_lem_4026 : t j ≠ 0 := by
    rw [← (map_ne_zero w), ← heq, map_ne_zero]
    exact hti
  have hwy : w y ≠ 0 := by rwa [map_ne_zero]
  have key : ∀ i j, i < j → w (t i) = w (t j) → t j ≠ 0 → ∃ c, w y = s.v c := by
    intro i j hlt heq matrix_linear_eq_lem_4026
    have h_coeff_ne_zero_hyp_6 : (p.coeff j : ℂ) ≠ 0 := left_ne_zero_of_mul matrix_linear_eq_lem_4026
    obtain ⟨a, ha⟩ := polynomial_rings_exists_lem_366 h (p.coeff i).2
    obtain ⟨b, hb⟩ := polynomial_rings_exists_lem_366 h (p.coeff j).2
    have polynomial_rings_eq_lem_496 : s.v b ≠ 0 := by rw [← hb, map_ne_zero]; exact h_coeff_ne_zero_hyp_6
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
    rw [← map_pow s.v, hr, map_div₀, e1, mul_div_cancel_left₀ _ polynomial_rings_eq_lem_496]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt heq matrix_linear_eq_lem_4026
  · exact key j i hlt heq.symm hti

theorem polynomial_rings_eq_lem_1436 (h : IsMvpolyPolySuppEqPred s w T) : AlgebraicIndependent ArtinGaloisStruct462 T := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp coeff_ne_zero_of_val_lem
  have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.mpr hd)
  rw [← h, hP, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hle
  exact hd hle

theorem polynomial_rings_eq_zero_lem_12 (h : IsMvpolyPolySuppEqPred s w T) (c : ArtinGaloisStruct462) : w (algebraMap ArtinGaloisStruct462 ℂ c) = s.v c := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  have h1 := h (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h1
  rw [h1]
  simp [MvPolynomial.support_C, hc]

end PolynomialRingsNs1574

theorem PolynomialRingsNs1574.polynomial_rings_le_lem_408 (s : ArtinGaloisDefsNs6) {c : ArtinGaloisStruct462} (hc : IsIntegral ℤ c) : s.v c ≤ 1 :=
  (Valuation.integer.integers s.v).mem_of_integral (hc.tower_top (A := s.v.integer))

theorem polynomial_rings_eq_lem_4898 : CoreArithmeticStruct526 → ArtinGaloisStruct112 → IsArtinGaloisExistsPred558 := by
  intro k extend _ s J _
  refine ⟨?_, fun w T h => ⟨PolynomialRingsNs1574.polynomial_rings_eq_lem_1436 h, PolynomialRingsNs1574.polynomial_rings_eq_zero_lem_12 h,
    fun c hc => PolynomialRingsNs1574.polynomial_rings_le_lem_408 s hc, fun y hy => PolynomialRingsNs1574.polynomial_rings_exists_lem_724 h hy⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨w, T, hT⟩ := PolynomialRingsNs1574.polynomial_rings_exists_lem_2 k extend s n
  exact ⟨w, T ∘ e, PolynomialRingsNs1574.polynomial_rings_prop_lem_1818 hT e⟩

end Arithmetic2.AbelianHeights.RelativeForm
