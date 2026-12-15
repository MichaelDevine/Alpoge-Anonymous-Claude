module
public import Proofs.ArtinGalois.ArtinGaloisNs2776NatDegLe

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs2776
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem ArtinGaloisNs1074.artin_galois_prop_of_sum_lem_54 {t : K} {ω ω' : ι → K} (artin_galois_exists_of_submodule_matrix_lem : ArtinGaloisNs1074 k t ω)
    (h_step_hyp_25444 : MatrixLinearNs1742 k t ω')
    (hle : ∑ l, IsMatrixLinearExistsPred462 k t (ω' l) ≤ ∑ l, IsMatrixLinearExistsPred462 k t (ω l)) : ArtinGaloisNs1074 k t ω' :=
  ⟨h_step_hyp_25444, fun h_step_hyp_22558 h'' => hle.trans (artin_galois_exists_of_submodule_matrix_lem.2 h_step_hyp_22558 h'')⟩

theorem artin_galois_eq_lem_3562
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t w : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hw : IsIntegral (Algebra.adjoin k {t}) w) (h0 : IsMatrixLinearExistsPred462 k t w = 0) :
    ∃ a : k, algebraMap k K a = w := by
  have hB := matrix_linear_prop_lem_2246 (matrix_linear_ne_zero_lem_824 ht) hw
  rw [h0, pow_zero, mul_one] at hB
  exact hK w (artin_galois_prop_lem_1152 ht hw hB)

theorem artin_galois_eq_of_finrank_card_lem
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (artin_galois_exists_of_submodule_matrix_lem : ArtinGaloisNs1074 k t ω)
    (i0 : ι) : ∃ ω' : ι → K, ArtinGaloisNs1074 k t ω' ∧ ω' i0 = 1 := by
  classical
  obtain ⟨c, hc⟩ := artin_galois_exists_of_submodule_matrix_lem.1.matrix_linear_eq_zero_of_matrix_sum_lem 1 isIntegral_one
  obtain ⟨convexMeasureDef_642, h_ne_zero_hyp_608⟩ : ∃ convexMeasureDef_642, c convexMeasureDef_642 ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    simp [core_arithmetic_eq_lem_7230] at hc
  have IsPolyCoeffNatDegLePred6 := artin_galois_exists_of_submodule_matrix_lem.nat_deg_le_of_finrank_card_lem hK ht hcard c (D := 0) (by simpa [← hc] using isIntegral_one)
    convexMeasureDef_642 h_ne_zero_hyp_608
  obtain ⟨a, ha⟩ := artin_galois_eq_lem_3562 hK ht (artin_galois_exists_of_submodule_matrix_lem.1.integral convexMeasureDef_642)
    (by omega)
  have hli := artin_galois_exists_of_submodule_matrix_lem.1.nat_deg_eq_of_lin_indep_deriv_lem hcard
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hli.ne_zero convexMeasureDef_642 (by rw [← ha, map_zero])
  have h_det_eq_hyp_6 : MatrixLinearNs1742 k t (Function.update ω convexMeasureDef_642 1) := by
    convert artin_galois_exists_of_submodule_matrix_lem.1.matrix_linear_eq_of_mvpoly_poly_lem_10 convexMeasureDef_642 (inv_ne_zero ha0) 0 using 2
    simp only [← ha, Pi.zero_apply, map_zero, zero_mul, sum_const_zero, add_zero, map_inv₀]
    exact (inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap k K).injective).2 ha0)).symm
  have h_eventually_hyp_196 : ArtinGaloisNs1074 k t (Function.update ω convexMeasureDef_642 1) := by
    refine artin_galois_exists_of_submodule_matrix_lem.core_arithmetic_le_lem_78 h_det_eq_hyp_6 fun l => ?_
    rcases eq_or_ne l convexMeasureDef_642 with rfl | hl
    · rw [Function.update_self, matrix_linear_eq_zero_lem_784]
      exact Nat.zero_le _
    · rw [Function.update_of_ne hl]
  refine ⟨Function.update ω convexMeasureDef_642 1 ∘ Equiv.swap i0 convexMeasureDef_642,
    h_eventually_hyp_196.artin_galois_prop_of_sum_lem_54 (h_det_eq_hyp_6.artin_galois_eq_lem_134 _) ?_, by simp⟩
  exact le_of_eq (Equiv.sum_comp (Equiv.swap i0 convexMeasureDef_642)
    fun l => IsMatrixLinearExistsPred462 k t (Function.update ω convexMeasureDef_642 1 l))

theorem artin_galois_eq_zero_lem_48 [CharZero k] {t : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] {ω : ι → K} (artin_galois_exists_of_submodule_matrix_lem : ArtinGaloisNs1074 k t ω) (i0 : ι)
    (h1 : ω i0 = 1) : ∃ ω' : ι → K, ArtinGaloisNs1074 k t ω' ∧ ω' i0 = 1 ∧
      ∀ l, l ≠ i0 → Algebra.trace k⟮t⟯ K (ω' l) = 0 := by
  classical
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 ht
  have hp : ∀ l, ∃ p : k[X], ((Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) = aeval t p :=
    fun l => nat_deg_eq_zero_lem_2 ht k⟮t⟯ rfl (artin_galois_exists_of_submodule_matrix_lem.1.integral l)
  choose p hp using hp
  have IsPolyCoeffNatDegLePred6 : ∀ l, (p l).natDegree ≤ IsMatrixLinearExistsPred462 k t (ω l) := by
    intro l
    have hB := matrix_linear_prop_lem_2246 matrix_linear_exists_lem_1318 (artin_galois_exists_of_submodule_matrix_lem.1.integral l)
    obtain ⟨q, hq⟩ := nat_deg_eq_zero_lem_2 (submodule_ne_zero_lem_2 ht) k⟮t⟯ (artin_galois_eq_lem_3652 t).symm hB
    have hmem : t⁻¹ ^ IsMatrixLinearExistsPred462 k t (ω l) ∈ k⟮t⟯ :=
      pow_mem (inv_mem (mem_adjoin_simple_self k t)) _
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ω l * t⁻¹ ^ IsMatrixLinearExistsPred462 k t (ω l) =
        (⟨t⁻¹ ^ IsMatrixLinearExistsPred462 k t (ω l), hmem⟩ : k⟮t⟯) • ω l := by
      rw [finrank_lin_indep_card_eq_lem, mul_comm]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, LinearMap.map_smul, smul_eq_mul, MulMemClass.coe_mul, hp l] at hq
    apply nat_deg_le_lem_54 ht (q := q)
    rw [← hq, mul_comm _ (aeval t (p l)), mul_assoc, ← mul_pow, inv_mul_cancel₀ matrix_linear_exists_lem_1318, one_pow,
      mul_one]
  have core_arithmetic_le_lem_1142 : (finrank k⟮t⟯ K : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  let r : ι → k[X] := fun l => if l = i0 then 0 else -(C ((finrank k⟮t⟯ K : k)⁻¹) * p l)
  have hr0 : r i0 = 0 := by simp [r]
  have h_step_hyp_25444 := artin_galois_exists_of_submodule_matrix_lem.1.wittSubspaceDef_454 i0 r hr0
  have h_eventually_hyp_196 := artin_galois_exists_of_submodule_matrix_lem.core_arithmetic_le_lem_78 h_step_hyp_25444 fun l => by
    apply matrix_linear_le_lem_1498
    rw [add_mul]
    refine (matrix_linear_prop_lem_2246 matrix_linear_exists_lem_1318 (artin_galois_exists_of_submodule_matrix_lem.1.integral l)).add ?_
    refine matrix_linear_prop_of_nat_deg_lem_4 matrix_linear_exists_lem_1318 (artin_galois_exists_of_submodule_matrix_lem.1.integral i0) ?_
    rw [h1, matrix_linear_eq_zero_lem_784, add_zero]
    by_cases hl : l = i0
    · simp [r, hl]
    · simp only [r, hl, ↓reduceIte, natDegree_neg]
      exact (natDegree_C_mul_le _ _).trans (IsPolyCoeffNatDegLePred6 l)
  refine ⟨_, h_eventually_hyp_196, by simp [hr0, h1], fun l hl => ?_⟩
  apply Subtype.ext
  have hρ : aeval t (r l) * ω i0 =
      algebraMap k⟮t⟯ K ⟨aeval t (r l), matrix_linear_mem_lem_2250 t _⟩ := by
    rw [h1, mul_one]
    rfl
  rw [hρ, map_add, Algebra.trace_algebraMap, AddMemClass.coe_add, hp l]
  have h_ne_zero_hyp_1976 : (finrank k⟮t⟯ K : K) ≠ 0 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [hl, ↓reduceIte, aeval_neg, map_mul, aeval_C, map_inv₀, map_natCast,
    SetLike.mk_smul_of_tower_mk, smul_neg, nsmul_eq_mul, ZeroMemClass.coe_zero, r]
  rw [← mul_assoc, mul_inv_cancel₀ h_ne_zero_hyp_1976, one_mul, add_neg_cancel]

theorem ArtinGaloisNs1074.artin_galois_lt_of_finrank_card_lem
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (artin_galois_exists_of_submodule_matrix_lem : ArtinGaloisNs1074 k t ω)
    {i0 : ι} (h1 : ω i0 = 1) {l : ι} (hl : l ≠ i0) : 0 < IsMatrixLinearExistsPred462 k t (ω l) := by
  classical
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨a, ha⟩ := artin_galois_eq_lem_3562 hK ht (artin_galois_exists_of_submodule_matrix_lem.1.integral l) h0
  have hli := artin_galois_exists_of_submodule_matrix_lem.1.nat_deg_eq_of_lin_indep_deriv_lem hcard
  have key := Fintype.linearIndependent_iff.1 hli
    (Pi.single l 1 - Pi.single i0 (algebraMap k k⟮t⟯ a)) ?_ l
  · simp [hl] at key
  · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, ← ha, Algebra.smul_def, mul_one, sub_eq_zero]
    rfl

theorem ArtinGaloisNs1074.sum_eq_of_finrank_card_lem_2
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (artin_galois_exists_of_submodule_matrix_lem : ArtinGaloisNs1074 k t ω)
    {f : K} (hf : IsIntegral (Algebra.adjoin k {t⁻¹}) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ IsMatrixLinearExistsPred462 k t (ω l)) := by
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 ht
  obtain ⟨N, hN⟩ : ∃ N, IsIntegral (Algebra.adjoin k {t}) (f * t ^ N) := by
    have h := artin_galois_prop_lem_2876 (inv_ne_zero matrix_linear_exists_lem_1318) hf
    rwa [inv_inv] at h
  obtain ⟨c, hc⟩ := artin_galois_exists_of_submodule_matrix_lem.1.matrix_linear_eq_zero_of_matrix_sum_lem _ hN
  have hfe : (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ N = f := by
    rw [← hc, mul_assoc, ← mul_pow, mul_inv_cancel₀ matrix_linear_exists_lem_1318, one_pow, mul_one]
  have IsPolyCoeffNatDegLePred6 := artin_galois_exists_of_submodule_matrix_lem.nat_deg_le_of_finrank_card_lem hK ht hcard c (D := N) (by rw [hfe]; exact hf)
  refine ⟨fun l => reflect (N - IsMatrixLinearExistsPred462 k t (ω l)) (c l), ?_⟩
  rw [← hfe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases polynomial_rings_eq_lem_148 : c l = 0
  · simp [polynomial_rings_eq_lem_148]
  have hl := IsPolyCoeffNatDegLePred6 l polynomial_rings_eq_lem_148
  rw [← artin_galois_eq_of_nat_deg_lem_28 matrix_linear_exists_lem_1318 (show (c l).natDegree ≤ N - IsMatrixLinearExistsPred462 k t (ω l) by omega)]
  obtain ⟨E, hE⟩ : ∃ E, N = E + IsMatrixLinearExistsPred462 k t (ω l) := ⟨N - IsMatrixLinearExistsPred462 k t (ω l), by omega⟩
  rw [hE, Nat.add_sub_cancel, pow_add]
  field_simp
  rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ matrix_linear_exists_lem_1318, one_pow, mul_one]

end Corollaries.Curves.ArtinGaloisNs2776
