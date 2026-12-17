module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation28

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

theorem aux_mem_lem_1625 {u : K} (hu : η.AuxNs19 u) {n : ℕ} (hn : η.aux_sym_327 ≤ n)
    (h : ∀ j, j < η.aux_sym_327 → polyCoeffDef_8 l (((n.factorial : F)⁻¹) • η.polyTraceDef (u ^ (j + 1)))) :
    u ∈ η.aux_decl_438 l := by
  have hP := poly_lem_139 (η := η) u
  have aux_sym_8921 := poly_eq_lem_191 (η := η) u
  have key : ∀ j, j ≤ η.aux_sym_327 → aeval η.T ((η.polyFinsetCoeffDef u).coeff (η.aux_sym_327 - j)) ∈ η.aux_decl_438 l := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [Nat.sub_zero, ← aux_sym_8921, hP.coeff_natDegree, map_one]
        exact one_mem _
      obtain ⟨m, hm⟩ : j ∣ n.factorial := Nat.dvd_factorial hj0 (hj.trans hn)
      have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => Nat.factorial_ne_zero n (by simp [hm, h0])
      have h_step_48126 : (j : F) ≠ 0 := Nat.cast_ne_zero.2 hj0.ne'
      have h1 : C (m : F) * C ((n.factorial : F)⁻¹) * C (j : F) = 1 := by
        rw [← C_mul, ← C_mul, ← C_1, hm]
        congr 1
        push_cast
        field_simp
      have heq : (η.polyFinsetCoeffDef u).coeff (η.aux_sym_327 - j) = -(m : F[X]) * ∑ i ∈ Finset.range j,
          (η.polyFinsetCoeffDef u).coeff (η.aux_sym_327 - i) * ((n.factorial : F)⁻¹ • η.polyTraceDef (u ^ (j - i))) := by
        simp_rw [mul_smul_comm, ← Finset.smul_sum, hu.poly_finset_mem_lem_10 hj, smul_eq_C_mul,
          ← C_eq_natCast]
        linear_combination (-(η.polyFinsetCoeffDef u).coeff (η.aux_sym_327 - j)) * h1
      rw [heq, map_mul, map_neg, map_natCast, map_sum]
      refine mul_mem (neg_mem (natCast_mem _ _)) (sum_mem fun i hi => ?_)
      have hi := Finset.mem_range.1 hi
      rw [map_mul]
      refine mul_mem (ih i hi (by omega)) (aeval_mem_of_poly_lem_13 ?_)
      have := h (j - i - 1) (by omega)
      rwa [show j - i - 1 + 1 = j - i by omega] at this
  refine poly_coeff_iff_lem_4.2 ⟨η.polyFinsetCoeffDef u, hP, fun k => ?_, hu.aux_eq_zero_lem_331⟩
  rcases le_or_gt k η.aux_sym_327 with hk | hk
  · have := key (η.aux_sym_327 - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk] at this
    exact of_poly_aeval_lem_17 this
  · rw [coeff_eq_zero_of_natDegree_lt (aux_sym_8921 ▸ hk)]
    intro i
    simp

theorem aux_mem_lem_164 {u : K} (hu : u ∈ η.aux_decl_438 l) {c : F} (hc0 : c ≠ 0) (hc : l.valuation F c ≤ 1)
    {n : ℕ} (hn : η.aux_sym_327 ≤ n)
    (h : ∀ j, j < η.aux_sym_327 → polyCoeffDef_8 l (((n.factorial : F) * c ^ n)⁻¹ • η.polyTraceDef (u ^ (j + 1)))) :
    c⁻¹ • u ∈ η.aux_decl_438 l := by
  have hu' := aux_lem_7314 hu
  refine aux_mem_lem_1625 (IsIntegral.smul c⁻¹ hu') hn fun j hj => ?_
  rw [_root_.smul_pow, aux_eq_lem_1512 (hu'.pow _)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n by omega)
  have hf : ((j + 1 + k).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have heq : ((j + 1 + k).factorial : F)⁻¹ • (c⁻¹ ^ (j + 1) • η.polyTraceDef (u ^ (j + 1))) =
      c ^ k • ((((j + 1 + k).factorial : F) * c ^ (j + 1 + k))⁻¹ • η.polyTraceDef (u ^ (j + 1))) := by
    rw [smul_smul, smul_smul]
    congr 1
    rw [pow_add c (j + 1) k, inv_pow]
    field_simp
  rw [heq]
  refine of_poly_aeval_lem_17 (η := η) ?_
  rw [map_smul]
  exact aux_mem_lem_1726 (by rw [map_pow]; exact pow_le_one' hc _) (aeval_mem_of_poly_lem_13 (h j hj))

end Frame

end aux_sym_5167.aux_sym_3096
