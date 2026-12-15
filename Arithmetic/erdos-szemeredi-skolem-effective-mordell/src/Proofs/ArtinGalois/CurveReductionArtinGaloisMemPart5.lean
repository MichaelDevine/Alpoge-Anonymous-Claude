module
public import Proofs.ArtinGalois.CurveReductionPrimeSpectrumCoeff

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

theorem artin_galois_mem_lem_820 {u : K} (hu : η.LinearRecurrenceNs u) {n : ℕ} (hn : η.degree_2 ≤ n)
    (h : ∀ j, j < η.degree_2 → IsPrimeSpectrumCoeffValLePred l (((n.factorial : F)⁻¹) • η.artinGaloisDef_116 (u ^ (j + 1)))) :
    u ∈ η.valPrimeDef l := by
  have hP := artin_galois_eq_zero_lem_814 (η := η) u
  have IsPolyCoeffNatDegLePred6 := coeff_nat_deg_eq_lem_48 (η := η) u
  have key : ∀ j, j ≤ η.degree_2 → aeval η.T ((η.coeffSumDef u).coeff (η.degree_2 - j)) ∈ η.valPrimeDef l := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [Nat.sub_zero, ← IsPolyCoeffNatDegLePred6, hP.coeff_natDegree, map_one]
        exact one_mem _
      obtain ⟨m, hm⟩ : j ∣ n.factorial := Nat.dvd_factorial hj0 (hj.trans hn)
      have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => Nat.factorial_ne_zero n (by simp [hm, h0])
      have h_eq_hyp_8402 : (j : F) ≠ 0 := Nat.cast_ne_zero.2 hj0.ne'
      have h1 : C (m : F) * C ((n.factorial : F)⁻¹) * C (j : F) = 1 := by
        rw [← C_mul, ← C_mul, ← C_1, hm]
        congr 1
        push_cast
        field_simp
      have heq : (η.coeffSumDef u).coeff (η.degree_2 - j) = -(m : F[X]) * ∑ i ∈ Finset.range j,
          (η.coeffSumDef u).coeff (η.degree_2 - i) * ((n.factorial : F)⁻¹ • η.artinGaloisDef_116 (u ^ (j - i))) := by
        simp_rw [mul_smul_comm, ← Finset.smul_sum, hu.coeff_sum_mem_lem_114 hj, smul_eq_C_mul,
          ← C_eq_natCast]
        linear_combination (-(η.coeffSumDef u).coeff (η.degree_2 - j)) * h1
      rw [heq, map_mul, map_neg, map_natCast, map_sum]
      refine mul_mem (neg_mem (natCast_mem _ _)) (sum_mem fun i hi => ?_)
      have hi := Finset.mem_range.1 hi
      rw [map_mul]
      refine mul_mem (ih i hi (by omega)) (val_le_lem_218 ?_)
      have := h (j - i - 1) (by omega)
      rwa [show j - i - 1 + 1 = j - i by omega] at this
  refine coeff_eq_zero_lem_80.2 ⟨η.coeffSumDef u, hP, fun k => ?_, hu.artin_galois_eq_zero_lem_124⟩
  rcases le_or_gt k η.degree_2 with hk | hk
  · have := key (η.degree_2 - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk] at this
    exact artin_galois_eq_lem_7770 this
  · rw [coeff_eq_zero_of_natDegree_lt (IsPolyCoeffNatDegLePred6 ▸ hk)]
    intro i
    simp

theorem artin_galois_mem_of_val_lem_2 {u : K} (hu : u ∈ η.valPrimeDef l) {c : F} (hc0 : c ≠ 0) (hc : l.valuation F c ≤ 1)
    {n : ℕ} (hn : η.degree_2 ≤ n)
    (h : ∀ j, j < η.degree_2 → IsPrimeSpectrumCoeffValLePred l (((n.factorial : F) * c ^ n)⁻¹ • η.artinGaloisDef_116 (u ^ (j + 1)))) :
    c⁻¹ • u ∈ η.valPrimeDef l := by
  have hu' := artin_galois_eq_lem_2256 hu
  refine artin_galois_mem_lem_820 (IsIntegral.smul c⁻¹ hu') hn fun j hj => ?_
  rw [_root_.smul_pow, artin_galois_eq_lem_860 (hu'.pow _)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n by omega)
  have hf : ((j + 1 + k).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have heq : ((j + 1 + k).factorial : F)⁻¹ • (c⁻¹ ^ (j + 1) • η.artinGaloisDef_116 (u ^ (j + 1))) =
      c ^ k • ((((j + 1 + k).factorial : F) * c ^ (j + 1 + k))⁻¹ • η.artinGaloisDef_116 (u ^ (j + 1))) := by
    rw [smul_smul, smul_smul]
    congr 1
    rw [pow_add c (j + 1) k, inv_pow]
    field_simp
  rw [heq]
  refine artin_galois_eq_lem_7770 (η := η) ?_
  rw [map_smul]
  exact artin_galois_mem_of_val_lem_32 (by rw [map_pow]; exact pow_le_one' hc _) (val_le_lem_218 (h j hj))

end Frame

end Arithmetic2.CurveReduction
