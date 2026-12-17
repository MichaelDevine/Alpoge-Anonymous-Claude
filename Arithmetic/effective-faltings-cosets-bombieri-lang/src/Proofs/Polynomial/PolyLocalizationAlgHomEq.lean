module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial

namespace AuxNs46

theorem coeff_eq_lem_195 (G : aux_sym_3199) (n : ℕ) : (aux_decl_278 G).coeff n = derivative (G.coeff n) := by
  unfold aux_decl_278
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, derivative_zero]

theorem aux_eq_lem_13450 (a b : aux_sym_3199) : aux_decl_278 (a * b) = aux_decl_278 a * b + a * aux_decl_278 b := by
  ext1 n
  simp only [coeff_eq_lem_195, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem aux_lem_17861 {G H : aux_sym_3199} (hG : auxDef_101 G) (hH : H * H ∣ G) : IsUnit H := by
  obtain ⟨p, q, r, h⟩ := hG
  obtain ⟨M, rfl⟩ := hH
  refine isUnit_of_dvd_one ?_
  rw [← h, aux_eq_lem_13450, aux_eq_lem_13450, derivative_mul, derivative_mul]
  exact ⟨p * (aux_decl_278 H * M + aux_decl_278 H * M + H * aux_decl_278 M) + q * (derivative H * M + derivative H * M +
    H * derivative M) + r * H * M, by ring⟩

theorem of_poly_lem_182 {G : aux_sym_3199} (hm : G.Monic) (hG : auxDef_101 G) :
    Squarefree (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))) := by
  intro h hh
  have h0 : h ≠ 0 := by
    rintro rfl
    exact (hm.map _).ne_zero (zero_dvd_iff.1 (by simpa using hh))
  apply isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := ℚ[X]) h0
  set H := (IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) h).primPart
  have h_step_34179 : H.map (algebraMap ℚ[X] (FractionRing ℚ[X])) ∣ h := by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) h
    have hu : IsUnit (C (algebraMap ℚ[X] (FractionRing ℚ[X]) b)) :=
      isUnit_C.2 (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] _)).2
        (nonZeroDivisors.ne_zero hb)))
    rw [← hu.dvd_mul_left, ← smul_eq_C_mul, algebraMap_smul, ← e,
      (IsLocalization.integerNormalization _ h).eq_C_content_mul_primPart, Polynomial.map_mul]
    exact dvd_mul_left _ _
  apply aux_lem_17861 hG
  refine ((isPrimitive_primPart _).mul
    (isPrimitive_primPart _)).dvd_of_fraction_map_dvd_fraction_map (K := FractionRing ℚ[X]) ?_
  rw [Polynomial.map_mul]
  exact (mul_dvd_mul h_step_34179 h_step_34179).trans hh

end AuxNs46

theorem aux_decl_326 : AuxNs46 := by
  intro G hm hG
  have : CharZero (FractionRing ℚ[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  obtain ⟨a, b, e⟩ := PerfectField.separable_iff_squarefree.2 (AuxNs46.of_poly_lem_182 hm hG)
  obtain ⟨s, hs, aux_sym_10896⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) a
  obtain ⟨t, ht, aux_sym_8738⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) b
  refine ⟨s * t, C t * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) a,
    C s * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) b,
    mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht), ?_⟩
  apply map_injective _ (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [derivative_map] at e
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, aux_sym_10896, aux_sym_8738, map_mul]
  rw [← algebraMap_smul (FractionRing ℚ[X]) s a, ← algebraMap_smul (FractionRing ℚ[X]) t b,
    smul_eq_C_mul, smul_eq_C_mul]
  linear_combination (C (algebraMap ℚ[X] (FractionRing ℚ[X]) s) *
    C (algebraMap ℚ[X] (FractionRing ℚ[X]) t)) * e

end aux_sym_5167.AuxNs288.AuxNs2543
