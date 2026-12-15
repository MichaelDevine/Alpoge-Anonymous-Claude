module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNs144
import Proofs.CombinatoricsGraph.CorollariesCoeffAbsLe
import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def IsCoreArithmeticLePred488 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H

theorem core_arithmetic_le_lem_3170 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') : IsCoreArithmeticLePred488 e H ≤ IsCoreArithmeticLePred488 e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) hH

theorem core_arithmetic_eq_lem_3528 : Primrec₂ IsCoreArithmeticLePred488 := by
  have deriv_coeff_nat_deg_le_lem_6 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (deriv_coeff_nat_deg_le_lem_6.comp (Primrec.const 2) Primrec.fst)
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))) Primrec.snd

private theorem mvpoly_poly_eq_lem_30 (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (b : ℤ), b ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C (b : ℚ) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b,
    nonZeroDivisors.ne_zero hb, ?_⟩
  rw [← algebraMap_int_eq, h, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]

theorem poly_ne_zero_lem_16 {f g : ℚ[X]} {e H : ℕ} (core_arithmetic_eq_zero_lem_46 : f ≠ 0) (hf : AbelianHeightsNs242 f e H) (hgf : g ∣ f) :
    ∃ c : ℚ, c ≠ 0 ∧ AbelianHeightsNs144 (Polynomial.C c * g) e (IsCoreArithmeticLePred488 e H) := by
  obtain ⟨m, hm0, -, h_deg_hyp_10, matrix_eq_lem_588⟩ := hf
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  obtain ⟨F, hF⟩ : C (m : ℚ) * f ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := matrix_eq_lem_588 n
    exact ⟨z, hz⟩
  replace hF : F.map (Int.castRingHom ℚ) = C (m : ℚ) * f := hF
  have hFc : ∀ i, |F.coeff i| ≤ (H : ℤ) := fun i => by
    obtain ⟨z, hz, deriv_card_coeff_prop_lem⟩ := matrix_eq_lem_588 i
    have h : (F.coeff i : ℚ) = z := by rw [deriv_card_coeff_prop_lem, ← hF, coeff_map, eq_intCast]
    rwa [Int.cast_inj.1 h]
  have hfe : f.natDegree ≤ e := by rwa [natDegree_C_mul hm] at h_deg_hyp_10
  have h_le_hyp_9360 : F.natDegree ≤ e := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) F, hF]
    exact h_deg_hyp_10
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hF
    exact hF.elim hm core_arithmetic_eq_zero_lem_46
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact core_arithmetic_eq_zero_lem_46 (zero_dvd_iff.1 hgf)
  obtain ⟨P, b, hb, hP⟩ := mvpoly_poly_eq_lem_30 g
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero, Int.cast_eq_zero] at hP
    exact hP.elim hb hg0
  set A := P.primPart
  have hcont : (P.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hP0)
  have h_step_hyp_15192 : P.map (Int.castRingHom ℚ) = C (P.content : ℚ) * A.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart P]
    simp [A]
  set c : ℚ := (P.content : ℚ)⁻¹ * b
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hcont) (Int.cast_ne_zero.mpr hb)
  have h_step_hyp_34548 : A.map (Int.castRingHom ℚ) = C c * g := by
    rw [C_mul, mul_assoc, ← hP, h_step_hyp_15192, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hcont, C_1, one_mul]
  have hdvd : A.map (Int.castRingHom ℚ) ∣ F.map (Int.castRingHom ℚ) := by
    rw [h_step_hyp_34548, hF]
    exact (isUnit_C.2 hc.isUnit).mul_left_dvd.2 (hgf.trans (dvd_mul_left _ _))
  obtain ⟨B, hB⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast A F (isPrimitive_primPart P)).mpr hdvd
  refine ⟨c, hc, show _ ∧ _ from ⟨?_, fun i => ⟨A.coeff i, ?_, ?_⟩⟩⟩
  · rw [natDegree_C_mul hc]
    exact (natDegree_le_of_dvd hgf core_arithmetic_eq_zero_lem_46).trans hfe
  · exact coeff_abs_le_of_nat_deg_lem_12 hF0 hB.symm h_le_hyp_9360 hFc i
  · rw [← h_step_hyp_34548, coeff_map, eq_intCast]

end Corollaries
