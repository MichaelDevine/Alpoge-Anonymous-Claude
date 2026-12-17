module
public import Proofs.NumberField.NumberFieldValuationPoly14
import Proofs.Polynomial.PolyComplexNormLe9
import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def auxDef_13592 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H

theorem aux_le_lem_4861 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') : auxDef_13592 e H ≤ auxDef_13592 e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) hH

theorem computable_lem_118 : Primrec₂ auxDef_13592 := by
  have aux_sym_5406 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (aux_sym_5406.comp (Primrec.const 2) Primrec.fst)
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))) Primrec.snd

private theorem aux_lem_655 (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (b : ℤ), b ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C (b : ℚ) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b,
    nonZeroDivisors.ne_zero hb, ?_⟩
  rw [← algebraMap_int_eq, h, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]

theorem poly_ne_zero_lem_16 {f g : ℚ[X]} {e H : ℕ} (aux_sym_706 : f ≠ 0) (hf : AuxNs2898 f e H) (hgf : g ∣ f) :
    ∃ c : ℚ, c ≠ 0 ∧ AuxNs1823 (Polynomial.C c * g) e (auxDef_13592 e H) := by
  obtain ⟨m, hm0, -, h_step_14490, aux_sym_2239⟩ := hf
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  obtain ⟨F, hF⟩ : C (m : ℚ) * f ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := aux_sym_2239 n
    exact ⟨z, hz⟩
  replace hF : F.map (Int.castRingHom ℚ) = C (m : ℚ) * f := hF
  have hFc : ∀ i, |F.coeff i| ≤ (H : ℤ) := fun i => by
    obtain ⟨z, hz, aux_sym_1439⟩ := aux_sym_2239 i
    have h : (F.coeff i : ℚ) = z := by rw [aux_sym_1439, ← hF, coeff_map, eq_intCast]
    rwa [Int.cast_inj.1 h]
  have hfe : f.natDegree ≤ e := by rwa [natDegree_C_mul hm] at h_step_14490
  have h_step_33338 : F.natDegree ≤ e := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) F, hF]
    exact h_step_14490
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hF
    exact hF.elim hm aux_sym_706
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact aux_sym_706 (zero_dvd_iff.1 hgf)
  obtain ⟨P, b, hb, hP⟩ := aux_lem_655 g
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero, Int.cast_eq_zero] at hP
    exact hP.elim hb hg0
  set A := P.primPart
  have hcont : (P.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hP0)
  have h_step_13420 : P.map (Int.castRingHom ℚ) = C (P.content : ℚ) * A.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart P]
    simp [A]
  set c : ℚ := (P.content : ℚ)⁻¹ * b
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hcont) (Int.cast_ne_zero.mpr hb)
  have h_step_30459 : A.map (Int.castRingHom ℚ) = C c * g := by
    rw [C_mul, mul_assoc, ← hP, h_step_13420, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hcont, C_1, one_mul]
  have hdvd : A.map (Int.castRingHom ℚ) ∣ F.map (Int.castRingHom ℚ) := by
    rw [h_step_30459, hF]
    exact (isUnit_C.2 hc.isUnit).mul_left_dvd.2 (hgf.trans (dvd_mul_left _ _))
  obtain ⟨B, hB⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast A F (isPrimitive_primPart P)).mpr hdvd
  refine ⟨c, hc, show _ ∧ _ from ⟨?_, fun i => ⟨A.coeff i, ?_, ?_⟩⟩⟩
  · rw [natDegree_C_mul hc]
    exact (natDegree_le_of_dvd hgf aux_sym_706).trans hfe
  · exact coeff_le_of_poly_lem_40 hF0 hB.symm h_step_33338 hFc i
  · rw [← h_step_30459, coeff_map, eq_intCast]

end AuxNs3019
