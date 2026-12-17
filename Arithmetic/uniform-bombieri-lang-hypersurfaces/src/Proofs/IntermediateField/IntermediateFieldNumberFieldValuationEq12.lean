import Proofs.General.AuxLemmas342
import Proofs.NumberField.NumberFieldPlacePolyEq2
import Proofs.Weierstrass.WeierstrassNumberFieldPoly

namespace aux_sym_5167.AuxNs404.AuxNs267

open aux_sym_4157 NumberField Module IntermediateField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem aux_eq_lem_9576 (x : F) : aux_sym_8266.aux_decl_372 x = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have h := AuxNs3019.alg_hom_eq_of_number_field_lem_2 (L := F) (AdjoinSimple.gen ℚ x)
  rw [AdjoinSimple.algebraMap_gen] at h
  rw [h, aux_sym_8266.aux_decl_372, absLogHeight₁, absMulHeight₁, dite_eq_left hx, Real.log_rpow (Height.mulHeight₁_pos _), ht,
    Height.logHeight₁_eq_log_mulHeight₁, div_eq_inv_mul]

theorem aux_eq_lem_10343 (x : F) : aux_sym_8266.numberFieldFinrankLogDef_59 F x = finrankIdealLogDef_6 x := by
  unfold aux_sym_8266.numberFieldFinrankLogDef_59 aux_sym_8266.numberFieldIdealProdDef_2 finrankIdealLogDef_6
  rw [Real.log_finprod fun v => ?_]
  · congr 1
    refine finsum_congr fun v => ?_
    rw [finsum_eq_if, Valuation.map_sub_swap]
    split_ifs <;> simp
  · split_ifs
    · exact Nat.cast_pos.2 (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
    · exact one_pos

def auxDef_11829 (D : ℕ) : ℕ := 2 ^ 2 ^ (5000 * 2 ^ D)

theorem aux_le_lem_3239 (D : ℕ) : 2 ≤ auxDef_11829 D := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2

theorem finrank_le_lem_26 {D : ℕ} (hF : finrank ℚ F ≤ D) (t : F) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    aux_sym_8266.aux_decl_372 t ≤ auxDef_11829 D * (finrank ℚ F : ℝ) ^ 1 * (1 + aux_sym_8266.numberFieldFinrankLogDef_59 F t + aux_sym_8266.numberFieldFinrankLogDef_31 F) := by
  have h : aux_sym_6738 (finrank ℚ F) (1 / (((0 : ℕ) : ℝ) + 1)) (2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) : ℕ) :=
    aux_sym_5167.aux_lem_8185 _ 0
  have hle : 2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) ≤ auxDef_11829 D := by
    have := Nat.pow_le_pow_right two_pos hF
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have H := (h F rfl t h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) (by linarith)))
  have hA : (2 : ℝ) ≤ auxDef_11829 D := by exact_mod_cast aux_le_lem_3239 D
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hN : 0 ≤ finrankIdealLogDef_6 t := div_nonneg
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hrd : (finrank ℚ F : ℝ) * aux_sym_8266.numberFieldFinrankLogDef_31 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  rw [aux_eq_lem_9576, aux_eq_lem_10343, pow_one, mul_assoc, mul_add, hrd]
  rw [show (1 + 1 / (((0 : ℕ) : ℝ) + 1)) = 2 by norm_num] at H
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ 1 + finrankIdealLogDef_6 t))
    (by linarith : (0 : ℝ) ≤ auxDef_11829 D)
  have h4 := mul_le_mul_of_nonneg_right hA hN
  linarith

end aux_sym_5167.AuxNs404.AuxNs267
