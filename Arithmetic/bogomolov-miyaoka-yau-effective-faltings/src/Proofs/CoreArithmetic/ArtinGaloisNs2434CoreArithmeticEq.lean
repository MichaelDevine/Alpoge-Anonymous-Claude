import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs2434

open Arithmetic2.CoreArithmeticNs3662

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem core_arithmetic_eq_lem_2136 (a : Derivation ℤ F F) (z : F) (m : ℕ) :
    a (z ^ m) * z = (m : F) * z ^ m * a z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination z * ih

theorem core_arithmetic_prop_lem_2540 (hL : LinearRecurrenceNs64) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : ConvexMeasureNs256 d a) (Q : Place k F) (hQ : Q.suppSumProdDef 0 (a Q.polynomial_rings_exists_lem_18)) {f : F} (hf : Q.suppSumProdDef 0 f) :
    Q.suppSumProdDef 0 (a f) := by
  have hz := Q.matrix_linear_exists_lem_1188 hL.val_fld_3306
  have h1 := (hL.val_fld_568 k F Q Q.polynomial_rings_exists_lem_18 a d hz hl).1
  have hmem : a Q.polynomial_rings_exists_lem_18 ∈ Q.R := (hL.val_fld_892 k F Q _).mpr hQ
  exact (hL.val_fld_892 k F Q _).mp (h1.mpr hmem f ((hL.val_fld_892 k F Q f).mpr hf))

theorem core_arithmetic_eq_lem_1380 (hL : LinearRecurrenceNs64) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : ConvexMeasureNs256 d a) (P : Place k F) (hP : P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.nat_deg_exists_lem f = -m) :
    ∃ r : F, P.suppSumProdDef 0 r ∧ a f = f * (r - (m : F) * (a P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18)) := by
  have matrix_linear_eq_lem_13028 := P.matrix_linear_exists_lem_1188 hL.val_fld_3306
  have h_step_hyp_21172 : P.polynomial_rings_exists_lem_18 ≠ 0 := P.matrix_linear_ne_zero_lem_230 hL.val_fld_3306
  have h_norm_sum_le_hyp_2 : P.polynomial_rings_exists_lem_18 ^ m ≠ 0 := pow_ne_zero m h_step_hyp_21172
  have hu0 : f * P.polynomial_rings_exists_lem_18 ^ m ≠ 0 := mul_ne_zero hf h_norm_sum_le_hyp_2
  have h_step_hyp_30152 : P.nat_deg_exists_lem (f * P.polynomial_rings_exists_lem_18 ^ m) = 0 := by
    rw [hL.val_eq_lem_308 k F P _ _ hf h_norm_sum_le_hyp_2, P.artin_galois_eq_lem_18 hL.val_eq_lem_308 h_step_hyp_21172, matrix_linear_eq_lem_13028, hm]
    ring
  have IsSumExistsPred28 : P.suppSumProdDef 0 (f * P.polynomial_rings_exists_lem_18 ^ m) := Or.inr h_step_hyp_30152.ge
  have hgi : P.suppSumProdDef 0 (f * P.polynomial_rings_exists_lem_18 ^ m)⁻¹ := by
    refine Or.inr ?_
    rw [P.artin_galois_eq_lem_9850 hL.val_eq_lem_308 hu0, h_step_hyp_30152, neg_zero]
  refine ⟨a (f * P.polynomial_rings_exists_lem_18 ^ m) / (f * P.polynomial_rings_exists_lem_18 ^ m), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    have := P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (core_arithmetic_prop_lem_2540 hL hl P hP IsSumExistsPred28) hgi
    simpa using this
  · have hu : a (f * P.polynomial_rings_exists_lem_18 ^ m) = f * a (P.polynomial_rings_exists_lem_18 ^ m) + P.polynomial_rings_exists_lem_18 ^ m * a f := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have deriv_coeff_nat_deg_le_lem_6 := core_arithmetic_eq_lem_2136 a P.polynomial_rings_exists_lem_18 m
    have h_eq_hyp_322 : a (f * P.polynomial_rings_exists_lem_18 ^ m) / (f * P.polynomial_rings_exists_lem_18 ^ m) =
        (a f * P.polynomial_rings_exists_lem_18 + f * ((m : F) * a P.polynomial_rings_exists_lem_18)) / (f * P.polynomial_rings_exists_lem_18) := by
      rw [div_eq_div_iff hu0 (mul_ne_zero hf h_step_hyp_21172)]
      linear_combination (f * P.polynomial_rings_exists_lem_18) * hu + f ^ 2 * deriv_coeff_nat_deg_le_lem_6
    rw [h_eq_hyp_322]
    field_simp
    ring

theorem polynomial_rings_eq_lem_3096 (hL : LinearRecurrenceNs64) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : ConvexMeasureNs256 d a) (P : Place k F) (hP : P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.nat_deg_exists_lem f = -m) : P.suppSumProdDef (-m - 1) (a f) := by
  obtain ⟨r, hr, he⟩ := core_arithmetic_eq_lem_1380 hL hl P hP hf hm
  have h_step_hyp_21172 : P.polynomial_rings_exists_lem_18 ≠ 0 := P.matrix_linear_ne_zero_lem_230 hL.val_fld_3306
  have hf' : P.suppSumProdDef (-m) f := Or.inr hm.ge
  have hzi : P.suppSumProdDef (-1) P.polynomial_rings_exists_lem_18⁻¹ := by
    refine Or.inr ?_
    rw [P.artin_galois_eq_lem_9850 hL.val_eq_lem_308 h_step_hyp_21172, P.matrix_linear_exists_lem_1188 hL.val_fld_3306]
  have hm' : P.suppSumProdDef 0 (m : F) := by
    have := P.artin_galois_eq_lem_1500 hL.val_fld_270 (m : k)
    simpa using this
  have hl' : P.suppSumProdDef (-1) ((m : F) * (a P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18)) := by
    rw [div_eq_mul_inv]
    have := P.matrix_linear_le_lem_176 hL.val_eq_lem_308 hm' (P.matrix_linear_le_lem_176 hL.val_eq_lem_308 hP hzi)
    simpa using this
  have hb : P.suppSumProdDef (-1) (r - (m : F) * (a P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18)) :=
    P.matrix_linear_eq_lem_4472 hL.val_eq_lem_308 hL.artinGaloisDef_482 (P.sum_mem_lem_1812 (by norm_num) hr) hl'
  rw [he]
  have := P.matrix_linear_le_lem_176 hL.val_eq_lem_308 hf' hb
  simpa [sub_eq_add_neg] using this

theorem core_arithmetic_prop_lem_218 (hL : LinearRecurrenceNs64) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : ConvexMeasureNs256 d a) (P : Place k F) (hP : P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18)) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) {m n : ℕ} (hxm : P.nat_deg_exists_lem x = -m) (h_step_hyp_18182 : P.nat_deg_exists_lem y = -n) :
    P.suppSumProdDef (-(m + n : ℤ)) ((n : F) * y * a x - (m : F) * x * a y) := by
  obtain ⟨r1, hr1, he1⟩ := core_arithmetic_eq_lem_1380 hL hl P hP hx hxm
  obtain ⟨r2, norm_le_lem_480, matrix_linear_eq_lem_6442⟩ := core_arithmetic_eq_lem_1380 hL hl P hP hy h_step_hyp_18182
  have coreArithmeticDef_2274 : (n : F) * y * a x - (m : F) * x * a y = x * y * ((n : F) * r1 - (m : F) * r2) := by
    rw [he1, matrix_linear_eq_lem_6442]
    ring
  have hxy : P.suppSumProdDef (-(m + n : ℤ)) (x * y) := by
    refine Or.inr ?_
    rw [hL.val_eq_lem_308 k F P _ _ hx hy, hxm, h_step_hyp_18182]
    omega
  have hn' : P.suppSumProdDef 0 (n : F) := by simpa using P.artin_galois_eq_lem_1500 hL.val_fld_270 (n : k)
  have hm' : P.suppSumProdDef 0 (m : F) := by simpa using P.artin_galois_eq_lem_1500 hL.val_fld_270 (m : k)
  have hs : P.suppSumProdDef 0 ((n : F) * r1 - (m : F) * r2) :=
    P.matrix_linear_eq_lem_4472 hL.val_eq_lem_308 hL.artinGaloisDef_482 (by simpa using P.matrix_linear_le_lem_176 hL.val_eq_lem_308 hn' hr1)
      (by simpa using P.matrix_linear_le_lem_176 hL.val_eq_lem_308 hm' norm_le_lem_480)
  rw [coreArithmeticDef_2274]
  simpa using P.matrix_linear_le_lem_176 hL.val_eq_lem_308 hxy hs

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs2434
