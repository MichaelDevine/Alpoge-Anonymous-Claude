import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_15708 : IsCoreArithmeticEqPred1466 := by
  intro T h1 h2 h3 K _ _ _ X s b hb v N m core_arithmetic_eq_lem_15176 hN φ hφ hL Q hQ ρ hρ hd
  obtain ⟨β, hβ⟩ := T.val_fld_5240 ArtinGaloisStruct462 v fun n => core_arithmetic_eq_lem_15176.apply_natCast_le_one (by simp) (by simp)
  obtain ⟨-, e, e0, e1, e2⟩ := h2 K X s b hb m φ hφ Q hQ (by
    rintro ⟨j, hj⟩
    simpa [hj, hρ.not_ge] using hd j)
  obtain ⟨μ, m1, log_sum_prod_exists_lem⟩ := T.val_fld_988 ArtinGaloisStruct462 K X s b hb β m φ hφ (Q.val X.x) ρ hρ
  obtain ⟨l1, -, sqrtNormIntegralDef⟩ := h3 K X s b hb v β N hβ hN _ ρ hρ μ m1
  have core_arithmetic_le_lem_1308 := (sqrtNormIntegralDef m φ).1 (hL _ l1)
  rw [subsetLogPrice] at log_sum_prod_exists_lem
  obtain ⟨t, ht⟩ : ∃ t, t = ⨆ i : Fin (deg_ne_lem X),
    matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ m) ^ (i.1 + 1))) (Q.val X.x) ρ ^ (1 / (i.1 + 1 : ℝ)) := ⟨_, rfl⟩
  have matrixLinearDef_936 : ∀ p, v (p.eval (Q.val X.x)) ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p (Q.val X.x) ρ := fun p => by
    simpa [hβ] using (T.poly ArtinGaloisStruct462 β _ ρ hρ).coeff p 0
  have t0 : 0 ≤ t := ht ▸ Real.iSup_nonneg fun i => Real.rpow_nonneg ((v.nonneg _).trans (matrixLinearDef_936 _)) _
  have k := (h1 v e (fun i => (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ m) ^ i)).eval (Q.val X.x)) _ _ t t0 e0 e1 e2 fun i hi => by
    have := (le_ciSup (Finite.bddAbove_range _) (⟨i, hi⟩ : Fin (deg_ne_lem X))).trans ht.ge
    rw [one_div, Real.rpow_inv_le_iff_of_pos ((v.nonneg _).trans (matrixLinearDef_936 _)) t0 (by positivity)] at this
    exact (matrixLinearDef_936 _).trans (mod_cast this)).2 core_arithmetic_eq_lem_15176
  obtain ⟨j, hj⟩ := Nat.factorial_dvd_factorial hN
  have linear_recurrence_eq_lem_486 : v N.factorial ≤ v (deg_ne_lem X).factorial := by
    rw [hj, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (core_arithmetic_eq_lem_15176.apply_natCast_le_one (by simp) (by simp))
  have p1 : ∏ j, max ρ (matrix_linear_le_lem_4 β (Q.val X.x - b j)) = v (∏ j, (Q.val X.x - b j)) := by
    rw [map_prod, ← hβ]
    exact Finset.prod_congr rfl fun j _ => max_eq_right (hd j)
  have p0 : 0 < v (∏ j, (Q.val X.x - b j)) := p1 ▸ Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  rw [← ht, p1] at log_sum_prod_exists_lem
  rw [map_mul, map_pow] at k
  rw [pow_succ, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ log_sum_prod_exists_lem) (by positivity)) core_arithmetic_le_lem_1308
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 (by positivity)).trans k)
    (by positivity))
  rw [div_pow]
  field_simp

end Arithmetic2.Parshin.WittSubspaceNs2
