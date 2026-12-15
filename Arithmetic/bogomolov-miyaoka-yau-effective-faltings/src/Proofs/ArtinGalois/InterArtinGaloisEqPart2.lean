import Proofs.ArtinGalois.InterArtinGaloisNs282

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem artin_galois_eq_lem_478 : IsArtinGaloisEqPred76 := by
  intro k hF hA hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 n Y
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  induction Y using Finset.induction_on with
  | empty => simp
  | insert y Y hy ih =>
  obtain ⟨f1, -, -, linear_recurrence_eq_lem_836, -, linear_recurrence_iff_lem_14⟩ := (hF L Ω F t ht ι s hs0).1 y
  rw [Finset.sum_insert hy, Finset.sum_insert hy, add_comm (Finsupp.single y 1), ← sub_sub]
  have hE : (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s - ∑ y ∈ Y, Finsupp.single y 1 : SchemesCurvesNs8 Ω F) y = -(n * low s y) := by
    rw [Finsupp.sub_apply, Finset.sum_apply', Finset.sum_eq_zero (s := Y) fun y' h => Finsupp.single_eq_of_ne (a := y') (a' := y)
      (by rintro rfl; exact hy h)]
    simp [f1]
  have hle : matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s - ∑ y ∈ Y, Finsupp.single y 1 : SchemesCurvesNs8 Ω F) ≤ matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s) :=
    artin_galois_le_lem_3462 hC.val_fld_2362 (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
  generalize (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s - ∑ y ∈ Y, Finsupp.single y 1 : SchemesCurvesNs8 Ω F) = E at *
  have hp := zpow_ne_zero (n * low s y) (y.matrix_linear_ne_zero_lem_230 hC.val_fld_3306)
  have ho : ∀ j φ, y.suppSumProdDef j (φ / y.polynomial_rings_exists_lem_18 ^ (n * low s y)) ↔ y.suppSumProdDef (j - E y) φ := fun j φ => by
    rcases eq_or_ne φ 0 with rfl | h
    · simp [Place.suppSumProdDef]
    rw [y.matrix_linear_iff_lem_570 h, y.matrix_linear_iff_lem_570 (div_ne_zero h hp), y.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 h hp,
      y.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 (y.matrix_linear_ne_zero_lem_230 hC.val_fld_3306), y.matrix_linear_exists_lem_1188 hC.val_fld_3306, hE]
    omega
  have hr : ∀ φ ∈ matrixDef_200 Ω E, y.suppSumProdDef 0 (φ / y.polynomial_rings_exists_lem_18 ^ (n * low s y)) := fun φ h =>
    (ho 0 φ).2 (by simpa using (hC.val_fld_2362 Ω F _ _).1 h y)
  let μ₀ : matrixDef_200 Ω E →ₗ[Ω] Ω :=
    { toFun := fun φ => y.val (φ / y.polynomial_rings_exists_lem_18 ^ (n * low s y))
      map_add' := fun a a' => by
        rw [Submodule.coe_add, add_div, y.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (hr _ a.2) (hr _ a'.2)]
      map_smul' := fun c a => by
        rw [Submodule.coe_smul, smul_div_assoc, y.val_eq_of_prime_spectrum_ideal_lem hC c (hr _ a.2)]
        rfl }
  obtain ⟨μ, hμ⟩ := μ₀.exists_extend
  have hμ' : ∀ φ ∈ matrixDef_200 Ω E, μ φ = y.val (φ / y.polynomial_rings_exists_lem_18 ^ (n * low s y)) := fun φ h => LinearMap.congr_fun hμ ⟨φ, h⟩
  have hk : matrixDef_200 Ω E ⊓ LinearMap.ker μ = matrixDef_200 Ω (E - Finsupp.single y 1) := by
    ext φ
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hμ' φ h1, y.matrix_linear_iff_lem_4 hC (hr φ h1), ho] at h2
      refine (hC.val_fld_2362 Ω F _ _).2 fun x => ?_
      rcases eq_or_ne x y with rfl | h
      · simpa using h2
      · simpa [h] using (hC.val_fld_2362 Ω F _ _).1 h1 x
    · intro h
      have h1 := artin_galois_le_lem_3462 hC.val_fld_2362 (sub_le_self E (b := Finsupp.single y 1) (by simp)) h
      rw [hμ' φ h1, y.matrix_linear_iff_lem_4 hC (hr φ h1), ho]
      exact ⟨h1, by simpa using (hC.val_fld_2362 Ω F _ _).1 h y⟩
  rw [← hk]
  by_cases h : ∃ v ∈ matrixDef_200 Ω E, μ v ≠ 0
  · have hm := (artin_galois_eq_lem_7982 hF ht hs0 y).sum_mem_lem_8 (k.artin_galois_eq_lem_4804 ht) (-n)
    have e : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (core_arithmetic_eq_lem_236 s y b.1 ^ n)⁻¹) = fun b => -n * matrixLinearDef_900 (core_arithmetic_eq_lem_236 s y b.1) :=
      funext fun b => by rw [log_le_lem_40, card_eq_lem_550, neg_mul]
    have := ((k.val_fld_554 L Ω t ht F _ _ μ (fun b => (core_arithmetic_eq_lem_236 s y b.1 ^ n)⁻¹)
      ((k.val_fld_1726.degree L Ω t ht F F F).sub _ _ _ (hN L Ω F t ht ι s hs0 n) hle) h
      fun b => inv_ne_zero (pow_ne_zero n (linear_recurrence_eq_lem_836 b))).2 (e ▸ hm.1)).1 fun b v core_arithmetic_eq_lem_15176 => by
        rw [hμ' v core_arithmetic_eq_lem_15176, mul_inv_le_iff₀ (pos_iff_ne_zero.2 (pow_ne_zero n (linear_recurrence_eq_lem_836 b)))]
        exact (((hA L Ω F t ht ι s hs0 b).2 n).2 v (hle core_arithmetic_eq_lem_15176)).2.1 y
    rw [e, hm.2] at this
    linarith
  · rw [inf_eq_left.2 fun v core_arithmetic_eq_lem_15176 => by_contra fun h' => h ⟨v, core_arithmetic_eq_lem_15176, h'⟩]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) linear_recurrence_iff_lem_14
    linarith

end Arithmetic2.Parshin.Inter
