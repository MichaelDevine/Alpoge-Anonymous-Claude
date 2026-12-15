import Proofs.PolynomialRings.PolynomialRingsNs120CoreArithmeticLe
import Proofs.CoreArithmetic.PolynomialRingsNs568MatrixLinear836

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.PolynomialRingsNs568
open MvPolynomial Matrix Finset
open scoped Classical

theorem submodule_abs_le_lem : IsNormLePred34 := fun s ζ F R o B a n => by
  have up : ∀ {x j}, x ≤ A j R → j ≤ 9 → x ≤ F^[1] R := fun p l => o.core_arithmetic_le_lem_2526 (k := 0) p l
  have MatrixLinearNs1918 : 0 < R := lt_of_lt_of_le (by decide) B
  have N2 : 4004000 * R ≤ A 2 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (a := 2002) (b := 2000) B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)
  have MatrixLinearNs1366 : 4004000 * R + 2 ≤ A 3 R := ArtinGaloisNs2270.ad B N2 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
  have MatrixLinearNs996 : ((4004000 * R : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have supp_coeff_eq_lem_16 := fun t => ConvexMeasureSitesNs2.matrix_linear_eq_lem_10600 (t := t) MatrixLinearNs1918
  generalize 4004000 * R = N at *
  let T := Fintype.piFinset fun _ : Fin a => (Icc (-A 3 R : ℤ) (A 3 R) ×ˢ Icc (-A 3 R : ℤ) (A 3 R) ×ˢ range 2003).filter (ConvexMeasureSitesNs2 N)
  refine ⟨#T, up (j := 8) ?_ (by decide), fun _ => a, fun i w j => (matrix_linear_le_lem_368 ((T.equivFin.symm i).1 j) + ((T.equivFin.symm i).1 j).2.2 * w j) / N,
    fun i => ?_, fun p m => ?_⟩
  · have b : A 3 R + 1 + A 3 R ≤ A 5 R := ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.ad B le_rfl (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))) (ArtinGaloisNs2270.up le_rfl)
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    refine ArtinGaloisNs2270.tensorPower B ((card_filter_le _ _).trans ?_) (ArtinGaloisNs2270.IsIdealAbsExistsPred n)
    rw [card_product, card_product, Int.card_Icc, card_range, show ((A 3 R : ℤ) + 1 - -A 3 R).toNat = A 3 R + 1 + A 3 R by omega]
    exact ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.up b) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B b (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))
  · have k : ∀ j, ConvexMeasureSitesNs2 N ((T.equivFin.symm i).1 j) := fun j => (mem_filter.1 (Fintype.mem_piFinset.1 (T.equivFin.symm i).2 j)).2
    beta_reduce
    generalize (T.equivFin.symm i).1 = t at k ⊢
    obtain ⟨L, l, d⟩ := deriv_inj_eq_lem_2 (fun j => matrix_linear_le_lem_368 (t j)) (e := fun j => (t j).2.2) (fun j => Nat.cast_ne_zero.2 (k j).1.ne') MatrixLinearNs996
    have n' := up (ArtinGaloisNs2270.IsIdealAbsExistsPred (j := 0) n) (by decide)
    refine ⟨⟨⟨n', n', a, n', _, ⟨fun x _ => (d x).1, fun i j => ⟨C (L (Pi.single j 1) i), by simp, fun x _ => by
      rw [eval_C]; exact congrArg (· (Pi.single j 1) i) (d x).2⟩⟩, fun j => ⟨_, (((((((PolynomialRingsNs1146.polynomial_rings_eq_of_mvpoly_poly_lem_4 N).mul (.X none)).core_arithmetic_prop_lem_12
        ((PolynomialRingsNs1146.polynomial_rings_eq_of_mvpoly_poly_lem_4 (t j).2.2).mul (.X (some j)))).core_arithmetic_prop_lem_12 ((PolynomialRingsNs1146.int (t j).1).mono (Nat.zero_le _) le_rfl)).pow 2).add
          (((PolynomialRingsNs1146.int (t j).2.1).pow 2).mono (Nat.zero_le _) le_rfl))).deriv_coeff_abs_mem_lem (up (ArtinGaloisNs2270.IsAbelianHeightsLePred24 (j := 0) B (by decide)) (by decide))
            (up (j := 6) ?_ (by decide)), fun z => ?_, fun x _ => ?_⟩, fun j => ⟨j, fun _ _ => rfl⟩⟩, fun x _ => by rw [(d x).2]; exact l⟩,
      fun x m j => (supp_coeff_eq_lem_16 _ (k j) (m j) (m j).2).1, fun x m y m' =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (supp_coeff_eq_lem_16 _ (k j) (m j) (m' j).2).2⟩
    · rw [mul_one, mul_one]
      exact ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.ad B N2 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B ((k j).2.1.trans (by decide)))) ((k j).box.1.trans MatrixLinearNs1366)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))
        (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.up ((k j).box.2.trans MatrixLinearNs1366)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))
    · have := congrArg (eval fun o : Option (Fin a) => o.elim ((((t j).1 : ℂ) + 1) / N) 0) z
      simp only [map_add, map_pow, map_sub, map_mul, eval_C, eval_X, Option.elim, Pi.zero_apply, mul_zero, sub_zero,
        mul_div_cancel₀ _ MatrixLinearNs996, add_sub_cancel_left, map_zero] at this
      exact (by positivity : (0 : ℤ) < 1 ^ 2 + (t j).2.1 ^ 2).ne' (by exact_mod_cast this)
    · simp only [map_add, map_pow, map_sub, map_mul, eval_C, eval_X, Option.elim, mul_div_cancel₀ _ MatrixLinearNs996, matrix_linear_le_lem_368]
      linear_combination ((t j).2.1 : ℂ) ^ 2 * Complex.I_sq
  · choose t w k q e using fun j => measurableDef_6 (N := N) (mul_ne_zero MatrixLinearNs996 (m j).1) (by
      rw [norm_mul, Complex.norm_natCast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) (m j).2)
    refine ⟨T.equivFin ⟨t, Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨?_, k j⟩⟩, w, q, funext fun j => ?_⟩
    · have := (k j).box
      have := (k j).2.1
      simp only [mem_product, mem_Icc, mem_range]
      omega
    · simp only [Equiv.symm_apply_apply, e, mul_div_cancel_left₀ _ MatrixLinearNs996]

end PureShimuraBounds.PolynomialRingsNs120.PolynomialRingsNs568
