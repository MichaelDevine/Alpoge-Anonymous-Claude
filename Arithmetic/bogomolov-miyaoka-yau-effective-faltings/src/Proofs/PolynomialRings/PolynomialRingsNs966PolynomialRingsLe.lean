import Proofs.CombinatoricsGraph.MatrixLinearNs110ProdMem338
import Proofs.CoreArithmetic.MatrixLinearNs110MvpolyPolyEq
import Proofs.CombinatoricsGraph.MatrixLinearNs110MvpolyPolyCoeff
import Proofs.ArtinGalois.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLePart2
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLe
import Proofs.CombinatoricsGraph.MatrixLinearNs110CombinatoricsGraphLe
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs110InjProdExists
import Proofs.CombinatoricsGraph.MatrixLinearNs110InjProdExists
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs110CoeffNatDeg
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs110DerivProdMem
import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.WittSubspace.MatrixLinearNs110WittSubspaceIff
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110SumLeFin
import Proofs.ArtinGalois.MatrixLinearNs110LePrimeSpectrum
import Proofs.CoreArithmetic.CurvesWittSubspaceLe
import Proofs.PolynomialRings.CurvesMvpolyPolyCard
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
import Proofs.WittSubspace.PolynomialRingsNs966WittSubspaceNs38

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Polynomial Arithmetic2.V.EffectiveForm
open MatrixLinearNs110

namespace PolynomialRingsNs2164

theorem polynomial_rings_le_lem_250 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem polynomial_rings_le_lem_220 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b * b ≤ G b :=
  calc b * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem polynomial_rings_le_lem_100 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem abs_le_of_mono_lem_2 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (polynomial_rings_le_lem_250 hG b) h

theorem polynomial_rings_le_lem_1068 (d : ℕ) :
    2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := by
  have e1 : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) =
      2 * 3 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]
    ring
  have e2 : 2 ^ (1 + 2 * d + (d + 2) ^ 4) = 2 * 4 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [show 1 + 2 * d + (d + 2) ^ 4 = 1 + 2 * d + (d + 2) ^ 3 * (d + 2) by ring, pow_add,
      pow_add, pow_mul 2 2 d]
    norm_num
  rw [e1, e2]
  gcongr
  norm_num

theorem abelian_heights_le_lem_6 {G G' : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (matrix_linear_eq_lem_5466 : d ≤ g) :
    2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤
      G' g := by
  have h1 : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 : (g + 2) ^ 4 ≤ G^[2] g := by
    calc (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
      _ ≤ G g * G g := Nat.mul_le_mul h1 h1
      _ ≤ G (G g) := polynomial_rings_le_lem_220 hG _
  have h3 : (g + 2) ^ 8 ≤ G^[3] g := by
    calc (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
      _ ≤ G^[2] g * G^[2] g := Nat.mul_le_mul h2 h2
      _ ≤ G (G^[2] g) := polynomial_rings_le_lem_220 hG _
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hg' : (3 * d + 1) * (g + 1) ≤ G^[2] g := by
    refine le_trans ?_ h2
    have mvpoly_poly_eq_lem_1986 : (3 * d + 1) * (g + 1) ≤ (3 * g + 1) * (g + 1) := by gcongr
    have polynomial_rings_eq_lem_4406 : 4 ≤ (g + 2) ^ 2 := by nlinarith
    calc (3 * d + 1) * (g + 1) ≤ 4 * (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ polynomial_rings_eq_lem_4406
      _ = (g + 2) ^ 4 := by ring
  have h_le_hyp_724 : G ((3 * d + 1) * (g + 1)) ≤ G^[4] g := by
    calc G ((3 * d + 1) * (g + 1)) ≤ G (G^[2] g) := hG.1 hg'
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
      _ ≤ G^[4] g := abs_le_of_mono_lem_2 hG (by norm_num) g
  have hE : 1 + 2 * d + (d + 2) ^ 4 ≤ (g + 2) ^ 8 := by
    have a1 : (d + 2) ^ 4 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a2 : 16 ≤ (g + 2) ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a3 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by omega) _
    have polynomial_rings_le_lem_1128 : (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
    rw [polynomial_rings_le_lem_1128]
    nlinarith
  have hK : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ G^[4] g := by
    calc _ ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := polynomial_rings_le_lem_1068 d
      _ ≤ 2 ^ (G^[3] g) := Nat.pow_le_pow_right (by omega) (hE.trans h3)
      _ ≤ G (G^[3] g) := polynomial_rings_le_lem_100 hG _
      _ = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  calc 2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)
        = G ((3 * d + 1) * (g + 1)) *
            (2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)) := by
          ring
    _ ≤ G^[4] g * G^[4] g := Nat.mul_le_mul h_le_hyp_724 hK
    _ ≤ G (G^[4] g) := polynomial_rings_le_lem_220 hG _
    _ = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
    _ ≤ G^[99] g := abs_le_of_mono_lem_2 hG (by norm_num) g
    _ ≤ G' g := hL g

theorem polynomial_rings_le_lem_22 {G G' : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (matrix_linear_eq_lem_5466 : d ≤ g) :
    2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (convexMeasureDef_696 d ^ 2 * (3 * convexMeasureDef_696 d) ^ d) ≤ (G' g : ℝ) := by
  have h := abelian_heights_le_lem_6 hG hL d g matrix_linear_eq_lem_5466
  have e : 2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (convexMeasureDef_696 d ^ 2 * (3 * convexMeasureDef_696 d) ^ d) =
      ((2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) : ℕ) :
        ℝ) := by
    unfold convexMeasureDef_696
    push_cast
    ring
  rw [e]
  exact_mod_cast h

end PolynomialRingsNs2164

theorem PolynomialRingsNs2164 : IsWittSubspaceEqPred130 := by
  intro hS G G' hL hD g d matrix_linear_eq_lem_5466 f hf hdisc α hα β hβ q hq h_step_hyp_47564
  subst hf
  set n := f.natDegree with hn
  set c0 : ℝ := convexMeasureDef_696 n with h_step_hyp_19716
  have hc0 : 1 ≤ c0 := by rw [h_step_hyp_19716]; unfold convexMeasureDef_696; exact one_le_pow₀ (by norm_num)
  set g' : ℕ := (3 * n + 1) * (g + 1) with h_step_hyp_41276
  have h_le_hyp_3794 : n ≤ g' := by rw [h_step_hyp_41276]; nlinarith
  have hB : IsDiscrNatDegNormNeZeroPred4 n (1 / ((g' : ℝ) + 1)) (G g' : ℝ) := hD g' n h_le_hyp_3794
  set e : ℝ := 1 / ((g' : ℝ) + 1) with h_step_hyp_55846
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [h_step_hyp_55846, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g' := Nat.cast_nonneg _
    linarith
  have matrix_linear_eq_lem_5150 : ((3 * n + 1 : ℕ) : ℝ) * e ≤ 1 / ((g : ℝ) + 1) := by
    rw [h_step_hyp_55846, h_step_hyp_41276, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  set constantZero : ℝ := (G g' : ℝ) with h_step_hyp_1038
  have hB0 : 1 ≤ constantZero := by
    rw [h_step_hyp_1038]
    exact_mod_cast (Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 g')
  have h_lt_hyp_314 : 0 < constantZero := by linarith
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ n with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc0) (one_le_pow₀ (by linarith))
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by linarith
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨h_step_hyp_1318, witt_subspace_prop_of_mvpoly_poly_lem_138, -, h_step_hyp_3716⟩ := hS n f hfne rfl
  have hS1 : 1 ≤ size f := nat_deg_le_lem_2 f hfne
  have h_mem_hyp_3014 : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := h_mem_hyp_3014 α hα
  have hqb := h_mem_hyp_3014 β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with h_step_hyp_6264
  set y : ℤ := (q.den : ℤ) with h_step_hyp_12596
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [h_step_hyp_12596]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [h_step_hyp_6264, h_step_hyp_12596, Rat.cast_def]
    push_cast
    field_simp
  have h_eq_hyp_3756 : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [h_step_hyp_12596]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize n) with h_step_hyp_56340
  have h_eq_hyp_646 : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ n := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize n)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [h_step_hyp_12596, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [h_step_hyp_6264, h_step_hyp_12596, Rat.num_div_den]
    have matrix_linear_eq_zero_lem_1192 : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, matrix_linear_eq_zero_lem_1192] at h1
    rw [← h_step_hyp_56340] at h1
    simpa [h_step_hyp_12596] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ n = 0 := by rw [← h_eq_hyp_646, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, h_step_hyp_48000, hmem⟩ := PolynomialRingsNs1044.inj_prod_exists_lem f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, p, β', hpdeg, h_eq_hyp_2866, h_eventually_hyp_56, h_step_hyp_8796, h_step_hyp_7296⟩ :=
    PolynomialRingsNs1010 CoreArithmeticNs1772 f n x y V αs rfl h_step_hyp_48000 hcop h_step_hyp_56340 hV0
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := PolynomialRingsNs1044.sum_le_lem_4 α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 h_eq_hyp_3756 hxC h_step_hyp_47564 hqa hqb
  have hdiff := h_step_hyp_7296 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have mvpoly_poly_ideal_exists_lem_42 := (hB p hpdeg (by rw [h_eventually_hyp_56]; exact hdisc) (β' a) (h_step_hyp_8796 a) (β' b)
    (h_step_hyp_8796 b)).1
  have h_step_hyp_40508 : discrNatDegAbsDef p = discrNatDegAbsDef f := by simp only [discrNatDegAbsDef, h_eventually_hyp_56, hpdeg, hn]
  rw [h_step_hyp_40508, h_eq_hyp_2866, h_eventually_hyp_56] at mvpoly_poly_ideal_exists_lem_42
  have h_discr_ne_zero_hyp : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  have h_discr_eq_hyp := abs_prod_le_lem_6 (V * f.discr) h_discr_ne_zero_hyp
  have h_discr_eq_hyp_2 := abs_ne_zero_lem_166 (V * f.discr)
  have matrix_linear_lt_lem_254 : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_138 α hα
    have h2 := witt_subspace_prop_of_mvpoly_poly_lem_138 β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, h_eq_hyp_3756, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right matrix_linear_lt_lem_254 hy0.le]
  have h_eq_hyp_3812 := h_step_hyp_3716 x y
  rw [← h_step_hyp_56340, hyR] at h_eq_hyp_3812
  have h_step_hyp_26468 := PolynomialRingsNs1044.IsAbsPropPred c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) n
    hc0 hS1 hy1 hxR h_eq_hyp_3812 h_step_hyp_1318
  have h_discr_abs_le_hyp_2 : sum_mem_of_ideal_lem_10 (V * f.discr) ≤ K * (size f * q.den) ^ (3 * n + 1) := by
    calc sum_mem_of_ideal_lem_10 (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := h_discr_eq_hyp
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := h_step_hyp_26468
  set T := size f * (q.den : ℝ) with h_step_hyp_60652
  have val_fld_5822 : 1 ≤ T := by nlinarith
  have deriv_coeff_nat_deg_le_lem_6 : sum_mem_of_ideal_lem_10 (V * f.discr) ^ e ≤ K * T ^ (1 / ((g : ℝ) + 1)) := by
    calc sum_mem_of_ideal_lem_10 (V * f.discr) ^ e ≤ (K * T ^ (3 * n + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) h_discr_abs_le_hyp_2 he.le
      _ = K ^ e * T ^ (((3 * n + 1 : ℕ) : ℝ) * e) := by
          rw [Real.mul_rpow h_ideal_norm_ideal_lt_hyp_12.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
      _ ≤ K * T ^ (1 / ((g : ℝ) + 1)) :=
          mul_le_mul (Real.rpow_le_self_of_one_le hK1 he1)
            (Real.rpow_le_rpow_of_exponent_le val_fld_5822 matrix_linear_eq_lem_5150) (by positivity) h_ideal_norm_ideal_lt_hyp_12.le
  have h_lt_hyp_132 : 0 < discrNatDegAbsDef f := by
    unfold discrNatDegAbsDef
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (abs_ne_zero_lem_166 f.discr))
      (Real.rpow_pos_of_pos hD0 _))
  have h_step_hyp_45116 : 0 < T ^ (1 / ((g : ℝ) + 1)) := Real.rpow_pos_of_pos (by linarith) _
  have hP : ‖β' a - β' b‖ ≤ constantZero * discrNatDegAbsDef f * (K * T ^ (1 / ((g : ℝ) + 1))) := by
    calc ‖β' a - β' b‖ ≤ constantZero * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 (V * f.discr) ^ e := mvpoly_poly_ideal_exists_lem_42
      _ ≤ constantZero * discrNatDegAbsDef f * (K * T ^ (1 / ((g : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (mul_pos h_lt_hyp_314 h_lt_hyp_132).le
  have h2 := polynomial_rings_le_of_mvpoly_poly_lem_152.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  have hC : 2 * constantZero * K ≤ (G' g : ℝ) := PolynomialRingsNs2164.polynomial_rings_le_lem_22 hL.1 hL.2 n g matrix_linear_eq_lem_5466
  have h_lt_hyp_366 : 0 < 2 * constantZero * K := by positivity
  rw [div_le_iff₀ (mul_pos (mul_pos h_lt_hyp_132 (pow_pos hy0 2)) h_step_hyp_45116)]
  calc (G' g : ℝ)⁻¹ ≤ (2 * constantZero * K)⁻¹ := inv_anti₀ h_lt_hyp_366 hC
    _ ≤ ‖α - q‖ * (discrNatDegAbsDef f * (q.den : ℝ) ^ 2 * T ^ (1 / ((g : ℝ) + 1))) := by
      rw [inv_eq_one_div, div_le_iff₀ h_lt_hyp_366]
      exact h2.trans_eq (by ring)

end Arithmetic2.MilnorWood.PolynomialRingsNs966
