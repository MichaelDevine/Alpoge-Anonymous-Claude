import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.ComplexAnalytic.AbelianHeightsNs16CoreArithmeticNs1810

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ConvexMeasureNs412 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ex)
namespace WittSubspaceNs26
open PureShimura.L
variable {n : ℕ} {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem abs_le_lem_2318 {ι κ : Type} [Finite ι] [Finite κ] (B : ℝ) : {v : ι → κ → ℤ | ∀ i j, |(v i j : ℝ)| ≤ B}.Finite :=
  (Set.Finite.pi' fun _ : ι => Set.Finite.pi' fun _ : κ => Set.finite_Icc (-⌈B⌉) ⌈B⌉).subset fun v h i j =>
    abs_le.1 (by exact_mod_cast (h i j).trans (Int.le_ceil B))
theorem submodule_mem_lem_114 {W : MatrixLinearNs1520 n} (h : ∀ a, submoduleDef_248 a ∈ W) (a : IsPolynomialRingsEqPred490 n ℚ) : a ∈ W := by
  rw [pi_eq_sum_univ' a]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h (Pi.single i 1) using 1
  funext j; simp [submoduleDef_248, Pi.single_apply]
theorem find (artin_galois_le_lem_820 : IsAbsExistsPred70) : F.IsAbsExistsPred124 := by
  intro D P c N c0
  obtain ⟨C, hC⟩ := artin_galois_le_lem_820 D P c c0
  refine ((abs_le_lem_2318 (C * N ^ 2)).image fun v : CoreArithmeticNs1920 D.n ℤ =>
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin).subset ?_
  rintro U ⟨d, y, r, o⟩
  obtain ⟨v, b, h⟩ := hC U y N r o d
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := submodule_mem_lem_114 (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← matrix_linear_eq_of_matrix_lem_974]; exact (h a).1
  refine ⟨v, b, le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩⟩
  have z := matrix_linear_eq_zero_lem_812 o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := submodule_mem_lem_114 (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (matrix_linear_mem_lem_2370 D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h a).2 w hw
        rw [matrix_linear_eq_of_matrix_lem_974] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 d.1.ne')]

theorem matrix_linear_le_lem_666 {Q : CoreArithmeticNs1920 n ℝ} (h : Q.PosDef) (u v : IsPolynomialRingsEqPred490 n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, h.1.eq, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, s] at this
    linarith
  rw [discrim] at this; linarith
theorem matrix_linear_le_lem_128 (h : x ∈ D.X) (u v : IsPolynomialRingsEqPred490 D.n ℝ) :
    (u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) ^ 2 ≤ (u ⬝ᵥ D.exp_norm_exists_lem_6 x *ᵥ u) * (v ⬝ᵥ D.exp_norm_exists_lem_6 x *ᵥ v) := by
  have := matrix_linear_le_lem_666 (matrix_linear_eq_zero_lem_1240 h) u (matrixDef_210 D.L x *ᵥ v)
  rwa [matrix_linear_mem_lem_2632 u (_ *ᵥ v), matrix_linear_mem_lem_2632 (_ *ᵥ v), mulVec_mulVec v (matrixDef_210 D.L x), matrix_linear_eq_lem_4560 (matrix_mem_lem_114 h).1, one_mulVec, neg_sq,
    matrix_linear_eq_lem_2948 (_ *ᵥ v), ← matrix_linear_mem_lem_2632 v] at this
def card_iff_lem_18 (a : IsPolynomialRingsEqPred490 n ℤ) : IsPolynomialRingsEqPred490 n ℝ := matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)
theorem submodule_abs_exists_lem_46 (γ : matrixLinearDef_768 n) (a : IsPolynomialRingsEqPred490 n ℤ) : card_iff_lem_18 (γ.1 *ᵥ a) = artinGaloisDef_1108 ℝ γ *ᵥ card_iff_lem_18 a := by
  funext i; simp [card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, mulVec, dotProduct]
theorem core_arithmetic_lt_lem_330 (s2 : MatrixLinearNs2372.CoreArithmeticNs2740) (P : matrixLinearDef_768 D.n) {c : ℝ} (c0 : 0 < c) {ν : ℝ} (n0 : 0 ≤ ν) : ∃ B : ℝ, ∀ x, D.PolynomialRingsNs6 P c x →
    ∀ (ι : Type) (b : ι → IsPolynomialRingsEqPred490 D.n ℤ), (∀ l, card_iff_lem_18 (b l) ⬝ᵥ D.exp_norm_exists_lem_6 x *ᵥ card_iff_lem_18 (b l) ≤ ν) →
      (∀ l, matrixDef_210 D.L x *ᵥ card_iff_lem_18 (b l) ∈ Submodule.span ℝ (Set.range fun l => card_iff_lem_18 (b l))) →
        ∀ l j, |((P⁻¹.1 *ᵥ b l) j : ℝ)| ≤ B := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  refine ⟨√(C * ν * ((ν + 1) / c)), ?_⟩
  rintro x ⟨hx, χ, w⟩ ι b hb st l j
  have e : artinGaloisDef_1108 ℝ P *ᵥ card_iff_lem_18 (P⁻¹.1 *ᵥ b l) = card_iff_lem_18 (b l) := by rw [submodule_abs_exists_lem_46, mulVec_mulVec, (matrix_linear_eq_lem_8980 P).1, one_mulVec]
  have q : ∀ u v, u ⬝ᵥ ((artinGaloisDef_1108 ℝ P)ᵀ * D.exp_norm_exists_lem_6 x * artinGaloisDef_1108 ℝ P) *ᵥ v = (artinGaloisDef_1108 ℝ P *ᵥ u) ⬝ᵥ D.exp_norm_exists_lem_6 x *ᵥ artinGaloisDef_1108 ℝ P *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
  have := hC _ χ (card_iff_lem_18 (P⁻¹.1 *ᵥ b l)) ((ν + 1) / c) ν w (by positivity) (by rw [q, e]; exact hb l) (fun i hi => by
    have s1 : card_iff_lem_18 (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℤ) = Pi.single i 1 := by
      funext j; simp only [card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Pi.single_apply]; split_ifs <;> simp
    refine ((one_mul _).symm.trans (single_dotProduct _ 1 i).symm).trans ?_
    rw [q, e, matrix_linear_mem_lem_2632, neg_eq_zero]
    refine (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans ((Submodule.span_le (p := LinearMap.ker
      (Matrix.toLinearMap₂' ℝ (matrix_linear_mem_lem_2370 D.L ℝ) (artinGaloisDef_1108 ℝ P *ᵥ Pi.single i 1)))).2 ?_ (st l))
    rintro _ ⟨m, rfl⟩
    refine (Matrix.toLinearMap₂'_apply' _ _ _).trans ?_
    have a := matrix_linear_le_lem_128 hx (artinGaloisDef_1108 ℝ P *ᵥ Pi.single i 1) (card_iff_lem_18 (b m))
    have a1 : c * ((artinGaloisDef_1108 ℝ P *ᵥ Pi.single i 1) ⬝ᵥ D.exp_norm_exists_lem_6 x *ᵥ artinGaloisDef_1108 ℝ P *ᵥ Pi.single i 1) ≤ χ i := by
      rw [← q]
      exact le_trans (mul_le_mul_of_nonneg_left (by simpa using le_abs_self _) c0.le) (w.2.2.1 i i)
    have a2 := (matrix_linear_eq_zero_lem_1240 hx).posSemidef.dotProduct_mulVec_nonneg (artinGaloisDef_1108 ℝ P *ᵥ Pi.single i 1)
    rw [star_trivial] at a2
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (artinGaloisDef_1108 ℝ P *ᵥ Pi.single i 1) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ card_iff_lem_18 (b m) = z :=
      ⟨(P.1 *ᵥ Pi.single i 1) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ b m, by
        rw [← s1, ← submodule_abs_exists_lem_46]; simp [card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrix_linear_mem_lem_2370, dotProduct, mulVec]⟩
    rw [hz] at a ⊢
    rw [div_mul_eq_mul_div, div_lt_one c0] at hi
    have a3 : (z : ℝ) ^ 2 < 1 := lt_of_mul_lt_mul_left (a := c) (by
      nlinarith [mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left (hb m) a2)) c0.le,
        mul_le_mul_of_nonneg_right a1 n0, w.2.1 i]) c0.le
    have polynomial_rings_le_lem_1128 : z ^ 2 < 1 := by exact_mod_cast a3
    exact_mod_cast (by nlinarith : z = 0)) j
  exact Real.abs_le_sqrt (by simpa [card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248] using this)
theorem submodule_exists_lem (V : MatrixLinearNs1520 n) : ∃ (s : ℕ) (z : Fin s → IsPolynomialRingsEqPred490 n ℤ), (∀ i, submoduleDef_248 (z i) ∈ V) ∧
    matrixLinearDef_666 V ≤ Submodule.span ℝ (Set.range fun i => card_iff_lem_18 (z i)) := by
  obtain ⟨s, t, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  choose d hd using fun i => IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (t i)
  choose z hz using hd
  have e : ∀ i, submoduleDef_248 (z i) = ((d i : ℤ) : ℚ) • t i := fun i => funext fun j => by simpa [submoduleDef_248] using hz i j
  refine ⟨s, z, fun i => e i ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ha
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i => (r i : ℝ) / ((d i : ℤ) : ℝ), funext fun j => ?_⟩
  simp only [card_iff_lem_18, e, matrix_linear_prop_of_prime_lem_26, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((d i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero (d i))
  field_simp
theorem submodule_eq_zero_lem_22 {a z : IsPolynomialRingsEqPred490 D.n ℝ} (ha : a ∈ matrixLinearDef_666 U) (hz : z ∈ matrixLinearDef_666 (D.cen U)) : ad D.L ℝ a *ᵥ z = 0 := by
  rw [matrix_eq_lem_1910, neg_eq_zero]
  refine submodule_mem_lem_98 (ad D.L ℝ z).mulVecLin ⊥ (fun b hb => ?_) ha
  rw [Submodule.mem_bot, mulVecLin_apply, matrix_eq_lem_1910, neg_eq_zero]
  refine submodule_mem_lem_98 (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 b)).mulVecLin ⊥ (fun w hw => ?_) hz
  have : ad D.L ℚ b *ᵥ w = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw b) hb
  rw [Submodule.mem_bot, mulVecLin_apply, matrix_eq_lem_2154, ← matrix_eq_lem_522, this]
  funext i; simp [matrix_linear_prop_of_prime_lem_26]
theorem matrix_linear_eq_lem_5012 (o : D.ArtinGaloisNs1668 (D.cen U) y) (h : x - y ∈ matrixLinearDef_666 U) {z : IsPolynomialRingsEqPred490 D.n ℝ} (hz : z ∈ matrixLinearDef_666 (D.cen U)) :
    matrixDef_210 D.L x *ᵥ z = matrixDef_210 D.L y *ᵥ z := by
  have e : ∀ z ∈ matrixLinearDef_666 (D.cen U), ad D.L ℝ x *ᵥ z = ad D.L ℝ y *ᵥ z := fun z hz => by
    rw [← sub_eq_zero, ← sub_mulVec, ← matrix_linear_eq_lem_7996]; exact submodule_eq_zero_lem_22 h hz
  simp only [matrixDef_210, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  rw [e z hz, e _ (matrix_linear_mem_lem_2298 o hz)]

theorem matrix_linear_eq_lem_4280 (s2 : MatrixLinearNs2372.CoreArithmeticNs2740) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (fd : F.IsAbsExistsPred124) : F.IsAbsLtPred10 := by
  intro D P c U y c0 o
  obtain ⟨⟨N, d⟩, -, ⟨a, ha, hz⟩, core_arithmetic_eq_lem_3926, -⟩ := core_arithmetic_le_lem_6338 D U y o
  obtain ⟨s, z, matrixMatrixDef_208, sp⟩ := submodule_exists_lem (D.cen U)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (sp hz)
  obtain ⟨B, hB⟩ := core_arithmetic_lt_lem_330 s2 P c0 (ν := ∑ i, |card_iff_lem_18 (z i) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ card_iff_lem_18 (z i)|) (by positivity)
  refine ((fd D P c N c0).image2 (fun U' (w : Fin s → IsPolynomialRingsEqPred490 D.n ℤ) => D.submoduleAbsDef U' (∑ i, r i • card_iff_lem_18 (P.1 *ᵥ w i)))
    (abs_le_lem_2318 B)).subset ?_
  rintro _ ⟨⟨γ, h, rfl⟩, _, ⟨x, hx, rfl⟩, matrix_linear_exists_lem_470⟩
  have hm : MatrixLinearNs2814 D.L (artinGaloisDef_1108 ℝ γ) := matrix_linear_eq_lem_11240 h
  have mvpolyPolyDef_720 : ∀ i, matrixDef_210 D.L (arithmeticAction γ x) *ᵥ card_iff_lem_18 (γ.1 *ᵥ z i) = artinGaloisDef_1108 ℝ γ *ᵥ matrixDef_210 D.L y *ᵥ card_iff_lem_18 (z i) := fun i => by
    rw [submodule_abs_exists_lem_46, show arithmeticAction γ x = artinGaloisDef_1108 ℝ γ *ᵥ x from rfl, hm.matrixDef_210 (matrix_linear_eq_lem_8980 γ).1, mulVec_mulVec, mul_assoc, (matrix_linear_eq_lem_8980 γ).2, mul_one,
      ← mulVec_mulVec, card_iff_lem_18, matrix_linear_eq_lem_5012 core_arithmetic_eq_lem_3926 hx.2 (matrix_linear_iff_lem_1258 (matrixMatrixDef_208 i))]
  refine ⟨_, ⟨matrix_linear_eq_lem_7278 h d, _, matrix_linear_exists_lem_470, (mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 h ((val_fld_3436 D U y o).1 x hx).1).1⟩, fun i => P⁻¹.1 *ᵥ γ.1 *ᵥ z i,
    hB _ matrix_linear_exists_lem_470 _ _ (fun i => ?_) fun i => ?_, ?_⟩
  · rw [matrix_linear_mem_lem_2632, mvpolyPolyDef_720, submodule_abs_exists_lem_46, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec _ (artinGaloisDef_1108 ℝ γ)ᵀ,
      mulVec_mulVec _ (_ * _) (artinGaloisDef_1108 ℝ γ), det_ne_zero_lem_166 h, ← matrix_linear_mem_lem_2632]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |card_iff_lem_18 (z i) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ card_iff_lem_18 (z i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · rw [mvpolyPolyDef_720]
    refine (Submodule.span_le (p := Submodule.comap (artinGaloisDef_1108 ℝ γ).mulVecLin
      (Submodule.span ℝ (Set.range fun l => card_iff_lem_18 (γ.1 *ᵥ z l))))).2 ?_ (sp (submodule_mem_lem_222 core_arithmetic_eq_lem_3926 (matrix_linear_iff_lem_1258 (matrixMatrixDef_208 i))))
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l, submodule_abs_exists_lem_46 _ _⟩
  · rw [(mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 h o).2.1]
    refine (closed_eq_lem_28 ?_).symm
    have : ∑ i, r i • card_iff_lem_18 (P.1 *ᵥ P⁻¹.1 *ᵥ γ.1 *ᵥ z i) = artinGaloisDef_1108 ℝ γ *ᵥ (y - a) := by
      rw [← hr, mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_mulVec _ P.1, Units.mul_inv, one_mulVec, submodule_abs_exists_lem_46, mulVec_smul]
    rw [this, mulVec_sub, show arithmeticAction γ y = artinGaloisDef_1108 ℝ γ *ᵥ y from rfl, sub_sub_cancel]
    exact matrix_linear_mem_lem_124 ha

theorem cont_exists_of_compact_lem_2 {K : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (kX : K ⊆ D.X) (IsNormNormLePred : IsCompact K) : ∃ c, 0 < c ∧ ∀ x ∈ K, D.PolynomialRingsNs6 1 c x := by
  have matrix_deriv_coeff_eq_lem : Continuous fun x : IsPolynomialRingsEqPred490 D.n ℝ => ad D.L ℝ x := (matrixDef_478 D.L ℝ).continuous_of_finiteDimensional
  have cm : Continuous D.exp_norm_exists_lem_6 := (continuous_const.mul (continuous_const.add ((matrix_deriv_coeff_eq_lem.pow 2).const_smul (2 : ℝ)))).neg
  obtain ⟨a, a0, ha⟩ := (IsNormNormLePred.prod (isCompact_sphere (0 : IsPolynomialRingsEqPred490 D.n ℝ) 1)).exists_forall_le'
    (f := fun p => p.2 ⬝ᵥ D.exp_norm_exists_lem_6 p.1 *ᵥ p.2) (a := 0)
    (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd)).continuousOn fun p hp =>
      (matrix_linear_eq_zero_lem_1240 (kX hp.1)).dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩)
  obtain ⟨B, hB⟩ := IsNormNormLePred.exists_bound_of_continuousOn (f := fun x i j => D.exp_norm_exists_lem_6 x i j) cm.continuousOn
  refine ⟨min (a / (D.n + 1)) (|B| + 1)⁻¹, by positivity, fun x hx => ⟨kX hx, fun _ => 1, ?_⟩⟩
  rw [show (1 : matrixLinearDef_768 D.n).1.map (Int.cast : ℤ → ℝ) = 1 from matrix_eq_lem_1670, transpose_one, one_mul, mul_one]
  refine ⟨(conjTranspose_eq_transpose_of_trivial _).symm.trans (matrix_linear_eq_zero_lem_1240 (kX hx)).1, fun _ => one_pos, fun i j => ?_,
    fun m => ?_⟩
  · have : |D.exp_norm_exists_lem_6 x i j| ≤ |B| + 1 := (((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => D.exp_norm_exists_lem_6 x i j) i)).trans
      ((hB x hx).trans (le_abs_self B))).trans (lt_add_one _).le
    exact (mul_le_mul (min_le_right _ _) this (abs_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  · by_cases m0 : m = 0
    · simp [m0]
    have p := norm_pos_iff.2 m0
    have := ha (x, ‖m‖⁻¹ • m) ⟨hx, by simp [norm_smul, p.ne']⟩
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos p p)] at this
    have s : ∑ i, 1 * m i ^ 2 ≤ (D.n + 1) * (‖m‖ * ‖m‖) :=
      (Finset.sum_le_card_nsmul _ _ (‖m‖ * ‖m‖) fun i _ => by
        rw [one_mul, ← sq_abs, sq]; exact mul_self_le_mul_self (abs_nonneg _) (norm_le_pi_norm m i)).trans (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith)
    refine (mul_le_mul (min_le_left _ _) s (by positivity) (by positivity)).trans (le_trans (le_of_eq ?_) this)
    field_simp
theorem polynomial_rings_iff_lem_290 (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (o : D.ArtinGaloisNs1668 U y)
    (f : ∀ K ⊆ D.X, IsCompact K → (D.IsAbsExistsPred210 (D.submoduleAbsDef U y) K).Finite) {U' : MatrixLinearNs1520 D.n} (o' : D.ArtinGaloisNs1668 U' x) {O : Set (IsPolynomialRingsEqPred490 D.n ℝ)}
    (op : IsOpen O) (val_mem_fld : x ∈ O) (p : matrixLinearDef_768 D.n → Prop) (a : ∀ γ, p γ → IsMatrixLinearEqPred634 D.L D.y₀ γ)
    (h : ∀ v ∈ O ∩ D.submoduleAbsDef U' x, ∃ γ, p γ ∧ v ∈ arithmeticAction γ '' D.submoduleAbsDef U y) : ∃ γ, p γ ∧ D.submoduleAbsDef U' x ⊆ arithmeticAction γ '' D.submoduleAbsDef U y := by
  obtain ⟨_, ⟨-, γ, b, rfl⟩, c⟩ := (val_fld_3436 D U' x o').2.2 _ _ (op.inter Metric.isOpen_ball) ⟨val_mem_fld, Metric.mem_ball_self one_pos⟩
    ((f _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right (ch D).2.2.1)).subset
      (Set.sep_subset _ fun Z => ∃ γ, p γ ∧ Z = arithmeticAction γ '' D.submoduleAbsDef U y))
    (by rintro _ ⟨-, γ, b, rfl⟩; exact ⟨_, _, (mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 (a γ b) o).1, (mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 (a γ b) o).2.1⟩) fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨γ, b, c⟩ := h v ⟨core_arithmetic_eq_lem_15176.1.1, core_arithmetic_eq_lem_15176.2⟩
      exact ⟨_, ⟨⟨⟨γ, a γ b, rfl⟩, v, c, Metric.ball_subset_closedBall core_arithmetic_eq_lem_15176.1.2, core_arithmetic_eq_lem_15176.2.1⟩, γ, b, rfl⟩, c⟩
  exact ⟨γ, b, c⟩
theorem compact_subset_lem (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (IsProdLePred14 : F.IsAbsLtPred10) : F.IsCompactExistsPred := by
  intro D U y o
  have f : ∀ K ⊆ D.X, IsCompact K → (D.IsAbsExistsPred210 (D.submoduleAbsDef U y) K).Finite := fun K a b =>
    let ⟨c, c0, h⟩ := cont_exists_of_compact_lem_2 a b
    (IsProdLePred14 D 1 c U y c0 o).subset fun _ m => ⟨m.1, m.2.mono (Set.inter_subset_inter_right _ h)⟩
  exact ⟨f, fun M U' y' o' s => polynomial_rings_iff_lem_290 lv val_fld_3436 complex_analytic_eq_lem_634 ch o f o' isOpen_univ trivial (· ∈ D.core_arithmetic_eq_of_matrix_lem_476 M)
    (fun γ h => (((lv D M).1 γ).1 h).1) fun v core_arithmetic_eq_lem_15176 => let ⟨γ, a, w, b, e⟩ := s core_arithmetic_eq_lem_15176.2; ⟨γ, a, w, b, e.symm⟩⟩
theorem matrix_linear_mem_lem_902 (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) : F.IsLinearRecurrenceExistsPred8 := by
  rintro D U y O o op ⟨x, val_mem_fld, hx⟩
  by_contra ne
  have artinGaloisDef_260 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, IsMatrixLinearEqPred634 D.L D.y₀ γ := fun γ h => (((lv D 3).1 γ).1 h).1
  obtain ⟨o', em⟩ := (val_fld_3436 D U y o).1 x hx
  obtain ⟨γ, ⟨a, b⟩, c⟩ := polynomial_rings_iff_lem_290 lv val_fld_3436 complex_analytic_eq_lem_634 ch o (matrix_linear_le_lem_842 D U y o).1 o' op val_mem_fld
    (fun γ => γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ arithmeticAction γ '' D.submoduleAbsDef U y ≠ D.submoduleAbsDef U y) (fun γ h => artinGaloisDef_260 γ h.1) fun v core_arithmetic_eq_lem_15176 => by
      rw [closed_eq_lem_28 hx.2] at core_arithmetic_eq_lem_15176
      by_contra z
      refine ne ⟨v, core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2, fun γ a m => by_contra fun e => z ⟨γ⁻¹, ⟨inv_mem a, fun e' => e ?_⟩, _, m, ?_⟩⟩
      · conv_lhs => rw [← e', Set.image_image]
        simp only [← core_arithmetic_eq_lem_24950, mul_inv_cancel, core_arithmetic_eq_lem_248, Set.image_id']
      · rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248]
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 (artinGaloisDef_260 γ a) o
  rw [t2] at b c
  have m := c (matrix_linear_mem_lem_1500 hx.1)
  obtain ⟨polynomial_rings_le_lem_1078, e2⟩ := (val_fld_3436 D _ _ t1).1 x m
  rw [← closed_eq_lem_28 m.2] at b c
  exact b ((((val_fld_3436 D U x o').2.1 _ polynomial_rings_le_lem_1078 c).2 (by rw [e2, matrix_linear_le_lem_2088, em])).symm.trans (closed_eq_lem_28 hx.2))
end WittSubspaceNs26

end PureShimura
