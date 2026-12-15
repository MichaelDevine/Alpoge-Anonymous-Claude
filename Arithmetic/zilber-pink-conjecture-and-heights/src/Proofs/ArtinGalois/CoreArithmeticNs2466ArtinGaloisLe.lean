import Proofs.CoreArithmetic.CoreArithmeticNs2466MatrixLinearEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.CoreArithmeticNs2466
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.K PureShimura.CoreArithmeticNs1968.Q Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 val_iff_lem_8)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open W (CombinatoricsGraphNs186 CoreArithmeticNs6 IsMatrixPrimeNormExistsPred4 CombinatoricsGraphNs12)
open MatrixLinearNs1772.Q (polynomial_rings_prop_lem_1936 matrix_linear_le_of_matrix_lem_72 mvpoly_poly_tot_deg_exists_lem_6)
variable {D : PolynomialRingsNs280} {p N : ℕ} {α : CoreArithmeticNs1920 D.n ℚ}

theorem artin_galois_le_lem_3288 (v : ArtinGaloisNs2550 p) {A κ κ' : Type} [Fintype κ] [Fintype κ'] {X : Set A} {B : ℝ} {d : ℂ} {w w' : ℕ} {a : A → κ → ℂ} {b : A → κ' → ℂ}
    (h : ∀ i, CombinatoricsGraphNs12 X B w' (fun y => d * a y i ^ w) b) (polynomial_rings_lt_lem_158 : 0 < w) (abelianHeightsDef_260 : 0 < w') {y} (m : y ∈ X) :
    v.ν d * (⨆ i, v.ν (a y i)) ^ w ≤ (⨆ i, v.ν (b y i)) ^ w' := by
  have n := pow_nonneg (_root_.Real.iSup_nonneg fun i => v.ν.nonneg (b y i)) w'
  cases isEmpty_or_nonempty κ
  · rwa [_root_.Real.iSup_of_isEmpty, zero_pow polynomial_rings_lt_lem_158.ne', mul_zero]
  obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v.ν (a y i))
  rw [← e, ← map_pow, ← map_mul]
  by_cases z : b y = 0
  · obtain ⟨P, -, -, r, l⟩ := h i
    have := l (.refl ℂ) _ _ (r y m)
    rw [z, norm_zero, zero_pow abelianHeightsDef_260.ne', mul_zero] at this
    rwa [show d * a y i ^ w = 0 from norm_le_zero_iff.1 this, map_zero]
  · exact matrix_linear_le_of_matrix_lem_72 v (polynomial_rings_prop_lem_1936 (h i) m) z
theorem det_dvd_lem (v : ArtinGaloisNs2550 p) {κ : Type} (s : ℂ) (z : κ → ℂ) : ⨆ i, v.ν ((s • z) i) = v.ν s * ⨆ i, v.ν (z i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, _root_.Real.mul_iSup_of_nonneg (v.ν.nonneg s)]
theorem complexAnalyticDef_134 (h : ArtinGaloisNs3002 D D N α) : IsMatrixPrimeNormExistsPred4 D D α N ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) ∧ ∀ i j, (α i j).den ∣ N := by
  have d : ∀ i j, (α i j).den ∣ N := fun i j => by
    have := Rat.den_dvd (N * α i j).num N
    rwa [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 (artin_galois_iff_lem_806.2 (complex_analytic_iff_lem_66.1 h).2.2.2.2.1 i j), Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h.1.ne'), Int.natCast_dvd_natCast] at this
  exact ⟨⟨⟨N, h.1, le_rfl, d⟩, (core_arithmetic_eq_lem_7758 h).1, h.2.1.1, h.2.1.2, by push_cast; omega, fun v _ => Submodule.subset_span
    ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, mulVec_mulVec, core_arithmetic_eq_lem_13728 h, one_mulVec]⟩⟩, d⟩
theorem tensorPower {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : b * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  have k : ∀ a : ℕ, (a : ℝ) + 1 ≤ t ^ a := fun a => by
    linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
  rw [pow_add, pow_mul]
  refine mul_le_mul (by linarith [k b]) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  nlinarith [k a, a.cast_nonneg (α := ℝ)]
theorem mvpolyPolyDef_18 (v : ArtinGaloisNs2550 p) (σ : ℂ ≃+* ℂ) : ∃ v' : ArtinGaloisNs2550 p, ∀ a, v'.ν a = v.ν (σ a) :=
  ⟨⟨v.ν.comp (f := σ.toRingHom) σ.injective, σ.trans (v.σ.trans σ.symm), fun a b => (congrArg v.ν (map_add σ a b)).trans_le (v.sum_le_lem_288 _ _),
    ⟨v.hp.1, (congrArg v.ν (map_natCast σ p)).trans v.hp.2⟩, fun a => ⟨(congrArg v.ν (σ.apply_symm_apply _)).trans (v.fr _).1, fun h =>
      (congrArg v.ν (show σ (σ.symm (v.σ (σ a)) - a ^ p) = _ by rw [map_sub, map_pow, σ.apply_symm_apply]; rfl)).trans_lt ((v.fr _).2 h)⟩⟩,
    fun _ => rfl⟩

theorem matrix_linear_le_lem_2156 (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (sl : MatrixLinearNs806.SL) (abs_lt_lem_418 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (hasDerivDef_8 : MatrixLinearNs1772.CardCoeffStruct2) :
    IsArtinGaloisEqPred2156 := fun S mvpolyPolyDef_720 nm' fn cr norm_sum_eq_lem_28 D IsCoreArithmeticExistsPred526 convex_measure_eq_lem_564 => by
  have cs := cr D IsCoreArithmeticExistsPred526 convex_measure_eq_lem_564
  obtain ⟨c, r, z, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 D cs D.n
  obtain ⟨_, _, _, _, _, _, _, _, matrix_linear_eq_lem_14106⟩ := cs
  have mvpoly_poly_eq_lem_1986 := (complexAnalyticDef_134 (matrix_iff_lem_14 (D := D) (Nat.succ_pos ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 2)))).1
  obtain ⟨⟨w₀, em, IsSchemesCurvesNeZeroPred10⟩, -, t⟩ := mvpolyPolyDef_720 D 1 _ 3 matrix_linear_eq_lem_14106.cut.matrix_linear_eq_lem_14106.1 le_rfl mvpoly_poly_eq_lem_1986 three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨w, w', polynomial_rings_lt_lem_158, abelianHeightsDef_260, -, t⟩ := t D 1 3 matrix_linear_eq_lem_14106.cut.matrix_linear_eq_lem_14106.1 mvpoly_poly_eq_lem_1986 three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨ρ, d₀, k', B₀, IsCoreArithmeticExistsPred468, d0, linear_recurrence_eq_lem_476, u1, core_arithmetic_eq_lem_20322⟩ := hasDerivDef_8 D _ _ w₀ _ _ (mvpoly_poly_exists_of_ideal_prime_lem artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 _) em IsSchemesCurvesNeZeroPred10
  replace IsSchemesCurvesNeZeroPred10 := IsSchemesCurvesNeZeroPred10.1
  clear em mvpolyPolyDef_720
  generalize S.C D = C at *
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := poly_exists_lem_24 cn fn nm' (polynomial_rings_le_lem_340 wt)
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl)
    exacts [matrix_linear_mem_lem_1776.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral])
  generalize hn : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) = n
  refine ⟨2 * k' * (n + 1) + d₀ + 2 + ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 + 1) * c, fun p _ v j l => ⟨k, polynomial_rings_le_lem_340 wt, fun β h y m y' m' => ?_⟩⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have core_arithmetic_ne_zero_lem_70 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := tensorPower (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) (2 * k' * (n + 1) + d₀ + 2) c
  have hB : (((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 : ℕ) + _root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ ((j * p + 2 : ℝ) + ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (_root_.Real.log_natCast_nonneg _)) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have WittSubspaceNs1172 : 1 ≤ ((j * p + 2 : ℝ) + ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) one_le_two) (Nat.cast_nonneg _))
  replace d2 := W.MatrixLinearNs852.mono d2 hB
  generalize ((j * p + 2 : ℝ) + _) ^ c = B at num d2 WittSubspaceNs1172
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ IntermediateField.adjoin ℚ {ζ, C.ζ 3}, σ x = x) ∧ _root_.Real.exp (-(n * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := mvpoly_poly_tot_deg_exists_lem_6 aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    rw [hn] at this; linarith
  obtain ⟨v', core_arithmetic_eq_lem_15176⟩ := mvpolyPolyDef_18 v σ
  obtain ⟨α, a, submoduleDef_184⟩ := matrix_linear_ne_zero_lem_38 σ.symm _ β (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inl rfl))).symm)
    (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inr rfl))).symm) h
  obtain ⟨x, q, e⟩ := submoduleDef_184 y m
  obtain ⟨x', q', e'⟩ := submoduleDef_184 y' m'
  obtain ⟨J, matrix_eq_zero_lem_168, t1, t2⟩ := t α (complexAnalyticDef_134 a).1 (complexAnalyticDef_134 a).2
  obtain ⟨A, hA⟩ := IsMvpolyPolyCardExistsPred10 (v := v') cn sl norm_sum_eq_lem_28 wt a
  have sum_eq_lem_1310 : ∀ x ∈ D.X, val_iff_lem_8 C v' x ^ w₀ = (v'.ν ρ * ⨆ i, v'.ν (z D 3 x i)) ^ k' := fun x q => by
    have core_arithmetic_le_lem_4728 := artin_galois_le_lem_3288 v' u1 linear_recurrence_eq_lem_476 IsSchemesCurvesNeZeroPred10 q
    have core_arithmetic_le_lem_2850 := artin_galois_le_lem_3288 v' core_arithmetic_eq_lem_20322 IsSchemesCurvesNeZeroPred10 linear_recurrence_eq_lem_476 q
    rw [derivDef_100 v' d0 (by omega), one_mul, det_dvd_lem] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
    exact core_arithmetic_le_lem_2850.antisymm core_arithmetic_le_lem_4728
  have o : (v'.ν d ^ k') ^ 2 * submoduleAbsDef_18 C k α x v' ^ (w₀ * w) ≤ submoduleAbsDef_18 C k α x' v' ^ (w₀ * w) := IsSubmoduleAbsExistsPred20 (C := C) (v := v') abs_lt_lem_418
    (f := fun y => ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.detDef_26 (coeff_deg_sum_mem_lem α) y ^ (k * (w₀ * w)))) ((PolynomialRingsNs1568.K.submoduleMatrixDef D).smul_mem ((PolynomialRingsNs1568.K.submoduleMatrixDef D).mul_mem
      ((PolynomialRingsNs1568.K.submoduleMatrixDef D).pow_mem matrix_eq_zero_lem_168 _) ((PolynomialRingsNs1568.K.submoduleMatrixDef D).pow_mem (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn _).1 _)) _) (R := fun y => submoduleAbsDef_18 C k α y v' ^ (w₀ * w)) (A := A ^ (w₀ * w))
    (e := w₀ * w) (e' := w₀ * w') (pow_pos (v'.ν.pos d1) _) (fun y m => by
      have r := core_arithmetic_le_lem_1124 (C := C) (k := k) (v := v') cn a m
      have core_arithmetic_le_lem_4728 := artin_galois_le_lem_3288 v' t1 polynomial_rings_lt_lem_158 abelianHeightsDef_260 m
      have core_arithmetic_le_lem_2850 := artin_galois_le_lem_3288 v' t2 abelianHeightsDef_260 polynomial_rings_lt_lem_158 m
      rw [det_dvd_lem] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
      have n1 := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 y i)
      have polynomial_rings_not_lem_24 := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 (W.coreArithmeticDef_224 α y) i)
      have convexMeasureDef_106 := v'.ν.pos IsCoreArithmeticExistsPred468
      have polynomial_rings_le_lem_1608 := v'.ν.pos (polynomial_rings_ne_zero_lem_182 cn a m).1
      have polynomial_rings_le_lem_1756 := (fin_place_log_lt_lem (C := C) v' m).1
      have e1 : v'.ν (ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.detDef_26 (coeff_deg_sum_mem_lem α) y ^ (k * (w₀ * w)))) * submoduleAbsDef_18 C k α y v' ^ (w₀ * w) *
          val_iff_lem_8 C v' y ^ (w₀ * w) = v'.ν ρ ^ (k' * w') * ((v'.ν (J y) * ⨆ i, v'.ν (z D 3 (W.coreArithmeticDef_224 α y) i)) ^ w) ^ k' := by
        rw [submoduleAbsDef_18, div_pow, pow_mul (val_iff_lem_8 C v' (mvpoly_poly_eq_lem_4 α y)), show val_iff_lem_8 C v' (mvpoly_poly_eq_lem_4 α y) ^ w₀ = _ from sum_eq_lem_1310 (W.coreArithmeticDef_224 α y) (a.2.1.2 y m)]
        simp only [map_mul, map_div₀, map_pow, mul_pow, ← pow_mul]
        field_simp
        ring
      rw [e1, pow_mul (val_iff_lem_8 C v' y) w₀ w', sum_eq_lem_1310 y m]
      refine ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, ?_, ?_⟩
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) core_arithmetic_le_lem_4728 k') (pow_pos convexMeasureDef_106 (k' * w')).le using 1 <;> ring
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) core_arithmetic_le_lem_2850 k') (pow_pos convexMeasureDef_106 (k' * w')).le using 1; ring) q q'
  have r1 := IsMvpolyPolyCoeffNeZeroPred (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [core_arithmetic_eq_lem_15176, ← e, σ.apply_symm_apply]
  have r2 := IsMvpolyPolyCoeffNeZeroPred (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [core_arithmetic_eq_lem_15176, ← e', σ.apply_symm_apply]
  have matrix_linear_le_lem_238 := core_arithmetic_le_lem_1124 (C := C) (k := k) (v := v') cn a q'
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 + 1) * c) * (v'.ν d ^ k') ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans core_arithmetic_ne_zero_lem_70) _)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (core_arithmetic_eq_lem_15176 d).symm) k') 2) (by positivity)
      (by positivity))
    rw [← pow_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    nlinarith [mul_le_mul_of_nonneg_left WittSubspaceNs1172 (k'.cast_nonneg (α := ℝ)), mul_nonneg (d₀.cast_nonneg (α := ℝ)) (zero_le_one.trans WittSubspaceNs1172)]
  have PolynomialRingsNs244 := one_le_pow₀ (n := (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 + 1) * c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at matrix_linear_mem_of_mvpoly_poly_lem_134 PolynomialRingsNs244 ⊢
  have fin : submoduleAbsDef_18 C k α x v' ≤ P * submoduleAbsDef_18 C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos IsSchemesCurvesNeZeroPred10 polynomial_rings_lt_lem_158).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (core_arithmetic_le_lem_1124 cn a q) _).le matrix_linear_mem_of_mvpoly_poly_lem_134).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ PolynomialRingsNs244 (mul_pos IsSchemesCurvesNeZeroPred10 polynomial_rings_lt_lem_158).ne') o (mul_pos (pow_pos (pow_pos (v'.ν.pos d1) _) _) (pow_pos (core_arithmetic_le_lem_1124 cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans PolynomialRingsNs244))
  rwa [submoduleAbsDef_18, submoduleAbsDef_18, ← mul_div_assoc, div_le_div_iff₀ (norm_lt_lem cn h m) (norm_lt_lem cn h m'), mul_assoc P] at this

end PureShimura.CoreArithmeticNs1968.CoreArithmeticNs2466
