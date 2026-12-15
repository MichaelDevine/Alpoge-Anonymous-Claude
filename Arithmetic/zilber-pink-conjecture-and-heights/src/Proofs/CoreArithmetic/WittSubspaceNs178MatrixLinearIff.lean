import Proofs.CoreArithmetic.WittSubspaceNs178CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs1196CoreArithmeticExists
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLePart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.WittSubspaceNs178
open PureShimura Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740.A PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332 Function
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 deriv_eq_zero_lem coreArithmeticDef_224)
open CoreArithmeticNs3740 (matrixMatrixDef_106 CoreArithmeticStepNs2 ConvexMeasureCellNs8 ArtinGaloisStruct496)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 polynomial_rings_mem_lem_578)
open ArtinGaloisNs2270 (IsIdealAbsExistsPred IsAbelianHeightsLePred24 tensorPower core_arithmetic_le_lem_90 linear_recurrence_eq_zero_of_submodule_matrix_lem_4)
variable {F : ℕ → ℕ} {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {N : ℕ} {v : CoreArithmeticNs1920 D.n ℤ}

theorem matrix_linear_iff_of_submodule_lem_24 (p : φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * (φ * ψ) = φᵀ * matrix_linear_mem_lem_2370 D.L ℚ) (MatrixLinearNs996 : 0 < N) (e : v.map (Int.cast : ℤ → ℚ) = (N : ℚ) • (φ * ψ)) {η : matrixLinearDef_768 D.n}
    (a : IsMatrixLinearEqPred634 D.L D.y₀ η) : D.MatrixLinearNs80 ((matrixDef_496 φ).map (matrixMatrixDef_106 η).mulVecLin) N (η.1 * v * η⁻¹.1) := ⟨MatrixLinearNs996, fun x => by
  rw [show submoduleDef_248 ((η.1 * v * η⁻¹.1) *ᵥ x) = (matrixMatrixDef_106 η * (N : ℚ) • (φ * ψ) * matrixMatrixDef_106 η⁻¹) *ᵥ submoduleDef_248 x from funext fun i =>
    ((Int.castRingHom ℚ).map_mulVec _ _ i).trans (by rw [Matrix.map_mul, Matrix.map_mul, ← e]; rfl)]
  refine ⟨⟨_, ⟨(N : ℚ) • ψ *ᵥ matrixMatrixDef_106 η⁻¹ *ᵥ submoduleDef_248 x, trivial, rfl⟩, ?_⟩, ?_⟩
  · simp only [mulVecLin_apply, ← mulVec_mulVec, smul_mulVec, mulVec_smul]
  rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
  exact matrix_linear_eq_zero_lem_1342 (artinGaloisDef_98 η).1 (det_ne_zero_lem_166 a) matrix_eq_zero_lem_248 p _ _ w⟩

theorem core_arithmetic_eq_lem_2456 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (tensorKronecker : ArtinGaloisStruct496) (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) (red : PureShimura.IsArtinGaloisExistsPred504) (IsProdLePred14 : PureShimura.F.IsAbsLtPred10) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (bp : CombinatoricsGraphNs1064.IsTensorLiouvilleExistsPred30) (sl : CombinatoricsGraphNs1064.IsSumEventuallyPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred)
    (fg : MatrixLinearNs1676.IsNormExistsPred60) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (g : PolynomialRingsNs712 F) (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504 F) : WittSubspaceStruct140 F := fun H D φ R zmodZmodDef_122 h_step_hyp_36044 s' s sq b em B t M lv => by
  obtain ⟨h, e0, -⟩ := matrix_linear_eq_zero_lem_1542 s' s b
  obtain ⟨j, ideal_zmod_eventually_lem, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := core_arithmetic_ne_zero_of_matrix_lem_14 cn tensorKronecker sum_eq_lem_2258 red IsProdLePred14 h_step_hyp_5834 bp sl coreArithmeticDef_1672 fg MatrixLinearNs1676.CoreArithmeticNs1196.schemes_curves_eq_of_prime_lem_6 D H φ R R s s' b
  have e1 := (Nat.div_le_self D.n H.n).trans h_step_hyp_36044.2.1.1
  generalize D.n / H.n = e at h e0 mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 prop_fld_68 e1
  have n0 : (matrix_linear_mem_lem_2370 H.L ℤ).det ≠ 0 := fun z => det_ne_zero_lem_14 (R := ℚ) H.mem (((Int.castRingHom ℚ).map_det (matrix_linear_mem_lem_2370 H.L ℤ)).symm.trans (by rw [z, map_zero]))
  have hq := core_arithmetic_exists_lem_52 sq
  obtain ⟨ψ, i, p, hd⟩ := matrix_det_mem_lem_20 (κ := matrix_linear_mem_lem_2370 D.L ℤ) e0 n0 (Matrix.map_injective (Rat.cast_injective (α := ℝ)) (show submoduleMatrixMatrixDef_2 _ = submoduleMatrixMatrixDef_2 _ by
    have k : ∀ D : PolynomialRingsNs280, submoduleMatrixMatrixDef_2 ((matrix_linear_mem_lem_2370 D.L ℤ).map (Int.cast : ℤ → ℚ)) = matrix_linear_mem_lem_2370 D.L ℝ := fun _ => Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [matrix_eq_lem_2850, matrix_eq_lem_2850, k]
    exact h.matrix_linear_mem_lem_2370.trans (by rw [← k]; ext; simp [submoduleMatrixMatrixDef_2]))) hq
  have t1 := g.mono t
  have t2 := t1.trans (abs_eq_lem_1510 g _)
  have t0 := (abs_eq_lem_1510 g R).trans t2
  have abs_lt_lem_418 : ContainsSpecialLinear (F (F B)) := zmodZmodDef_122.1.trans t0
  have h_step_hyp_59176 := (toF g (ArtinGaloisNs2270.det_le_lem_40 zmodZmodDef_122.1 ⟨zmodZmodDef_122.2.1.1, fun i k m => Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le (zmodZmodDef_122.2.1.2 i k m))⟩)).trans t2
  have witt_subspace_eq_lem_336 : R.factorial ≤ F (F B) := (toF g (j := 1) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 zmodZmodDef_122.1 (j := 0) le_rfl)).trans t2
  have WittSubspaceWeightNs10 : e * (matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs ^ 2 * R.factorial * R.factorial ≤ A 4 (F (F B)) :=
    core_arithmetic_le_lem_90 abs_lt_lem_418 (core_arithmetic_le_lem_90 abs_lt_lem_418 (core_arithmetic_le_lem_90 abs_lt_lem_418 (IsIdealAbsExistsPred (e1.trans t0)) (tensorPower abs_lt_lem_418 (j := 0) h_step_hyp_59176 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by omega)))) (IsIdealAbsExistsPred witt_subspace_eq_lem_336)) (IsIdealAbsExistsPred witt_subspace_eq_lem_336)
  have MatrixLinearNs996 := mul_pos (mul_pos (mul_pos e0 (pow_pos (Int.natAbs_pos.2 n0) 2)) R.factorial_pos) R.factorial_pos
  generalize e * (matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs ^ 2 * R.factorial = d at hd MatrixLinearNs996 WittSubspaceWeightNs10
  generalize R.factorial = q at hq MatrixLinearNs996 WittSubspaceWeightNs10
  choose v core_arithmetic_eq_lem_15176 using fun a c => Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hq a u) (hd u c))
  replace core_arithmetic_eq_lem_15176 : (of v).map (Int.cast : ℤ → ℚ) = ((d * q : ℕ) : ℚ) • (φ * ψ) := Matrix.ext fun a c => (core_arithmetic_eq_lem_15176 a c).trans (by
    simp only [Matrix.smul_apply, mul_apply, smul_eq_mul, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨L, hL⟩ : ∃ L, 2 * (F (F R) * (d * q) ^ 2) + 1 = L := ⟨_, rfl⟩
  have L1 : L ≤ A 8 (F (F B)) := hL.ge.trans (ArtinGaloisNs2270.ad abs_lt_lem_418 (core_arithmetic_le_lem_90 abs_lt_lem_418 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by omega))
    (core_arithmetic_le_lem_90 abs_lt_lem_418 (IsIdealAbsExistsPred (g.mono t1)) (tensorPower abs_lt_lem_418 WittSubspaceWeightNs10 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by omega))))) (IsAbelianHeightsLePred24 abs_lt_lem_418 (by omega)))
  have MatrixLinearNs328 : M * L * (d * q) ≤ A 10 (F (F B)) := core_arithmetic_le_lem_90 abs_lt_lem_418 (core_arithmetic_le_lem_90 abs_lt_lem_418 (IsIdealAbsExistsPred (lv.2.2.trans ((abs_eq_lem_1510 g _).trans (abs_eq_lem_1510 g _)))) L1) (ArtinGaloisNs2270.up WittSubspaceWeightNs10)
  have M0 := mul_pos (mul_pos lv.1 (show 0 < L by omega)) MatrixLinearNs996
  have LinearRecurrenceNs110 := (lv.2.1.mul_right L).mul_right (d * q)
  have f2 : ∀ {a j}, a ≤ A j (F (F B)) → j ≤ 18 → a ≤ F (F (F (F B))) := fun u w => u.trans ((core_arithmetic_le_lem_4240 w _).trans (card_abs_le_lem_6 g 2 _))
  have linear_recurrence_eq_lem_360 : ∀ B, A 9 (F (F (F (F (F B))))) ≤ IsCombinatoricsGraphLePred60 F B := fun B => (g.le _).trans (polynomial_rings_le_lem_860 g (j := 6) (k := 99) (by omega) B)
  obtain ⟨w, r, z, E, V⟩ := em _ (f2 (j := 0) t0 (by omega)) _ ⟨M0, LinearRecurrenceNs110, f2 MatrixLinearNs328 (by omega)⟩
  obtain ⟨q', q0, core_arithmetic_exists_lem_182, mvpoly_poly_le_of_submodule_lem⟩ := MatrixLinearNs1676.CoreArithmeticNs1196.core_arithmetic_exists_of_matrix_det_lem D H φ _ s s' ⟨MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_eq_lem_4126 b.1 t0, b.2.1, b.2.2.1, b.2.2.2.1,
    b.2.2.2.2.1.trans (Nat.cast_le.2 t0), b.2.2.2.2.2⟩ ((Int.natCast_natAbs _).symm.trans_le (Nat.cast_le.2 h_step_hyp_59176))
  replace mvpoly_poly_le_of_submodule_lem := fun γ m => (mvpoly_poly_le_of_submodule_lem _ γ m).imp fun _ u => And.intro (core_arithmetic_le_lem_6248 (dvd_mul_left (M * L * (d * q)) 3) u.1) u.2
  have l := MatrixLinearNs1676.MatrixLinearNs2118.polynomial_rings_prop_lem_952 (D := H) (mul_pos M0 q0) (LinearRecurrenceNs110.mul_right q')
  have l' := Subgroup.relIndex_dvd_of_le_left (H.core_arithmetic_eq_of_matrix_lem_476 3) (show _ ≤ polynomialRingsDef_2 (CombinatoricsGraphNs618 φ) (H.core_arithmetic_eq_of_matrix_lem_476 M) (D.core_arithmetic_eq_of_matrix_lem_476 (M * L * (d * q))) from fun γ m =>
    diff_on_diff_norm_iff_lem.2 ⟨core_arithmetic_le_lem_6248 (((dvd_mul_right M L).mul_right _).mul_right q') m, mvpoly_poly_le_of_submodule_lem γ m⟩)
  have core_arithmetic_le_lem_4402 : ContainsSpecialLinear (F (F (F (F (F B))))) := (f2 (j := 0) abs_lt_lem_418 (by omega)).trans (abs_eq_lem_1510 g _)
  have hh : H.Hom D φ := ⟨b.2.2.1, b.2.2.2.1⟩
  have matrix_linear_ne_zero_lem_334 : q' ≤ A 2 (F (F B)) := core_arithmetic_exists_lem_182.trans (tensorPower abs_lt_lem_418 (ArtinGaloisNs2270.ad abs_lt_lem_418 (j := 0) le_rfl (IsAbelianHeightsLePred24 abs_lt_lem_418 (by omega))) (IsAbelianHeightsLePred24 abs_lt_lem_418 (by omega)))
  have v1 : (M * L * (d * q) * q') ^ H.n ^ 2 ≤ A 12 (F (F B)) :=
    tensorPower abs_lt_lem_418 (core_arithmetic_le_lem_90 abs_lt_lem_418 MatrixLinearNs328 (ArtinGaloisNs2270.up matrix_linear_ne_zero_lem_334)) (tensorPower abs_lt_lem_418 (j := 10) (IsIdealAbsExistsPred (zmodZmodDef_122.2.1.1.trans t0)) (IsAbelianHeightsLePred24 abs_lt_lem_418 (by omega)))
  have v2 : e * w + r ≤ A 9 (F (F (F (F (F B))))) := ArtinGaloisNs2270.ad core_arithmetic_le_lem_4402 (core_arithmetic_le_lem_90 core_arithmetic_le_lem_4402 (j := 7) (IsIdealAbsExistsPred ((f2 (j := 0) (e1.trans t0) (by omega)).trans
    (abs_eq_lem_1510 g _))) (IsIdealAbsExistsPred (le_of_add_le_left E.pos.2.2.2.2))) (IsIdealAbsExistsPred (le_of_add_le_right E.pos.2.2.2.2))
  refine ⟨polynomialRingsDef_2 (CombinatoricsGraphNs618 φ) (H.core_arithmetic_eq_of_matrix_lem_476 M) (D.core_arithmetic_eq_of_matrix_lem_476 (M * L * (d * q))), fun _ m => (diff_on_diff_norm_iff_lem.1 m).1, e * w, r, fun y => j y ^ w • z (submoduleMatrixMatrixDef_2 φ *ᵥ y),
    ⟨⟨fun _ m => core_arithmetic_le_lem_6248 lv.2.1 (diff_on_diff_norm_iff_lem.1 m).1, Nat.pos_of_dvd_of_pos l' l.2.1, ((Nat.le_of_dvd l.2.1 l').trans l.2.2).trans
      ((IsIdealAbsExistsPred ((f2 v1 (by omega)).trans (abs_eq_lem_1510 g _))).trans (linear_recurrence_eq_lem_360 B))⟩, v2.trans (linear_recurrence_eq_lem_360 B), fun B' u y c => ?_⟩,
    ⟨fun i => matrix_linear_eq_lem_2540.2 (And.intro (core_arithmetic_eq_lem_9840 _ _ w _ LinearRecurrenceNs110 mvpoly_poly_le_of_submodule_lem (E.polynomial_rings_iff_lem_218 i)).1 fun γ m y hy => (diff_on_diff_norm_iff_lem.1 m).2.elim fun δ k =>
      mvpolyPolyDef_950 _ w _ LinearRecurrenceNs110 (E.polynomial_rings_iff_lem_218 i) δ k.1 _ γ (diff_on_diff_norm_iff_lem.1 m).1 k.2 y hy), mul_pos e0 E.pos.2.2.2.1, fun k f c =>
        abs_le_of_matrix_lem_4 (prop_fld_68 _ w r z _ 3 k f E three_pos c)⟩, fun x hx x' hx' ⟨c, c0, k⟩ => ?_⟩
  · obtain ⟨n, a, a0, a1⟩ := V (F (F (F (F B')))) (mono_lt_lem g 4 u) _ ⟨abs_eq_lem_1044 hh c.1, core_arithmetic_le_lem_6262 (matrix_linear_eq_lem_1092 (zmodZmodDef_122.1.trans (t.trans u)) (zmodZmodDef_122.2.1.1.trans (t.trans u))
      (core_arithmetic_le_of_matrix_lem_48 sq (t.trans u)) c.2) ((toF g (j := 2) le_rfl).trans (polynomial_rings_le_lem_860 g (j := 1) (k := 4) (by omega) B'))⟩
    have := pow_ne_zero w (ideal_zmod_eventually_lem y c.1.1)
    exact ⟨smul_ne_zero this n, a / j y ^ w, div_ne_zero a0 this, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ this]; exact matrix_linear_le_lem_554 (a1 i) ((matrix_linear_le_lem_576 9 _).trans (linear_recurrence_eq_lem_360 B'))⟩
  obtain ⟨γ, m, k⟩ := E.sep _ (artinGaloisDef_8 hh hx) _ (artinGaloisDef_8 hh hx') ⟨(j x' ^ w)⁻¹ * (c * j x ^ w), mul_ne_zero (inv_ne_zero (pow_ne_zero w (ideal_zmod_eventually_lem _ hx')))
    (mul_ne_zero c0 (pow_ne_zero w (ideal_zmod_eventually_lem _ hx))), by
      rw [mul_smul, mul_smul]; exact (eq_inv_smul_iff₀ (pow_ne_zero w (ideal_zmod_eventually_lem _ hx'))).2 k⟩
  obtain ⟨η, n, y⟩ := (matrix_linear_exists_lem_470 D R h_step_hyp_36044).1 _ (artinGaloisDef_8 hh hx')
  have IsMvpolyPolyCardExistsPred10 : ∀ η' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x ∈ H.X, arithmeticAction η (submoduleMatrixMatrixDef_2 φ *ᵥ x') = arithmeticAction η' (submoduleMatrixMatrixDef_2 φ *ᵥ x) → ∀ a c,
      |(η'.1 * of v * η'⁻¹.1) a c| ≤ (F (F R) * (d * q) ^ 2 : ℕ) := fun η' n x hx k a c =>
    ((matrix_linear_exists_lem_470 D _ (matrix_linear_eq_lem_12628 h_step_hyp_36044 (abs_eq_lem_1510 g R))).2.1 _ _ _ _ y (by
      rw [k, ← MatrixLinearNs1676.MatrixLinearNs2118.matrix_eq_lem_1854]
      exact (complex_analytic_eq_lem_634 D D _ _ _ (MatrixLinearNs1676.MatrixLinearNs2118.core_arithmetic_eq_of_matrix_lem_184 n) (abelian_heights_eq_lem_404 ⟨artinGaloisDef_8 hh hx, (closed_eq_lem_28 s' s b).1.2.1, submodule_mem_lem_98 φ ▸ ⟨_, matrix_linear_mem_lem_2534, rfl⟩⟩)).1)
      (matrix_linear_iff_of_submodule_lem_24 p MatrixLinearNs996 core_arithmetic_eq_lem_15176 (la n)) a c).trans_eq (by norm_cast)
  have cm := congrArg (Int.castRingHom ℚ).mapMatrix (matrix_linear_eq_of_matrix_abs_lem_4 (((card_abs_eq_lem_4 D _).1 γ).1 (core_arithmetic_le_lem_6248 (hL.dvd.trans ((dvd_mul_left L M).mul_right _)) m)).2
    (IsMvpolyPolyCardExistsPred10 η n x' hx' rfl) (IsMvpolyPolyCardExistsPred10 _ (mul_mem n (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 m)) x hx (by rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, ← k])))
  rw [map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix (of v) = _ from core_arithmetic_eq_lem_15176, mul_smul_comm, smul_mul_assoc] at cm
  obtain ⟨δ, u1, core_arithmetic_eq_lem_20322, -⟩ := IsAbelianHeightsEqZeroPred14 i hh.1 hd hq (fun g A a e _ x hx => h.abs_le_of_sum_lem (Nat.cast_pos.2 e0) (by
    rw [add_zero, ← matrix_linear_eq_zero_lem_964 (show artinGaloisDef_1108 ℝ g * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * submoduleMatrixMatrixDef_2 A by rw [← matrixLinearDef_906, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, e])]
    exact polynomial_rings_mem_lem_578 a (artinGaloisDef_8 hh hx))) m (smul_right_injective _ (Nat.cast_ne_zero.2 MatrixLinearNs996.ne') cm)
  exact ⟨δ, diff_on_diff_norm_iff_lem.2 ⟨core_arithmetic_le_lem_6248 (dvd_mul_right M L) u1, γ, m, core_arithmetic_eq_lem_20322⟩, h.inj (k.trans (matrix_linear_eq_lem_9546 core_arithmetic_eq_lem_20322 x))⟩

end PureShimuraBounds.PolynomialRingsNs1402.WittSubspaceNs178
