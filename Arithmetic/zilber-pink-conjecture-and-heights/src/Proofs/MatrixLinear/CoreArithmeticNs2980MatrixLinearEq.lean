import Proofs.CoreArithmetic.CoreArithmeticNs2980CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
open Matrix PolynomialRingsNs280
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106 CoreArithmeticNs3878)
variable {D : PolynomialRingsNs280} {p n : ℕ}
theorem matrix_linear_eq_zero_of_prime_lem_8 (hp : p.Prime) (h3 : 3 < p) {Φ : CoreArithmeticNs1920 n ℚ} {z : IsPolynomialRingsEqPred490 n ℚ} {a : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)}
    (h : ∀ M, ConvexMeasureSitesNs p M → ∃ v, IsNormLePred52 M (matrix_linear_prop_lem_860 p v) a ∧ (Φ * v) *ᵥ z = 0) : (matrix_linear_prop_lem_860 p Φ * a) *ᵥ coreArithmeticDef_2748 p z = 0 := by
  let Z : CoreArithmeticNs1920 n ℚ := .of fun i _ => z i
  obtain ⟨d, A, d0, -, e⟩ := core_arithmetic_ne_zero_lem_692 (p := p) ∅ one_pos (α := Φ) nofun
  obtain ⟨d', A', h_finrank_le_hyp_128, -, e'⟩ := core_arithmetic_ne_zero_lem_692 (p := p) ∅ one_pos (α := Z) nofun
  rw [Nat.cast_one, one_smul] at e e'
  have : ((d * d' : ℕ) : PolynomialRingsNs402 p) • (matrix_linear_prop_lem_860 p Φ * a * matrix_linear_prop_lem_860 p Z) = 0 := matrix_eq_of_prime_lem_26 hp h3 fun M l => norm_le_lem_270.2 fun q => by
    obtain ⟨v, c, k⟩ := h M l
    have := ((core_arithmetic_eq_lem_7400 ⟨A, e.symm⟩).mul (norm_le_lem_270.1 c q).symm one_pos.le (norm_nonneg _)).mul (core_arithmetic_eq_lem_7400 ⟨A', e'.symm⟩) (by positivity) one_pos.le
    rwa [one_mul, mul_one, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, mul_sub, sub_mul, ← matrix_eq_lem_1392, ← matrix_eq_lem_1392,
      show Φ * v * Z = 0 from Matrix.ext fun i j => congrFun k i, matrix_eq_lem_796 0, map_zero, smul_sub, smul_zero] at this
  exact funext fun i => funext fun q => norm_le_zero_iff.1 ((schemes_curves_iff_lem_200 (r := 0) (mul_pos d0 h_finrank_le_hyp_128)).1 (core_arithmetic_eq_lem_12878 this fun _ _ => by simp) i i)
theorem matrix_linear_eq_lem_2856 {t θ N y} (h : CoreArithmeticNs1748 D t θ N) (e : ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0) : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 θ y = y := by
  have f := fun a => (pow_one θ ▸ (h.2.2 1 one_pos).2 a).2
  by_cases z : submoduleDef_248 t = 0
  · exact submodule_eq_zero_lem_42 (matrix_linear_mem_lem_2534 y) fun a _ => f a (by rw [z, L.sum_eq_zero_lem_176, zero_mulVec])
  have k : ∀ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 t)}, ∃ c : ℚ, CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y = c • y ∧ α *ᵥ submoduleDef_248 t = c • submoduleDef_248 t := fun α m => by
    induction m using Algebra.adjoin_induction with
    | mem x m =>
      rw [L.matrix_eq_lem_1910, neg_eq_zero, WittSubspaceNs26.matrix_eq_lem_2154] at e
      exact ⟨0, m ▸ e.trans (zero_smul _ _).symm, m ▸ (L.matrix_linear_eq_zero_lem_986 _).trans (zero_smul _ _).symm⟩
    | algebraMap r => exact ⟨r, funext fun i => by simp [CoreArithmeticNs3762.mvpoly_poly_eq_lem_4, algebraMap_eq_diagonal, diagonal_map, mulVec_diagonal, Rat.smul_def],
        by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨c + d, by rw [add_smul, ← a, ← b, CoreArithmeticNs3762.mvpoly_poly_eq_lem_4, Matrix.map_add _ Rat.cast_add, add_mulVec]; rfl, by rw [add_mulVec, add_smul, a', b']⟩
    | mul x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨d * c, by rw [core_arithmetic_eq_lem_9512, b, mul_smul, ← a]; exact mulVec_smul _ _ _, by rw [← mulVec_mulVec, b', mulVec_smul, a', mul_smul]⟩
  obtain ⟨c, a, b⟩ := k θ h.2.1
  rw [a, smul_left_injective ℚ z (b.symm.trans ((f _ (L.matrix_linear_eq_zero_lem_986 _)).trans (one_smul _ _).symm)), one_smul]
theorem matrix_linear_eq_lem_2480 (card_le_of_mvpoly_poly_lem_20 : IsPrimePrimeExistsPred fun e c => ArtinGaloisNs2926 e c) (grp : IsMatrixLinearExistsPred648) (red : IsArtinGaloisExistsPred504) (sum_eq_lem_2258 : IsCoprimeMemPred4) (sum_iff_lem_44 : IsMatrixLinearEqPred1402) (core_arithmetic_eq_lem_12704 : CoreArithmeticNs1060) : IsCoprimeEqZeroPred2 := fun D C g₀ IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, grp⟩ := grp D C g₀ IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, red⟩ := red D C g₀ IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, core_arithmetic_le_lem_1400, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D C g₀ IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, card_le_of_mvpoly_poly_lem_20⟩ := card_le_of_mvpoly_poly_lem_20 D C g₀ IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + 3, by omega, fun p hp e eg hc P b γ u t θ N W w 𝔱 V x bs mk IsSubmoduleAbsExistsPred58 cN mvpolyPolyDef_720 convex_measure_eq_lem_4552 lw ⟨wK, ⟨x₀, IsMatrixLinearLePred76⟩, tg⟩ hx tV hw => ?_⟩
  have h3 : 3 < p := by omega
  have ga := (grp p e eg (by omega)).2.1
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  replace sum_eq_lem_2258 := (sum_eq_lem_2258 p e eg (by omega)).2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (sum_eq_lem_2258 _ wK.1).1.1
  have h_step_hyp_40670 := (sum_eq_lem_2258 _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := h_step_hyp_40670.1
  obtain ⟨θ, rfl⟩ := CoreArithmeticNs3878.tensor_liouville_prop_lem_2 (artin_galois_eq_lem_7850 mvpolyPolyDef_720.1)
  simp only [combinatoricsGraphDef_604, ← coe_units_inv, inv_inv] at wK tg
  have abs_lt_lem_58 : LinearRecurrenceNs14 1 w := (core_arithmetic_eq_lem_12590 wK).core_arithmetic_eq_lem_90
  have matrix_linear_iff_lem_906 : MatrixLinearNs2814 D.L w.1 := MatrixLinearNs2814.core_arithmetic_eq_lem_90 (sum_eq_lem_2258 _ wK.1).1.2 w.inv_mul
  have h_step_hyp_18350 : Commute γ (artin_galois_le_lem_2710 p θ) := Units.ext (matrix_linear_eq_lem_12422 mvpolyPolyDef_720.2.1 h_step_hyp_40670 (matrix_linear_eq_of_prime_lem_2 hp.out h3 IsSubmoduleAbsExistsPred58 (sum_iff_lem_44 D C _ _ _ mk t convex_measure_eq_lem_4552)))
  have mvpolyPolyDef_574 : Commute w (artin_galois_le_lem_2710 p θ) := Units.ext (matrix_linear_eq_lem_12422 mvpolyPolyDef_720.2.1 ⟨w.isUnit, matrix_linear_iff_lem_906⟩ (by
    have := matrix_linear_eq_zero_of_prime_lem_8 hp.out h3 (Φ := 1) (z := submoduleDef_248 t) (a := w.1 - 1) fun M l => ⟨matrixMatrixDef_106 (W M).1 - 1, norm_le_lem_270.2 fun q => by
      rw [matrix_eq_lem_1244, convex_measure_eq_lem_3208, sub_sub_sub_cancel_right]; exact norm_le_lem_270.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ _).symm.trans (congrArg submoduleDef_248 (hw M l).1)⟩
    rwa [convex_measure_eq_lem_3208, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have h_eq_hyp_5840 := K.prime_mem_lem_40 (p := p) mvpolyPolyDef_720.1
  have fx : ∀ η, PolynomialRingsNs988 e γ (artin_galois_le_lem_2710 p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ coreArithmeticDef_2748 p z = coreArithmeticDef_2748 p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  refine ⟨hx, fun z m => by_contra fun k => ?_, hw, fun N₁ g lv hg gt dg complexAnalyticDef_138 => (abelian_heights_le_lem_94 (θ := artin_galois_le_lem_2710 p θ) (card_le_of_mvpoly_poly_lem_20 p e eg (by omega)) matrix_linear_iff_lem_906 abs_lt_lem_58 bs ⟨h_eq_hyp_5840, ?_, h_step_hyp_18350⟩
    (core_arithmetic_eq_lem_8622 (artin_galois_eq_lem_7850 mvpolyPolyDef_720.1)) IsSubmoduleAbsExistsPred58 (fun M l => lw M l.1 l.2.2) _ (fun s a b η c => ?_) lv hg (matrix_linear_eq_lem_12422 mvpolyPolyDef_720.2.1
      ⟨(CoreArithmeticNs3878.tensor_liouville_prop_lem_2 dg).map (coeff_sum_mem_lem_80 p).mapMatrix, artin_galois_eq_lem_9362 (coeff_sum_mem_lem_80 p) hg.1⟩ (by rw [core_arithmetic_eq_lem_22026, gt])) dg complexAnalyticDef_138).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos mvpolyPolyDef_720.1.1 hp.out.pos) (by omega)))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (matrix_linear_prop_lem_860 p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine matrix_linear_eq_zero_of_prime_lem_8 hp.out h3 fun M l => ⟨matrixMatrixDef_106 (W M)⁻¹.1, norm_le_lem_270.2 fun q => K.core_arithmetic_prop_lem_1190 (norm_le_lem_270.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (artin_galois_le_lem_2710 p (core_arithmetic_le_lem_90 (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (core_arithmetic_eq_lem_18032 _) (core_arithmetic_iff_lem_510.1 abs_lt_lem_58 q).2, ?_⟩
      have i : ∀ v, matrixMatrixDef_106 (W M)⁻¹.1 *ᵥ matrixMatrixDef_106 (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← matrix_eq_lem_1324, Units.inv_mul, K.matrix_eq_lem_350, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((matrixMatrixDef_106 (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show matrixMatrixDef_106 (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, core_arithmetic_eq_lem_22026, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (inj_eq_lem_356 (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * matrix_linear_prop_lem_860 p θ, P.E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem θ⁻¹.1⟩ (.inr ⟨N, cN, θ, mvpolyPolyDef_720.1, (matrix_linear_eq_lem_2856 mvpolyPolyDef_720 convex_measure_eq_lem_4552).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← matrix_eq_lem_2252, θ.inv_mul, matrix_mem_lem_142, Matrix.mul_one]⟩)).matrixDef_10 _
  obtain ⟨t₀, m, k⟩ := core_arithmetic_eq_lem_12704 D 𝔱 x₀ s IsMatrixLinearLePred76 ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (matrix_linear_eq_lem_12422 k ⟨Units.isUnit _, ((matrix_linear_iff_lem_906.core_arithmetic_eq_lem_90 w.mul_inv).mul (sum_eq_lem_2258 _ (c.elim (· ▸ h_eq_hyp_5840) (ga ·.1))).1.2).mul matrix_linear_iff_lem_906⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (artin_galois_le_lem_2710 p θ ^ matrix_linear_eq_lem_12938) ⟨(sum_eq_lem_2258 _ h_eq_hyp_5840).2, h_step_hyp_18350.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(mvpolyPolyDef_574.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, mvpolyPolyDef_574.inv_mul_cancel]
  exact (core_arithmetic_eq_lem_22026 _ _).trans (congrArg _ ((pow_one θ.1 ▸ (mvpolyPolyDef_720.2.2 1 one_pos).2 _).2 (((mvpolyPolyDef_720.2.2 _ core_arithmetic_le_lem_1400).2 _).1 (inj_eq_lem_356 ((core_arithmetic_eq_lem_22026 _ _).symm.trans this)))))

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
