import Proofs.AbelianHeights.CanonicalHeightsConvexMeasureLe
import Proofs.LinearRecurrence.LinearRecurrenceNs166PolynomialRingsEq
set_option autoImplicit false

open CoreArithmeticNs1168.K CoreArithmeticNs2522 CoreArithmeticNs2522.RelativeForm in
theorem CanonicalHeights.P.abelian_heights_prop_lem_224 (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (tr : CoreArithmeticNs2522.IsLogHeightExistsPred) (add : CoreArithmeticNs2522.RelativeForm.IsMatrixNeZeroPred) (clear : CoreArithmeticNs2522.RelativeForm.IsMvpolyPolyLogHeightExistsPred)
    (least : CoreArithmeticNs2522.RelativeForm.IsMvpolyPolyLogHeightExistsPred62) (monic : CoreArithmeticNs2522.RelativeForm.IsFinrankLogExpExistsPred) : CanonicalHeights.IsLogHeightFinrankLogExistsPred := by
  intro _ G M L _ z hi M0 hM f fr
  have h0 := Height.logHeight_nonneg z.y
  obtain ⟨x, convexMeasureDef_866, hx⟩ := tr G 4 M L z M0 (Dvd.dvd.trans (dvd_mul_right _ _) hM) 0
  have t0 : core_arithmetic_eq_lem_118 M (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 := by
    unfold core_arithmetic_eq_lem_118
    rw [show polynomial_rings_ne_zero_of_matrix_abs_lem (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), smul_zero]
  rw [t0, hi] at convexMeasureDef_866
  obtain ⟨d, d0, hd⟩ := CanonicalHeights.P.LinearRecurrenceNs166.mvpoly_poly_card_le_lem_2 x hx (clear L _ x).1
  obtain ⟨m, m0, hm, matrixLinearDef_510⟩ := (clear L _ fun b => d * x b).2 _ (mul_nonneg zero_le_two h0) hd
  obtain ⟨S, T, matrixLinearDef_988, h_step_hyp_49034, hA⟩ := add G z.Ω (fun b => ((d * x b : L) : CanonicalHeights.Q)) m z.absDef_314 (CanonicalHeights.P.LinearRecurrenceNs166.rep _ d0 convexMeasureDef_866)
    fun b => ⟨(hd b).1.map (algebraMap L CanonicalHeights.Q).toIntAlgHom, fun e => matrixLinearDef_510 b fun e' => e (congrArg Subtype.val e')⟩
  choose v schemesCurvesDef_666 core_arithmetic_eq_lem_15176 ev using fun i => least G M L z hi M0 hM f i fr
  choose c c0 hc using fun i => CanonicalHeights.P.LinearRecurrenceNs166.mvpoly_poly_card_le_lem_2 (v i) (core_arithmetic_eq_lem_15176 i) (clear L _ (v i)).1
  have e : ∀ i, mvpolyPolyAbsDef_2 (fun w => c i * v i w) = Polynomial.C (MvPolynomial.C (c i : CanonicalHeights.Q)) * mvpolyPolyAbsDef_2 (v i) := fun i =>
    CanonicalHeights.P.LinearRecurrenceNs166.rel (algebraMap L CanonicalHeights.Q) (c i) (v i) _
  have s := fun i => CanonicalHeights.P.LinearRecurrenceNs166.sum_exists_lem_6 (d := MvPolynomial.C (c i : CanonicalHeights.Q)) (MvPolynomial.C_ne_zero.2 fun q => c0 i (Subtype.ext q)) (schemesCurvesDef_666 i)
  obtain ⟨u, n, n0, hn, hE⟩ := monic L _ G _ _ _ (fun i w => c i * v i w) le_rfl (by positivity) fun i => ⟨(e i).symm ▸ s i, hc i⟩
  have cd : Fintype.card (MatrixLinearNs1568 (Fin G) 4) = 4 ^ G * 4 ^ G := by simp
  have hT := (CanonicalHeights.P.LinearRecurrenceNs166.polynomial_rings_eq_of_mvpoly_poly_lem_4 (G := G) le_rfl).trans (core_arithmetic_eq_lem_17394.2.2.1 0 G (G + 16) (le_trans (Nat.add_le_add_left (by norm_num) G) (core_arithmetic_eq_lem_17394.2.1 0 G)))
  rw [← cd, zero_add] at hT
  generalize CanonicalHeights.absDef_436 1 G = τ at hT ⊢
  refine ⟨4 ^ G * m ^ 2 * n, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m0)) n0, CanonicalHeights.P.LinearRecurrenceNs166.log_le_lem Module.finrank_pos h0 m0 n0 hT hm hn,
    ⟨S, fun t a => n * T t a, matrixLinearDef_988, fun t a => (isIntegral_natCast n).mul (h_step_hyp_49034 t a), fun b b' => (hA b b').imp fun y hy => ⟨hy.1, fun t => CanonicalHeights.P.LinearRecurrenceNs166.schemes_curves_eq_lem_2 n (hy.2 t)⟩⟩,
    u, _, _, fun i => ⟨⟨(hE i).monic, (hE i).degree, (hE i).matrix_linear_mem_lem_64, CanonicalHeights.P.LinearRecurrenceNs166.val_iff_lem_160 _ (hE i).leading, ?_⟩, fun b hb => ?_⟩⟩
  · obtain ⟨a, b, r, h1, h2, h3⟩ := (hE i).simple
    exact ⟨a, b, r, h1, h2, CanonicalHeights.P.LinearRecurrenceNs166.val_iff_lem_160 _ h3⟩
  · have := CanonicalHeights.P.LinearRecurrenceNs166.matrix_linear_exists_of_poly_lem (s i).1 _ (ev i b hb)
    rw [← e i] at this
    exact this
