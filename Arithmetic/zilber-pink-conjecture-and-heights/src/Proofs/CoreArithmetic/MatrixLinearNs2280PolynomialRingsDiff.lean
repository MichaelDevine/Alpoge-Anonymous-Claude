import Proofs.PolynomialRings.MatrixLinearNs2280PolynomialRingsNs90

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.MatrixLinearNs2280
open Matrix PureShimura.PolynomialRingsNs1568.K
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 CoreArithmeticNs1166 deriv_eq_zero_lem deriv_dvd_lem)

theorem polynomial_rings_prop_of_diff_lem {κ : Type} {a b : κ → ℂ} {i : κ} (n : a i ≠ 0) (h : ∀ l, b l * a i = b i * a l) : a ≠ 0 ∧ ∃ s : ℂ, b = s • a :=
  ⟨fun z => n (congrFun z i), b i / a i, funext fun l => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, h]⟩

theorem lam : IsPolynomialRingsEqPred1500 := fun matrix_linear_le_of_matrix_lem_2 pr li n => by
  obtain ⟨c₁, li⟩ := li n
  obtain ⟨c, nu⟩ := abelian_heights_le_lem_14 n c₁
  refine ⟨c, fun D r M w z Δ deriv_norm_integral_le_lem_2 h_step_hyp_56924 E r' u β Q S B constantZero hβ hQ polynomial_rings_eq_lem_2330 val_eq_of_prime_lem_22 sp hS => ?_⟩
  obtain ⟨cd, ch⟩ := ex matrix_linear_le_of_matrix_lem_2 hβ
  obtain ⟨-, M0, LinearRecurrenceNs110, polynomial_rings_lt_lem_158, wr'⟩ := E.pos
  have en : deriv_eq_zero_lem D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans deriv_norm_integral_le_lem_2
  have IsProdLePred14 := fun J => (pr D M w r z β J M0 LinearRecurrenceNs110 E.polynomial_rings_iff_lem_218 hβ).1
  have hΔ : Δ * M ^ D.n ^ 2 * w ^ deriv_eq_zero_lem D ≤ (Δ + 1) ^ (1 + n ^ 2 + n) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul Δ.le_succ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos
      (Nat.pow_le_pow_left deriv_norm_integral_le_lem_2 2)))) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos en))
  have IsConvexMeasureExistsPred82 : (deriv_eq_zero_lem D + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D * 1) ≤ submoduleDef_176 n Δ :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right n.succ_pos en))))
  have eZ : deriv_eq_zero_lem D + 1 ≤ submoduleDef_176 n Δ := (Nat.le_mul_of_pos_right _ (by positivity)).trans IsConvexMeasureExistsPred82
  have derivDef_74 : Δ + 1 ≤ submoduleDef_176 n Δ := ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((mul_one _).ge.trans (Nat.le_mul_of_pos_left _ (by omega))))).trans IsConvexMeasureExistsPred82
  obtain ⟨V, IsPolynomialRingsMemPred8, h_matrix_hyp_44, hV⟩ := nu Δ B constantZero
  obtain ⟨V₀, h_step_hyp_50990, h_step_hyp_36004, h_step_hyp_53970⟩ := nu Δ 0 le_rfl
  generalize submoduleDef_176 n Δ = Z at IsConvexMeasureExistsPred82 eZ derivDef_74 IsPolynomialRingsMemPred8 h_step_hyp_50990
  have IsClosedAbsExistsPred2 : w ≤ Z := by omega
  have rZ : r ≤ Z := by omega
  have matrix_linear_eq_lem_4104 : ∀ V : ℝ, 0 ≤ V → 0 ≤ polynomial_rings_eq_lem_3516 n V := fun V h => by unfold polynomial_rings_eq_lem_3516 mvpoly_poly_eq_lem_1986; positivity
  have h_step_hyp_48730 : Z * (Z * Z + 1) + (Z * (Z * Z + 1) + Z * (Z * (Z * (Z * Z)))) ≤ Q := le_trans (Nat.cast_le (α := ℝ).1 (by
    have := matrix_linear_eq_lem_4104 V₀ h_step_hyp_36004
    rw [add_zero] at h_step_hyp_53970
    push_cast
    exact le_trans (by gcongr) ((le_add_of_nonneg_left (by positivity)).trans h_step_hyp_53970))) hQ
  have mZ : w * (deriv_eq_zero_lem D + 1) + 1 ≤ Z * Z + 1 := by gcongr
  have m0 : 0 < w * (deriv_eq_zero_lem D + 1) + 1 := Nat.succ_pos _
  have h_step_hyp_4956 := Nat.mul_le_mul IsClosedAbsExistsPred2 mZ
  have abelianHeightsDef_106 : w * Z ≤ Z * (Z * Z + 1) := Nat.mul_le_mul IsClosedAbsExistsPred2 ((Nat.le_mul_self Z).trans (Nat.le_succ _))
  choose! t t0 ht using fun y m => (hS y m).1.2
  obtain ⟨I, hI⟩ := E.core_arithmetic_eq_lem_19028 β hβ _ (CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (D := D))
  obtain ⟨d, d1, G, g1, ⟨x, hx, g2⟩, coreArithmeticDef_2204⟩ := matrix_linear_eq_of_matrix_lem_4 ch E polynomial_rings_eq_lem_2330 (fun y m => ⟨t0 y m, fun i => W.MatrixLinearNs852.mono (ht y m i) h_matrix_hyp_44⟩) hΔ IsConvexMeasureExistsPred82 (by omega) IsPolynomialRingsMemPred8 en hI
    rZ eZ fun J => (IsProdLePred14 J).1.1
  have det_le_lem_16 := Nat.mul_le_mul IsClosedAbsExistsPred2 (Nat.mul_le_mul IsClosedAbsExistsPred2 d1)
  have matrixLinearDef_580 : ∀ i, D.ArtinGaloisNs1316 M _ (u · i) := fun i => (sp _).2 ⟨Pi.single i 1, fun y _ => (single_one_dotProduct i _).symm⟩
  have matrixLinearDef_510 := E.dim M _ _ _ M0 matrixLinearDef_580 val_eq_of_prime_lem_22
  have matrix_linear_eq_zero_lem_172 := constantZero.trans h_matrix_hyp_44
  have IsNormLePred22 : ∀ {a : ℕ}, a ≤ Z → (a : ℝ) ≤ V := fun h => (Nat.cast_le.2 h).trans IsPolynomialRingsMemPred8
  have PolynomialRingsNs1990 : 1 ≤ V := Nat.cast_one.symm.trans_le (IsNormLePred22 (by omega))
  have matrix_linear_iff_lem_784 : ((w * (deriv_eq_zero_lem D + 1) + 1 : ℕ) : ℝ) ≤ V * V + 1 := (Nat.cast_le.2 mZ).trans (by push_cast; gcongr)
  have matrix_linear_eventually_lem_148 : ((w * (w * (deriv_eq_zero_lem D + 1) + 1) : ℕ) : ℝ) ≤ V * (V * V + 1) := (Nat.cast_le.2 h_step_hyp_4956).trans (by push_cast; gcongr)
  have h_step_hyp_58512 : (r' : ℝ) ≤ V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n := (Nat.cast_le.2 matrixLinearDef_510).trans (by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
    exact mul_le_mul (mul_le_mul (IsNormLePred22 (by omega)) ((pow_le_pow_left₀ (by positivity) (IsNormLePred22 (by omega)) _).trans (pow_le_pow_right₀ PolynomialRingsNs1990
      (Nat.pow_le_pow_left deriv_norm_integral_le_lem_2 2))) (by positivity) matrix_linear_eq_zero_lem_172) ((pow_le_pow_left₀ (by positivity) (add_le_add matrix_linear_eventually_lem_148 le_rfl) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) en)) (by positivity) (by positivity))
  have p1 : 0 ≤ V * (V * (V * mvpoly_poly_eq_lem_1986 (n + 2) V + V)) := by unfold mvpoly_poly_eq_lem_1986; positivity
  have p2 : B ≤ (V * V + 1) * V := h_matrix_hyp_44.trans (le_mul_of_one_le_left matrix_linear_eq_zero_lem_172 (le_add_of_nonneg_left (by positivity)))
  have L : ∀ (κ : Type) [Fintype κ] (h g : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (k' : ℕ), (Fintype.card κ : ℝ) ≤ V ^ (n + 1) →
      w * (w * (deriv_eq_zero_lem D + 1) + 1) + w * k' ≤ Q → (∀ j, PolynomialRingsNs90 M w k' S t (g · j) (polynomial_rings_eq_lem_3516 n V) ∧ D.ArtinGaloisNs1316 M (w * (w * (deriv_eq_zero_lem D + 1) + 1)) (h · j)) →
      (∀ y ∈ D.X, ∃ i, h y i ≠ 0 ∧ ∀ l, g y l * h y i = g y i * h y l) → (∃ y ∈ D.X, ∃ i, g y i ≠ 0) → ∃ lam : ℂ, lam ≠ 0 ∧
        ∀ y ∈ S, ∀ s : ℂ, (∀ i, CombinatoricsGraphNs186 B (s * u y i)) → ∀ j, CombinatoricsGraphNs186 ((Δ + B + 2) ^ c) (s * (lam * h y j)) := fun κ _ h g k' a1 a2 a3 polynomial_rings_le_lem_1128 ⟨y, hy, i, polynomial_rings_le_lem_1056⟩ => by
    have e := (Fintype.equivFin κ).symm
    obtain ⟨lam, a, convexMeasureDef_642, l1, sqrtNormIntegralDef⟩ := li D r M w z Δ deriv_norm_integral_le_lem_2 h_step_hyp_56924 E _ r' _ u (fun y j => h y (e j)) (fun y j => g y (e j)) (w * k') S _ (matrix_linear_eq_lem_4104 V matrix_linear_eq_zero_lem_172)
      ⟨polynomial_rings_eq_lem_2330.1, fun k l => polynomial_rings_eq_lem_2330.2 k (l.trans a2)⟩ matrixLinearDef_580 val_eq_of_prime_lem_22 (fun j => ⟨(a3 _).1.1, (sp _).1 (a3 _).2⟩) (fun y hy => by
        obtain ⟨i, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := polynomial_rings_le_lem_1128 y hy
        obtain ⟨i, rfl⟩ := e.surjective i
        exact polynomial_rings_prop_of_diff_lem (i := i) mvpoly_poly_eq_lem_1986 fun l => polynomial_rings_eq_lem_4406 _) ⟨y, hy, fun o => polynomial_rings_le_lem_1056 ((congrArg _ (e.apply_symm_apply i)).symm.trans (congrFun o _))⟩
      fun y m => ⟨(hS y m).2.imp_right (Exists.imp fun s => And.imp_right fun k i => W.MatrixLinearNs852.mono (k i) (p2.trans (le_add_of_nonneg_left p1))),
        fun o => ⟨o, _, pow_ne_zero k' (t0 y m), fun j => (a3 _).1.2 y m⟩⟩
    refine ⟨lam, convexMeasureDef_642, fun y m s hs j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [sqrtNormIntegralDef y (polynomial_rings_eq_lem_2330.1 m) j, ← smul_eq_mul, ← dotProduct_smul]
    have := matrix_linear_eq_lem_4104 V matrix_linear_eq_zero_lem_172
    have := IsNormLePred22 (a := Δ) (by omega)
    exact W.MatrixLinearNs852.mono (sum_eq_lem_42 (l1 j) (u := s • u y) hs) (le_trans (add_le_add h_step_hyp_58512 (add_le_add (by gcongr) h_matrix_hyp_44))
      ((le_add_of_nonneg_right (by positivity)).trans hV))
  have sum_eq_lem_1310 : ∀ y ∈ D.X, ∃ i, z y i ≠ 0 := fun y hy => Function.ne_iff.1 fun o => let ⟨J, matrix_eq_zero_lem_168⟩ := E.core_arithmetic_eq_lem_19028 β hβ y hy
    matrix_eq_zero_lem_168 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun o (J j))
  have abelianHeightsDef_16 : ∀ i, D.ArtinGaloisNs1316 M (w * (w * (deriv_eq_zero_lem D + 1) + 1)) fun y => z y i ^ (w * (deriv_eq_zero_lem D + 1) + 1) := fun i => by
    rw [mul_comm w]; exact mvpoly_poly_weighted_homog_eq_lem_16 (E.polynomial_rings_iff_lem_218 i) _
  obtain ⟨l₁, n₁, h₁⟩ := L (Fin r) (fun y i => z y i ^ (w * (deriv_eq_zero_lem D + 1) + 1)) (fun y i => z y i ^ (w * (deriv_eq_zero_lem D + 1) + 1)) (w * (deriv_eq_zero_lem D + 1) + 1)
    (by rw [Fintype.card_fin]; exact (IsNormLePred22 rZ).trans (le_self_pow₀ PolynomialRingsNs1990 n.succ_ne_zero)) (by omega) (fun i => ⟨⟨abelianHeightsDef_16 i, fun y m => by
      rw [← mul_pow]
      exact W.MatrixLinearNs852.mono (W.MatrixLinearNs852.pow (ht y m i) _) ((mul_le_mul matrix_linear_iff_lem_784 h_matrix_hyp_44 constantZero (by positivity)).trans (le_add_of_nonneg_left p1))⟩, abelianHeightsDef_16 i⟩)
    (fun y hy => (sum_eq_lem_1310 y hy).imp fun i o => ⟨pow_ne_zero _ o, fun l => mul_comm _ _⟩) ⟨x, hx, (sum_eq_lem_1310 x hx).imp fun i o => pow_ne_zero _ o⟩
  obtain ⟨l₂, n₂, h₂⟩ := L (Fin (deriv_eq_zero_lem D + 1) → Fin r) (fun y J => deriv_dvd_lem D β (fun x => z x ∘ J) y ^ w) (fun y J => G J y ^ w) (w * d) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) (IsNormLePred22 rZ) _).trans (pow_le_pow_right₀ PolynomialRingsNs1990 (by omega))) (by omega)
    (fun J => ⟨((g1 J).pow w).mono ((mul_le_mul_of_nonneg_right (IsNormLePred22 IsClosedAbsExistsPred2) (by unfold mvpoly_poly_eq_lem_1986; positivity)).trans
      (le_add_of_nonneg_right (by positivity))), mvpoly_poly_weighted_homog_eq_lem_16 (IsProdLePred14 J) w⟩)
    (fun y hy => (E.core_arithmetic_eq_lem_19028 β hβ y hy).imp fun J o => ⟨pow_ne_zero _ o, fun J' => by rw [← mul_pow, ← mul_pow, coreArithmeticDef_2204 J' J y hy]⟩)
    ⟨x, hx, I, pow_ne_zero _ g2⟩
  refine ⟨l₂ / l₁, hβ, div_ne_zero n₂ n₁, S, polynomial_rings_eq_lem_2330, fun y m => ?_⟩
  obtain ⟨-, s, s0, hs⟩ := (hS y m).2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (s * l₁) m0
  refine ⟨l, fun o => mul_ne_zero s0 n₁ (by rw [← hl, o, zero_pow m0.ne']), fun i => matrix_linear_exists_of_poly_lem m0 (by positivity) ?_, fun J => ?_⟩
  · rw [mul_pow, hl, mul_assoc]
    exact h₁ y m s hs i
  · rw [hl, mul_assoc, ← mul_assoc l₁, mul_div_cancel₀ _ n₁]
    exact h₂ y m s hs J

end PureShimura.PolynomialRingsNs1568.MatrixLinearNs2280
