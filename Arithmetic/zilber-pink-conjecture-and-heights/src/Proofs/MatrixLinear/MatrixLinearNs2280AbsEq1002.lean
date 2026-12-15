import Proofs.CoreArithmetic.MatrixLinearNs1368MvpolyPolyLe
import Proofs.CoreArithmetic.MatrixLinearNs2280PolynomialRingsDiff
import Proofs.MatrixLinear.PolynomialRingsNs1568MatrixLinearEqPart2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.MatrixLinearNs2280
open Matrix PureShimura.W.MatrixLinearNs852
open W (CombinatoricsGraphNs186)
theorem abs_eq_lem_1002 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {n : ℕ} (_ : n ≤ submoduleAbsDef_18) : PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 (PureShimuraBounds.A 30 submoduleAbsDef_18) fun x => (n + 1) * (x ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) + x := by
  repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_ne_zero_lem_70 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | (apply PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred; assumption) | assumption) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)
theorem matrix_linear_eq_lem_13866 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {n c₁ : ℕ} (_ : n ≤ submoduleAbsDef_18) (_ : c₁ ≤ submoduleAbsDef_18) : PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 (PureShimuraBounds.A 30 submoduleAbsDef_18) fun V => V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n +
    ((V + V * (V * V + 1) + V ^ (n + 1) + polynomial_rings_eq_lem_3516 n V + 2) ^ c₁ + V) + (V * (V * V + 1) + (V * (V * V + 1) + V * (V * (V * (V * V))))) := by
  simp only [polynomial_rings_eq_lem_3516, mvpoly_poly_eq_lem_1986]
  repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_ne_zero_lem_70 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | (apply PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred; assumption) | assumption) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)
end PureShimura.PolynomialRingsNs1568.MatrixLinearNs2280
namespace PureShimura.PolynomialRingsNs1568.MatrixLinearNs2280
open Matrix PureShimura.W.MatrixLinearNs852
open W (CombinatoricsGraphNs186)
theorem polynomial_rings_le_lem_1454 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {n c₁ : ℕ} (h0 : n ≤ submoduleAbsDef_18) (h1 : c₁ ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 32 submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun _ : True => abelian_heights_le_lem_14 n c₁) c := by
  obtain ⟨a, s₁, ha⟩ := PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_exists_lem_564 abs_lt_lem_418 (abs_eq_lem_1002 abs_lt_lem_418 h0)
  obtain ⟨b, s₂, hb⟩ := PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_exists_lem_564 abs_lt_lem_418 (matrix_linear_eq_lem_13866 abs_lt_lem_418 h0 h1)
  beta_reduce at ha hb
  refine ⟨a * b, PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 s₁ s₂, fun Δ B constantZero => ?_⟩
  clear s₁ s₂
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h1 := ha (Δ + B + 2) (by linarith)
  have h2 : (submoduleDef_176 n Δ : ℝ) ≤ (n + 1) * ((Δ + B + 2) ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) := by
    have : (Δ : ℝ) + 1 ≤ Δ + B + 2 := by linarith
    rw [submoduleDef_176]; push_cast; gcongr
  have h3 : (0 : ℝ) ≤ submoduleDef_176 n Δ := Nat.cast_nonneg _
  exact ⟨(Δ + B + 2) ^ a, by linarith, by linarith, (hb _ (by linarith)).trans_eq (pow_mul _ _ _).symm⟩
end PureShimura.PolynomialRingsNs1568.MatrixLinearNs2280
namespace PureShimura.PolynomialRingsNs1568.MatrixLinearNs2280
open Matrix PureShimura.PolynomialRingsNs1568.K
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 CoreArithmeticNs1166 deriv_eq_zero_lem deriv_dvd_lem)
set_option maxSynthPendingDepth 3 in
theorem matrix_linear_exists_lem_1386 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) {n : ℕ} (h0 : n ≤ submoduleAbsDef_18) (li : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : W.NcardNormAbsStruct => h n) c) :
    ∃ c ≤ PureShimuraBounds.A 32 submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : W.IsPolynomialRingsExistsPred70 => h n) c := by
  obtain ⟨c₁, h1, li⟩ := li
  obtain ⟨c, h2, nu⟩ := polynomial_rings_le_lem_1454 abs_lt_lem_418 h0 h1
  replace li := fun D => li D
  replace nu := fun D => nu D
  refine ⟨c, h2, fun D r M w z Δ deriv_norm_integral_le_lem_2 h_step_hyp_56924 E r' u β Q S B constantZero hβ hQ polynomial_rings_eq_lem_2330 val_eq_of_prime_lem_22 sp hS => ?_⟩
  clear h2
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
namespace PureShimura.PolynomialRingsNs1568
open Matrix MvPolynomial
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred IsPolynomialRingsExistsPred436 PolynomialRingsNs234 IsArtinGaloisMemPred48 IsMvpolyPolyIdealExistsPred158 IsExpExistsPred16
theorem matrix_linear_lt_lem_434 (h_step_hyp_1230 : IsMvpolyPolyValIffPred2) (n₀ : ℕ) : PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : W.NcardNormAbsStruct => h n₀) (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  intro D r M w z Δ h_exists_hyp_264 h_step_hyp_60622 hE k r' n u h g k' S B hB0 hS hu hli hg h_eq_hyp_9086 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : deriv_eq_zero_lem D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (h_step_hyp_1230 D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ deriv_eq_zero_lem D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have constantH : ∀ j, D.ArtinGaloisNs1316 M k' (g · j) := fun j => (hg j).1
  choose matrix_linear_eq_lem_2192 prop_fld_1970 using fun j => (hg j).2
  let H : IsPolynomialRingsEqPred490 D.n ℝ → Fin n → ℂ := fun y j => matrix_linear_eq_lem_2192 j ⬝ᵥ u y
  have h_step_hyp_23480 : ∀ j, D.ArtinGaloisNs1316 M k (H · j) := fun j => matrix_linear_eq_lem_12210 hu (matrix_linear_eq_lem_2192 j)
  have discrLogAbsDef_4 : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => prop_fld_1970 j y hy
  have h_step_hyp_39146 : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => discrLogAbsDef_4 y hy ▸ (h_eq_hyp_9086 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (h_eq_hyp_9086 y hy).2
    exact ⟨t, fun i => by rw [ht, discrLogAbsDef_4 y hy]; rfl⟩
  have artin_galois_eq_lem_9628 : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, CombinatoricsGraphNs186 B (t * u y l) := fun y => (hH y y.2).1.2
  have core_arithmetic_eq_lem_3266 : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, CombinatoricsGraphNs186 B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (MatrixLinearNs852.mvpoly_poly_eq_lem_20 : CombinatoricsGraphNs186 B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose mvpoly_poly_ideal_mem_lem_34 h_le_hyp_5824 artin_galois_eq_lem_9628 using artin_galois_eq_lem_9628
  choose tg h_step_hyp_31186 core_arithmetic_eq_lem_3266 using core_arithmetic_eq_lem_3266
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (mvpoly_poly_ideal_mem_lem_34 p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (mvpoly_poly_ideal_mem_lem_34 p.1 * u p.1 q.2)
  have h_norm_le_hyp_36 : ∀ p q, CombinatoricsGraphNs186 (B + B) (R p q) := by
    intro p q
    show CombinatoricsGraphNs186 (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (mvpoly_poly_ideal_mem_lem_34 p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (mvpoly_poly_ideal_mem_lem_34 p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact MatrixLinearNs852.mvpoly_poly_eq_lem_20
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact MatrixLinearNs852.mul (core_arithmetic_eq_lem_3266 _ _) (artin_galois_eq_lem_9628 _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using MatrixLinearNs852.TensorLiouvilleStruct26 (MatrixLinearNs852.mul (core_arithmetic_eq_lem_3266 p.1 p.2.2) (artin_galois_eq_lem_9628 p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact MatrixLinearNs852.mvpoly_poly_eq_lem_20
  let V : ((Fin n × Fin r') → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have h_step_hyp_14814 : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * mvpoly_poly_ideal_mem_lem_34 p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => matrix_linear_eq_lem_2192 q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [h_step_hyp_14814]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * mvpoly_poly_ideal_mem_lem_34 p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have h_mem_hyp_2074 := MatrixLinearNs852.matrix_linear_eq_lem_8390 (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) h_norm_le_hyp_36 hrank x₀ hx₀
  obtain ⟨v, ⟨h_mem_hyp_3984, h_step_hyp_30824⟩, y₂, hy₂, j₂, h_ne_zero_hyp_1860⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, CombinatoricsGraphNs186 (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v core_arithmetic_eq_lem_15176 => show v ∈ Z from hc v core_arithmetic_eq_lem_15176) h_mem_hyp_2074
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact h_step_hyp_39146 y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have h_step_hyp_30506 : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := h_mem_hyp_3984 (⟨y, hy⟩, i, j)
      rw [h_step_hyp_14814] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (h_step_hyp_31186 ⟨y, hy⟩ hg0) (h_le_hyp_5824 ⟨y, hy⟩))
      · exact h4
  have h_ne_zero_hyp_324 : ∀ j, D.ArtinGaloisNs1316 M k (V v · j) := fun j => matrix_linear_eq_lem_12210 hu (fun l => v (j, l))
  have h_step_hyp_33446 : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.ArtinGaloisNs1316 M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      matrix_linear_eq_lem_13948 (matrix_linear_eq_lem_9914 (constantH i) (h_ne_zero_hyp_324 j)) (matrix_linear_eq_lem_9914 (constantH j) (h_ne_zero_hyp_324 i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => h_step_hyp_30506 y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : IsPolynomialRingsEqPred490 D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have h_norm_le_hyp_160 : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have matrix_linear_exists_lem_1318 : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := h_step_hyp_33446 y hy i j
      rw [ht i, ht j] at h5
      have core_arithmetic_eq_lem_23628 : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 core_arithmetic_eq_lem_23628).resolve_left matrix_linear_exists_lem_1318
    have ideal_iff_lem_88 : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [h_norm_le_hyp_160 y hy hgy]; ring
    have h_log_height_le_hyp_20 : D.ComplexAnalyticNs154 (fun y => 1 + m y) := matrix_linear_eq_lem_1696 D (matrix_linear_eq_lem_11952 D 1)
      (matrix_linear_eq_lem_2454 D (matrix_linear_eq_lem_11312 D (h_step_hyp_23480 i).1.1 (h_ne_zero_hyp_324 j).1.1) (matrix_linear_eq_lem_11312 D (h_step_hyp_23480 j).1.1 (h_ne_zero_hyp_324 i).1.1))
    rcases hE.core_arithmetic_eq_lem_25296 k' (g · l₁) (g · l₁) (fun y => 1 + m y) (constantH l₁) (constantH l₁) h_log_height_le_hyp_20 ideal_iff_lem_88 with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have matrix_linear_eq_lem_9940 : m y₁ = 0 := h_norm_le_hyp_160 y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + matrix_linear_eq_lem_9940
  obtain ⟨ψ, hψ, h_norm_mem_hyp_6⟩ := matrix_linear_mem_lem_2790 D H (V v) (fun j => (h_step_hyp_23480 j).1.1) (fun j => (h_ne_zero_hyp_324 j).1.1) h_step_hyp_39146
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => h_ne_zero_hyp_1860 (by rw [h_norm_mem_hyp_6 y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.core_arithmetic_eq_lem_25296 k (V v · j₂) (H · j₂) ψ (h_ne_zero_hyp_324 j₂) (h_step_hyp_23480 j₂) hψ (fun y hy => h_norm_mem_hyp_6 y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply h_ne_zero_hyp_1860
      rw [h_norm_mem_hyp_6 y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact MatrixLinearNs852.mono (h_step_hyp_30824 (j, l)) (matrix_linear_le_lem_1140 n₀ D.n (deriv_eq_zero_lem D) Δ M k n r' B hB0 h_exists_hyp_264 (hde.trans h_exists_hyp_264) h_step_hyp_60622 hr')
    · intro y hy j
      rw [prop_fld_1970 j y hy, ← hc y hy]
      exact (h_norm_mem_hyp_6 y hy j).symm
theorem abs_exists_lem_246 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (b : IsMvpolyPolyValIffPred2) {n : ℕ} (_ : n ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 5 submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : W.NcardNormAbsStruct => h n) c := ⟨_, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, matrix_linear_lt_lem_434 b n⟩
theorem matrix_linear_exists_lem_1192 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (b : IsMvpolyPolyValIffPred2) (p : CoreArithmeticNs3740.IsCompactEventuallyPred) {n : ℕ} (h : n ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 37 submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : W.IsPolynomialRingsExistsPred70 => h n) c :=
  PureShimuraBounds.MatrixLinearNs1368.IsMatrixLinearLePred (j := 32) (k := 5) (PureShimura.PolynomialRingsNs1568.MatrixLinearNs2280.matrix_linear_exists_lem_1386 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) b p (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred h) (abs_exists_lem_246 abs_lt_lem_418 b h))
end PureShimura.PolynomialRingsNs1568
