import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.CombinatoricsGraph.MatrixLinearNs248Abs32
import Proofs.MatrixLinear.KCoreArithmeticNs2252
import Proofs.CoreArithmetic.PolynomialRingsNs1000ExpNormLe
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixMatrix208

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs248
open PureShimura PureShimura.Z PureShimura.H Matrix K Filter Real
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {α : CoreArithmeticNs1920 D.n ℚ} {R r b : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem IsConvexMeasureLePred102 (𝒯 : Finset (Finset (Fin r))) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (B : ContainsSpecialLinear R) (l : r ≤ R) (h : IsArtinGaloisEqPred1512 R G) :
    (MatrixLinearNs1698 (A 60 R) fun p : ℝ × ℝ => ∀ u, G u → PolynomialRingsNs1632 𝒯 p.1 u.2 → PolynomialRingsNs1632 𝒯 p.2 u.1) ∧ MatrixLinearNs1698 (A 60 R) fun t : ℝ => ∀ u, G u → PolynomialRingsNs1632 𝒯 t u.2 := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 B
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) r 0 := ⟨l⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 B) h).sumDef.comp
  exact ⟨polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 B) 60, matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 B) 60⟩
theorem witt_subspace_eq_lem_6 (h : D.MatrixLinearNs62 D α) : MatrixLinearNs898 D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (submoduleMatrixMatrixDef_2 α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.submoduleDef_14 0 ≤ ⊥) u), mulVec_zero]
theorem matrix_eq_zero_lem_4 : submoduleMatrixMatrixDef_2 (0 : CoreArithmeticNs1920 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem norm_abs_le_lem_8 (B : ContainsSpecialLinear R) : ConvexMeasureSitesNs 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) B⟩
theorem norm_le_of_abs_lem {K : ℝ} (o : 0 ≤ K) (h : ∀ i j, |(α i j : ℝ)| ≤ K) : ‖matrix_linear_eq_lem_120 D α y‖ ≤ D.n * (K * ‖y‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 (PolynomialRingsNs1000.matrix_card_abs_le_lem_10 (M := α.map Rat.cast) h y)
variable (C : D.LinearRecurrenceNs6)
theorem IsIdealAbsExistsPred : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 (by decide) dvd_rfl).1
theorem nat_deg_exists_lem_2 (h : y ∈ D.X) : 0 < absDef_32 (C.𝒯 3) (C.θ 3 y) := by
  obtain ⟨T, m, n⟩ := (IsIdealAbsExistsPred C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 ((IsIdealAbsExistsPred C).model.ne y h))⟩
theorem low (artin_galois_le_lem_818 : H.IsExpNormAbsExistsPred2) (sys : IsCoreArithmeticLtPred76) (norm_sum_exists_of_compact_lem : IsExpNormExistsPred26) (h : D.MatrixLinearNs62 D α) (t : ℝ) :
    ∃ c : ℝ, ∀ y ∈ D.X, 0 ≤ t → exp (-t) ≤ core_arithmetic_exists_lem_920 C (matrix_linear_eq_lem_120 D α y) → exp (-c) ≤ core_arithmetic_exists_lem_920 C y := by
  obtain ⟨c, artin_galois_le_lem_818⟩ := artin_galois_le_lem_818 D C
  obtain ⟨c', o, lw⟩ := PolynomialRingsNs1000.exp_norm_le_lem_2 sys norm_sum_exists_of_compact_lem (IsIdealAbsExistsPred C)
  obtain ⟨a, M, 𝒜, M0, -, lv, fa⟩ := ConvexMeasureSitesNs.core_arithmetic_eq_lem_18454 D (∏ p : _ × _, (α⁻¹ p.1 p.2).den) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  obtain ⟨-, ⟨q, -, lv⟩, -⟩ := lv M M0 dvd_rfl
  obtain ⟨K, k⟩ := Finite.exists_le fun p : _ × _ × _ => |(𝒜 p.1 p.2.1 p.2.2 : ℝ)|
  refine ⟨c' * (1 + D.n * (|K| * (c * (1 + t)))), fun y m t0 e => ?_⟩
  obtain ⟨γ, g, n⟩ := artin_galois_le_lem_818 _ (ConvexMeasureSitesNs.core_arithmetic_mem_lem_602 h m) t t0 e
  obtain ⟨i, δ, d, e⟩ := fa _ (PolynomialRingsNs1000.det_eq_lem_318 ⟨ConvexMeasureSitesNs.det_eq_lem_346 h, fun i j => Finset.dvd_prod_of_mem (fun p : _ × _ => (α⁻¹ p.1 p.2).den) (Finset.mem_univ (i, j))⟩ (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (inv_mem g)))
  have m' := ConvexMeasureSitesNs.core_arithmetic_mem_lem_602 (lv i).1.1 (ComplexAnalyticNs6.WittSubspaceNs1056.polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 g) (ConvexMeasureSitesNs.core_arithmetic_mem_lem_602 h m))
  have e' : y = arithmeticAction δ (matrix_linear_eq_lem_120 D (𝒜 i) (arithmeticAction γ (matrix_linear_eq_lem_120 D α y))) := by
    rw [← ConvexMeasureSitesNs.core_arithmetic_mem_lem_614 δ, ← ConvexMeasureSitesNs.submodule_eq_lem_418, ← e, ← PolynomialRingsNs1000.core_arithmetic_mem_lem_614, mul_assoc, show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (L.matrix_linear_eq_lem_8980 (R := ℚ) γ).2, mul_one,
      ← ConvexMeasureSitesNs.submodule_eq_lem_418, nonsing_inv_mul _ (ConvexMeasureSitesNs.det_mem_lem_28 h), ConvexMeasureSitesNs.submodule_eq_lem_66]
  refine (exp_le_exp.2 (neg_le_neg ?_)).trans ((lw _ m').trans_eq ((PolynomialRingsNs1000.combinatorics_graph_eq_lem_78 (IsIdealAbsExistsPred C) m' d).symm.trans (congrArg _ e'.symm)))
  have := (norm_le_of_abs_lem (abs_nonneg K) fun a b => (k (i, a, b)).trans (le_abs_self K)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n (abs_nonneg K)) D.n.cast_nonneg)
  gcongr
theorem ev (c : ℝ) : ∀ᶠ s in atTop, ∀ x, exp (-c) ≤ x → (r : ℝ) ≤ s * x := (eventually_ge_atTop (r * exp c)).mono fun s l x h =>
  le_trans (by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]) (mul_le_mul l h (exp_pos _).le (le_trans (by positivity) l))
theorem matrix_linear_le_lem_1428 (g : PolynomialRingsNs712 F) (s : ContainsSpecialLinear R) (j : ℕ) {x : ℕ} (h : x ≤ PolynomialRingsNs274.tensorPower (PolynomialRingsNs274.tensorPower (F^[j] R))) : x ≤ F^[j + 1] R :=
  h.trans ((PolynomialRingsNs274.mvpoly_poly_le_lem_174 (k := 2) (s.trans (J.abs_le_of_mono_lem_12 g j.zero_le R))).trans (artin_galois_le_lem_1066 g R))

theorem matrix_linear_mem_lem_16 (artin_galois_le_lem_818 : H.IsExpNormAbsExistsPred2) (sys : IsCoreArithmeticLtPred76) (norm_sum_exists_of_compact_lem : IsExpNormExistsPred26) (g : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) : wittDef (IsCombinatoricsGraphLePred60 F) S := fun D R b s l α a y m => by
  have n := nm.nm D 3 R s (norm_abs_le_lem_8 s.1)
  have B := (core_arithmetic_le_lem_846 g s 1).1
  have G := nm.matrixLinearDef_1292 D D α 0 3 3 R s s (norm_abs_le_lem_8 s.1) (norm_abs_le_lem_8 s.1) a.2 (fun _ => PolynomialRingsNs274.polynomial_rings_le_lem_102 (le_trans (by decide) s.1)) (witt_subspace_eq_lem_6 a.1)
  simp only [add_zero] at G
  set C := S.C D
  have o := nat_deg_exists_lem_2 C (ConvexMeasureSitesNs.core_arithmetic_mem_lem_602 a.1 m)
  have h_step_hyp_53632 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := Nat.cast_le.2 (n.r.trans (J.abs_le_of_mono_lem_12 g (a := 1) (by omega) R))
  have k := core_arithmetic_prop_lem_1082 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (IsConvexMeasureLePred102 (C.𝒯 3) B n.r G).1 (fun t => ?_) (fun t t' u _ l h v e d => h v e (combinatorics_graph_ne_zero_lem_142 l d))
    (b := F^[9] R) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans (artin_galois_le_lem_1066 g R)) (by positivity) (fin o ((le n.one o).trans h_step_hyp_53632) ((matrix_linear_le_lem_1428 g s.1 9 (PolynomialRingsNs274.tensor_liouville_le_lem_8
      (le_trans (by nlinarith) (PolynomialRingsNs274.sqrt_norm_sum_le_lem _)) (PolynomialRingsNs274.tensor_liouville_le_lem_8 le_rfl le_rfl))).trans (artin_galois_le_lem_1132 g l))) _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩ ((combinatorics_graph_iff_lem_234 one_ne_zero).2 (combinatorics_graph_lt_lem_714 n.one o (h_step_hyp_53632.trans (div_mul_cancel₀ _ o.ne').ge)))
  · have k := combinatorics_graph_le_lem_1180 ((IsIdealAbsExistsPred C).model.ne y m) ((combinatorics_graph_iff_lem_234 one_ne_zero).1 k)
    rw [← inv_div, inv_pow]
    exact (inv_le_iff_one_le_mul₀' k.1).2 k.2
  · obtain ⟨c, h⟩ := low C artin_galois_le_lem_818 sys norm_sum_exists_of_compact_lem a.1 t
    filter_upwards [ev (r := C.r 3) c]
    rintro u e _ ⟨x, m, v, v', z, z', rfl⟩ d
    have k := combinatorics_graph_le_lem_1180 ((IsIdealAbsExistsPred C).model.ne _ (ConvexMeasureSitesNs.core_arithmetic_mem_lem_602 a.1 m)) ((combinatorics_graph_iff_lem_234 z').1 d)
    exact (combinatorics_graph_iff_lem_234 z).2 (combinatorics_graph_lt_lem_714 n.one (nat_deg_exists_lem_2 C m) (e _ (h x m k.1.le (combinatorics_graph_le_lem_722 k.1 k.2))))

theorem lo (g : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) (nu : IsDetNormEqPred F S) (he : wittDef F S) (core_arithmetic_eq_lem_9302 : IsExpNormExistsPred6 F) (iso : CardStruct2 F) (cm : CombinatoricsGraphNs366 F) (matrix_linear_eq_lem_2250 : MatrixLinearNs698 F) (cn : MatrixLinearNs826 F) :
    IsFinrankExistsPred28 (IsCombinatoricsGraphLePred60 F) S := fun D R b s l y m => by
  have n := nm.nm D 3 R s (norm_abs_le_lem_8 s.1)
  obtain ⟨k, linear_recurrence_eq_lem_486, -, -, polynomial_rings_iff_lem_218, -⟩ := n.bs
  obtain ⟨z, surjDef_24, norm_abs_le_lem_50, zc⟩ := cm.at g s 0 1
  obtain ⟨γ, hγ, a, cs, t, t0, x, artinGaloisDef_1474, tr⟩ := matrix_linear_eq_lem_2250.at g s 0 1 (by omega) y m
  have IsMatrixSumEqPred2 := (cn.at g s 1 2 (by omega) a cs).sys y m γ (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ) ⟨t, t0, x, artinGaloisDef_1474, tr⟩
  replace nu := nu.at g s 0 1
  have s1 := core_arithmetic_le_lem_846 g s 1
  have B := fun j => (core_arithmetic_le_lem_846 g s j).1
  have G := nm.matrixLinearDef_1292 D D 0 z 3 3 _ s1 s1 (norm_abs_le_lem_8 s1.1) (norm_abs_le_lem_8 s1.1) (fun _ _ => PolynomialRingsNs274.polynomial_rings_le_lem_102 (le_trans (by decide) s1.1)) norm_abs_le_lem_50
    ⟨fun _ => by simp, ⟨by rw [matrix_eq_zero_lem_4, mul_zero], zc⟩, fun _ _ => by rw [matrix_eq_zero_lem_4, zero_mulVec, zero_add]; exact surjDef_24.1⟩
  simp only [matrix_eq_zero_lem_4, zero_mulVec, zero_add] at G
  set C := S.C D
  have u : ∀ i j, i ≤ j → F^[i] R ≤ F^[j] R := fun i j h => J.abs_le_of_mono_lem_12 g h R
  have u' : ∀ i j, i ≤ j → ((F^[i] R : ℕ) : ℝ) ≤ (F^[j] R : ℕ) := fun i j h => Nat.cast_le.2 (u i j h)
  have mvpoly_poly_eq_lem_1986 : ∀ j, 1 ≤ F^[j] R := fun j => le_trans (by decide) (B j)
  have h_step_hyp_53632 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := (Nat.cast_le.2 n.r).trans (u' 1 9 (by omega))
  have coreArithmeticDef_2134 : x ∈ IsCoreArithmeticEqPred2670 D (F^[1] R) := by obtain ⟨ρ, l, e⟩ := cs.K; exact artin_galois_prop_lem_1860 l (e ▸ artinGaloisDef_1474)
  have d := core_arithmetic_eventually_lem_98 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (B 2)) (IsConvexMeasureLePred102 (C.𝒯 3) (B 2) (n.r.trans (u 1 2 (by omega))) G).2 (((ev (r := C.r 3) (-log _)).mono fun v e => by
    rintro _ ⟨-, -, _, _, -, z', rfl⟩
    exact (combinatorics_graph_iff_lem_234 z').2 (combinatorics_graph_lt_lem_714 n.one (nat_deg_exists_lem_2 C surjDef_24.1) (e _ (by rw [neg_neg, exp_log (nat_deg_exists_lem_2 C surjDef_24.1)]))))) (b := F^[9] R) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans (artin_galois_le_lem_1066 g R)) le_rfl _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩
  replace d := combinatorics_graph_le_lem_1180 ((IsIdealAbsExistsPred C).model.ne z surjDef_24.1) ((combinatorics_graph_iff_lem_234 one_ne_zero).1 d)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (F^[9] R : ℕ) * ((F^[9] R : ℕ) * ((F^[9] R : ℕ) + 2)) := ⟨_, rfl⟩
  have P : ∀ j ≤ 9, ∀ w : IsPolynomialRingsEqPred490 D.n ℝ, ‖w‖ ≤ (F^[1] R : ℕ) + 1 → mvpoly_poly_coeff_ne_zero_lem (F^[j] R) w ≤ exp p := fun j h w e =>
    hp ▸ combinatorics_graph_eq_lem_5482 (by positivity) (u' j 9 h) (by linarith [u' 1 9 (by omega)])
  have Q : ∀ w ∈ IsCoreArithmeticEqPred2670 D (F^[1] R), 1 ≤ exp p * ‖C.θ 3 w‖ := fun w e =>
    (nu w e.1).2.trans (mul_le_mul_of_nonneg_right (P 1 (by omega) w (e.2.trans (lt_add_one _).le)) (norm_nonneg _))
  obtain ⟨i, polynomial_rings_eq_lem, hi⟩ := core_arithmetic_le_lem_1308 n.one (combinatorics_graph_le_lem_722 d.1 d.2) (Q z surjDef_24) h_step_hyp_53632
  obtain ⟨α, a1, a2, a3⟩ : ∃ α, ArtinGaloisNs2100 D (F^[2] R) α ∧ ‖matrix_linear_eq_lem_120 D α x - x‖ ≤ 1 / (F^[1] R : ℕ) ∧
      exp (-((F^[9] R : ℕ) + (F^[9] R : ℕ) + p + p + 1)) ≤ ‖C.θ 3 (matrix_linear_eq_lem_120 D α x) i‖ := by
    by_contra! c
    have := hi.trans ((core_arithmetic_eq_lem_9302.at g s 1 2 (by omega) k linear_recurrence_eq_lem_486 _ _ (polynomial_rings_iff_lem_218 i) x coreArithmeticDef_2134 (fun α a b => (c α a b).le) z surjDef_24.1).trans
      (mul_le_mul_of_nonneg_left (P 2 (by omega) z (surjDef_24.2.trans (lt_add_one _).le)) (exp_pos _).le))
    rw [← exp_add, exp_le_exp] at this
    linarith
  have polynomial_rings_le_lem_1128 : ‖matrix_linear_eq_lem_120 D α x‖ ≤ (F^[1] R : ℕ) + 1 := (norm_le_insert' _ x).trans
    (add_le_add coreArithmeticDef_2134.2 (a2.trans ((one_div _).trans_le (Nat.cast_inv_le_one _))))
  obtain ⟨j, matrix_linear_mem_of_norm_lem_8, hj⟩ := core_arithmetic_le_lem_1308 n.one (sum_le_lem_8 (sqrtNormIntegralDef polynomial_rings_eq_lem a3 ((nu _ (ConvexMeasureSitesNs.core_arithmetic_mem_lem_602 a1.1 coreArithmeticDef_2134.1)).1.trans (P 1 (by omega) _ polynomial_rings_le_lem_1128)))
    (he.at g s 2 9 (by omega) α a1 x coreArithmeticDef_2134.1) (mvpoly_poly_eq_lem_1986 9)) (Q x coreArithmeticDef_2134) h_step_hyp_53632
  have MatrixLinearNs1486 := B 9
  obtain ⟨β, c1, c2⟩ := iso.at g s (9 + 1) 11 (by omega) k (linear_recurrence_eq_lem_486.trans (u 1 _ (by omega))) _ 1 a (artin_galois_exists_lem_44 cs (u 1 _ (by omega))) (polynomial_rings_iff_lem_218 j)
    (fun w e => (norm_le_pi_norm _ j).trans ((nu w e).1.trans ((norm_le_lem_670 (u 1 _ (by omega))).trans (one_mul _).ge))) x artinGaloisDef_1474
    (inj_eq_lem_154 hj ((polynomial_rings_le_lem_8 (Nat.ofNat_le_cast.2 MatrixLinearNs1486) hp).trans (Nat.cast_pow _ 5).ge) (matrix_linear_le_lem_1428 g s.1 9 (PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem
      (le_trans (le_trans (by decide) MatrixLinearNs1486) ((PolynomialRingsNs274.matrix_linear_exists_lem_1464 _).trans le_self_add))
      ((PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem le_self_add (le_trans (le_trans (by decide) MatrixLinearNs1486) le_self_add)).trans le_self_add)))) t t0 _ tr
  have e1 : ((F^[11] R : ℕ) : ℝ) + 1 ≤ (F^[11 + 1] R : ℕ) := by
    exact_mod_cast matrix_linear_le_lem_1428 g s.1 11 (le_trans (le_trans (by nlinarith) (PolynomialRingsNs274.sqrt_norm_sum_le_lem _)) (PolynomialRingsNs274.matrix_linear_exists_lem_1464 _))
  have e2 := (norm_le_of_abs_lem (y := arithmeticAction γ y) (Nat.cast_nonneg _) fun i j => le_trans (by simpa using (CoreArithmeticNs186.norm_le_lem_130 _ _ (K.P.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (c1.2 i j))).1) e1).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.2.1.1).trans (u' 0 (11 + 1) (by omega))) (by positivity))
  rw [one_mul] at c2
  have matrix_linear_eq_lem_9940 := sum_le_lem_8 (sqrtNormIntegralDef matrix_linear_mem_of_norm_lem_8 (le_trans (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (u' 11 (11 + 1) (by omega)) (by positivity)))) c2)
    ((nu _ (ConvexMeasureSitesNs.core_arithmetic_mem_lem_602 c1.1 tr.1)).1.trans (combinatorics_graph_eq_lem_5482 (by positivity) (u' 1 (11 + 1) (by omega)) (add_le_add le_rfl e2)))) (he.at g s 11 (11 + 1) (by omega) β c1 _ tr.1) (mvpoly_poly_eq_lem_1986 _)
  refine (exp_le_exp.2 (neg_le_neg ((polynomial_rings_not_lem_24 (Nat.ofNat_le_cast.2 (B _)) (norm_nonneg y) (IsMatrixSumEqPred2.trans
    (mul_le_mul_of_nonneg_right (u' 2 _ (by omega)) (by positivity)))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))).trans
    (matrix_linear_eq_lem_9940.trans_eq (PolynomialRingsNs1000.combinatorics_graph_eq_lem_78 (IsIdealAbsExistsPred C) m hγ))
  exact_mod_cast (matrix_linear_le_lem_1428 g s.1 (11 + 1) ((PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem le_self_add (le_trans (le_trans (by decide) (B _)) le_self_add)).trans (PolynomialRingsNs274.matrix_linear_exists_lem_1464 _))).trans (artin_galois_le_lem_1132 g l)

end PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs248
