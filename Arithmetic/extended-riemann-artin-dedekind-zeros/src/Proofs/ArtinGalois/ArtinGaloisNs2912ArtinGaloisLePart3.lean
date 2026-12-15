module
public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGalois568
public import Proofs.CoreArithmetic.CoreArithmeticNs3248CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs2912
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2506

theorem artin_galois_le_lem_1842 {a s x ε : ℝ} (ha0 : 0 ≤ a) (convex_measure_prop_lem_1812 : a ≤ s) (hx : -ε ≤ x) (hε : 0 ≤ ε) :
    -(s * ε) ≤ a * x := by
  nlinarith [mul_le_mul_of_nonneg_left hx ha0, mul_le_mul_of_nonneg_right convex_measure_prop_lem_1812 hε]

theorem artin_galois_le_lem_102 (S : Local2.CoreArithmeticNs3248.CoreArithmeticNs3722) (j : ℕ) : S.N j ≤ S.N 0 := by
  unfold Local2.CoreArithmeticNs3248.CoreArithmeticNs3722.N
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne S.P))
  have := Nat.mul_le_mul_right (S.υ + 1) (Nat.sub_le S.r j)
  simp only [Nat.sub_zero]
  omega

theorem log_card_le_lem_286 (E : SchemesCurvesNs564 L) {q : ℕ} (polynomial_rings_eq_lem_1442 : 0 < q) (hq : q ≤ E.top) :
    (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 6 := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.core_arithmetic_le_lem_6742
  have h_eq_hyp_7458 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_diff_hyp
  have h_log_le_hyp_682 : 0 ≤ Real.log E.Z := Real.log_nonneg val_fld_588
  have h_step_hyp_23164 : (0 : ℝ) < q := by exact_mod_cast polynomial_rings_eq_lem_1442
  have hqt : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast hq
  have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
    rw [SchemesCurvesNs564.top, Nat.cast_pow, Real.log_pow]
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl : Real.log q ≤ Real.log (E.top : ℝ) := Real.log_le_log h_step_hyp_23164 hqt
  have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h_le_hyp_7330 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z := mul_le_mul hceil h_eq_hyp_7458 (mul_nonneg hD0 h_le_hyp_7330) (by positivity)
    _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_log_card_le_hyp_24 (by positivity)
    _ ≤ E.Z ^ 6 := by
        have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ val_fld_588 (by norm_num)
        have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
        rw [e]; linarith

theorem sum_le_lem_506 {r β Z T e : ℝ} (k : ℕ) (hβ : 0 < β) (IsConvexMeasureExistsPred82 : 1 ≤ Z) (hr : r ≤ Z) (hT : 100 ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ (k + 8) ≤ 1) (hZT : Z ^ (k + 8) ≤ T) :
    (r + 1) * (β * Z * (e * T ^ 2)) ≤ β * (Z ^ k)⁻¹ := by
  have h_diff_hyp : 0 < Z := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have h_lt_hyp_1880 : 0 < Z ^ k := pow_pos h_diff_hyp k
  have hZ2 : Z ^ (k + 2) ≤ T := le_trans (pow_le_pow_right₀ IsConvexMeasureExistsPred82 (by omega)) hZT
  have h_le_hyp_3254 : e * T ^ 3 * 100 ≤ 1 := by
    have h1 : T ^ 3 * 100 ≤ T ^ (k + 8) := by
      calc T ^ 3 * 100 ≤ T ^ 3 * T := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = T ^ 4 := by ring
        _ ≤ T ^ (k + 8) := pow_le_pow_right₀ (by linarith) (by omega)
    calc e * T ^ 3 * 100 = e * (T ^ 3 * 100) := by ring
      _ ≤ e * T ^ (k + 8) := mul_le_mul_of_nonneg_left h1 he0
      _ ≤ 1 := he
  have h_eq_hyp_1326 : (r + 1) * (Z * (e * T ^ 2)) * Z ^ k ≤ 1 := by
    have hr1 : r + 1 ≤ 2 * Z := by linarith
    have hA : 0 ≤ Z * (e * T ^ 2) * Z ^ k := by positivity
    calc (r + 1) * (Z * (e * T ^ 2)) * Z ^ k = (r + 1) * (Z * (e * T ^ 2) * Z ^ k) := by ring
      _ ≤ 2 * Z * (Z * (e * T ^ 2) * Z ^ k) := mul_le_mul_of_nonneg_right hr1 hA
      _ = 2 * Z ^ (k + 2) * (e * T ^ 2) := by ring
      _ ≤ 2 * T * (e * T ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = 2 * (e * T ^ 3) := by ring
      _ ≤ 1 := by linarith
  have e1 : (r + 1) * (β * Z * (e * T ^ 2)) = β * ((r + 1) * (Z * (e * T ^ 2))) := by ring
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  have e2 : (r + 1) * (Z * (e * T ^ 2)) = (r + 1) * (Z * (e * T ^ 2)) * Z ^ k * (Z ^ k)⁻¹ := by
    rw [mul_assoc _ (Z ^ k), mul_inv_cancel₀ h_lt_hyp_1880.ne', mul_one]
  rw [e2]
  exact mul_le_of_le_one_left (inv_nonneg.2 h_lt_hyp_1880.le) h_eq_hyp_1326

end ArtinGaloisNs2506

theorem artin_galois_le_lem_3658 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      ∀ {m : ℕ} (C : towerBound → Fin m), MatrixLinearNs1134 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      IsConvexMeasureEqPred184 C (fun ω => (F.X.V ω, F.X.A ω)) →
      IsConvexMeasureEqPred184 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ tensorLiouvilleDef_126 F.B (artinGaloisDef_1460 F C) := by
  intro k
  refine ⟨0, k + 8, ?_⟩
  intro E hE F _ m C hU hC _
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have hcR : k + 8 ≤ E.matrixDef_284 := hE.1
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have h_le_hyp_13692 : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ E.sc.e := E.sc.polynomial_rings_lt_lem_40.le
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ (k + 8) ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
      E.exp_eventually_lem_18.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hcR))
    calc E.sc.e * E.sc.T ^ (k + 8) ≤ (E.sc.T ^ (k + 8))⁻¹ * E.sc.T ^ (k + 8) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h_le_hyp_1576 : E.Z ^ 4 ≤ E.sc.T := le_trans (pow_le_pow_right₀ val_fld_588 (by omega)) hZT
  have h_le_hyp_9442 : E.Z ^ 8 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 8 = (E.Z ^ 4) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) h_le_hyp_1576 2
  have h_le_hyp_7770 : E.Z ^ 6 ≤ E.Z ^ 8 := pow_le_pow_right₀ val_fld_588 (by norm_num)
  have h_lin_indep_hyp_70 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.prop_fld_1690
  have h_step_hyp_592 : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_le_hyp_13118 : F.S.N 0 ≤ E.top :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
  have h_step_hyp_61424 : MatrixLinearNs1134 (F.X.X 0) := by
    have h := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → convexMeasureDef_696 E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) →+
        convexMeasureDef_696 E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact MatrixLinearNs1134.comp h (convex_measure_prop_of_surj_lem_8 g hg)
  obtain ⟨h_step_hyp_55882, h_eq_hyp_7768, -⟩ := convex_measure_iff_lem_102.mp hU
  have h_step_hyp_43610 : ∀ j : Fin F.S.r, MatrixLinearNs1134 (F.X.H j) := fun j => (convex_measure_iff_lem_316.mp h_step_hyp_55882).1 j
  have h_step_hyp_36222 : ∀ j : Fin F.S.r, H (F.X.H j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(h_step_hyp_43610 j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h_abs_hyp_8 : F.S.IsSubmoduleIffPred60 j ≤ E.top := by
      have h1 : F.S.IsSubmoduleIffPred60 j ≤ F.S.N j := by
        rw [Local2.CoreArithmeticNs3248.CoreArithmeticNs3722.core_arithmetic_lt_lem_248]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans ((ArtinGaloisNs2506.artin_galois_le_lem_102 F.S j).trans h_le_hyp_13118)
    have := ArtinGaloisNs2506.log_card_le_lem_286 E (Nat.pos_of_ne_zero (NeZero.ne _)) h_abs_hyp_8
    linarith
  have h_le_hyp_4984 : MatrixLinearNs1134 (fun ω => (F.X.V ω, F.X.A ω)) := by
    let f : convexMeasureDef_696 E.w.D F.S.Ω × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef × ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) →+ convexMeasureDef_696 E.w.D F.S.cardSumZmodDef × ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N (j + 1))) :=
      ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)).comp (AddMonoidHom.snd _ _)
    have hf : Function.Surjective f := by
      rintro ⟨v, a⟩
      exact ⟨(0, v, a, 0), rfl⟩
    exact MatrixLinearNs1134.comp F.X.deriv_norm_eventually_lem (convex_measure_prop_of_surj_lem_8 f hf)
  have h_step_hyp_45906 : H (fun ω => (F.X.V ω, F.X.A ω)) ≤ E.sc.T ^ 2 := by
    have h_step_hyp_50254 : F.S.cardSumZmodDef ≤ E.top := by
      have h1 : F.S.cardSumZmodDef ≤ F.S.N 0 := by
        rw [Local2.CoreArithmeticNs3248.CoreArithmeticNs3722.core_arithmetic_eq_lem_10904]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans h_le_hyp_13118
    have hcard : Fintype.card (convexMeasureDef_696 E.w.D F.S.cardSumZmodDef × ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N (j + 1)))) ≤
        E.top ^ Fintype.card E.w.D * (E.top ^ Fintype.card E.w.D) ^ F.S.r := by
      simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
      refine Nat.mul_le_mul (Nat.pow_le_pow_left h_step_hyp_50254 _) ((Finset.prod_le_prod' fun j _ =>
        Nat.pow_le_pow_left ((ArtinGaloisNs2506.artin_galois_le_lem_102 F.S _).trans h_le_hyp_13118) _).trans (le_of_eq ?_))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h_le_hyp_4984.H]
    have hpos : (0 : ℝ) < Fintype.card (convexMeasureDef_696 E.w.D F.S.cardSumZmodDef × ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N (j + 1)))) := by
      exact_mod_cast Fintype.card_pos
    have core_arithmetic_prop_lem_1342 := ArtinGaloisNs2506.log_card_le_lem_286 E h_step_hyp_592 le_rfl
    have h_step_hyp_21644 : (1 : ℝ) ≤ E.top := by exact_mod_cast h_step_hyp_592
    have hlt : 0 ≤ Real.log (E.top : ℝ) := Real.log_nonneg h_step_hyp_21644
    refine (Real.log_le_log hpos (Nat.cast_le.mpr hcard)).trans ?_
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have h1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ)) ≤ E.Z * E.Z ^ 6 :=
      mul_le_mul h_lin_indep_hyp_70 core_arithmetic_prop_lem_1342 (mul_nonneg (Nat.cast_nonneg _) hlt) (by linarith)
    have h7 : E.Z ^ 7 * 2 ≤ E.Z ^ 8 := by
      have witt_subspace_eq_lem_2668 : E.Z ^ 8 = E.Z ^ 7 * E.Z := by ring
      rw [witt_subspace_eq_lem_2668]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_le_hyp_11184 : E.Z ^ 6 ≤ E.Z ^ 7 := pow_le_pow_right₀ val_fld_588 (by norm_num)
    have h_eq_hyp_5750 : E.Z * E.Z ^ 6 = E.Z ^ 7 := by ring
    nlinarith [core_arithmetic_prop_lem_1342, h1, h7, h_le_hyp_11184, h_le_hyp_9442]
  have h_step_hyp_59074 : H C ≤ E.sc.T ^ 2 := (log_card_sum_le_lem_82 h_le_hyp_4984.1 hC).trans h_step_hyp_45906
  have hc1 : 1 ≤ E.matrixDef_284 := by omega
  have h_step_hyp_36928 : ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨F.artin_galois_le_lem_3760.1, F.artin_galois_le_lem_3760.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, F.artin_galois_le_lem_3760.2.2.2.1⟩
  have h_step_hyp_16070 : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H j)) := fun j =>
    ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_zmod_lem_148 E.ℛ hc1 h_step_hyp_36928 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424 (h_step_hyp_43610 j).1 (h_step_hyp_36222 j)
  have h_step_hyp_20768 : -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W C) :=
    ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_zmod_lem_148 E.ℛ hc1 h_step_hyp_36928 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424 h_eq_hyp_7768.1 h_step_hyp_59074
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have h_step_hyp_59072 : F.σ F.r = 0 := F.prop_fld_2094 F.r le_rfl
  have h_le_hyp_11494 : 0 ≤ F.σ 0 := h_step_hyp_59072 ▸ F.val_fld_1466 (Nat.zero_le F.r)
  have h_step_hyp_20204 : F.σ 0 ≤ E.g.β * E.Z := F.prop_fld_866 0
  have h_abs_hyp_36 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤
      tensorLiouvilleDef_126 F.B ((F.σ 0 - F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H j)) := by
    intro j
    have hj : (j : ℕ) ≤ F.r := by have := j.2; have h2 := F.r_eq; omega
    have h_step_hyp_7262 : 0 ≤ F.σ j := h_step_hyp_59072 ▸ F.val_fld_1466 hj
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5064, Real.coe_toNNReal _ (sub_nonneg.mpr (F.val_fld_1466 (Nat.zero_le _)))]
    exact ArtinGaloisNs2506.artin_galois_le_lem_1842 (sub_nonneg.mpr (F.val_fld_1466 (Nat.zero_le _))) (by linarith) (h_step_hyp_16070 j) hε0
  have h_step_hyp_27472 : -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ tensorLiouvilleDef_126 F.B ((F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W C) := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5064, Real.coe_toNNReal _ h_le_hyp_11494]
    exact ArtinGaloisNs2506.artin_galois_le_lem_1842 h_le_hyp_11494 h_step_hyp_20204 h_step_hyp_20768 hε0
  have hsum : -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤
      tensorLiouvilleDef_126 F.B (core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H j)) := by
    refine le_trans ?_ (PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 F.B Finset.univ _)
    calc -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)))
        = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => h_abs_hyp_36 j
  have prod_prop_lem := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_3684 F.B
    (core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H j))
    ((F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W C)
  have h_eq_hyp_4688 := ArtinGaloisNs2506.sum_le_lem_506 k h_ne_zero_hyp_1696 val_fld_588 h_lin_indep_hyp_70 h_le_hyp_13692 he0 h_ideal_eq_hyp_18 hZT
  have matrix_linear_le_lem_250 : -(((F.S.r : ℝ) + 1) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤ tensorLiouvilleDef_126 F.B (artinGaloisDef_1460 F C) :=
    le_trans (by linarith) prod_prop_lem
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs2912

end
