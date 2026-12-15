module

public import Proofs.ArtinGalois.ArtinGaloisNs942MatrixLinearNs2588
public import Proofs.ArtinGalois.ArtinGaloisNs1792ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs176ArtinGaloisEq
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.ArtinGalois.ArtinGaloisNs776CardLe50
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ModelMvpolyPolyEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs1670ArtinGaloisEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart15

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1792

variable {E : SchemesCurvesNs564 L}

theorem convex_measure_prop_lem_1572 {Γ Δ : Type} {Y : towerBound → Γ} {Z : towerBound → Δ} (h : IsConvexMeasureEqPred184 Y Z) {y : E.w.W.M.F} (hy : ConvexMeasureConeNs2 Y y) :
    ConvexMeasureConeNs2 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem artin_galois_le_lem_3394 {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) (hy : 1 ≤ y) : x ≤ y := by
  by_contra hc
  push_neg at hc
  have h1 : 1 < x := lt_of_le_of_lt hy hc
  nlinarith

theorem convex_measure_le_lem_1508 (x y : E.w.W.M.F) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_eq_lem_7224 x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem witt_subspace_le_lem_456 (E : SchemesCurvesNs564 L) (y x x' : E.w.W.M.F) :
    E.S.b y (E.S.nu_2 x) - 2 * norm_integral_eq_of_measurable_lem y * dist x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 ≤ E.S.b y (E.S.nu_2 x') := by
  have h0 : E.S.norm_iff_lem.convex_measure_eq_lem_7024 (E.S.norm_iff_lem.nu_2 x) = 0 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 x x).2.1
  have h_deriv_hyp_28 : E.S.norm_iff_lem.convex_measure_eq_lem_7024 (E.S.norm_iff_lem.nu_2 x') = 0 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 x' x').2.1
  have hd : dist (E.S.norm_iff_lem.nu_2 x) (E.S.norm_iff_lem.nu_2 x') ≤ dist x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 x x').1
  have hl := E.S.norm_iff_lem.abs_le_lem_950 y h0 h_deriv_hyp_28
  have hy : 0 ≤ norm_integral_eq_of_measurable_lem y := dist_nonneg
  have : 2 * norm_integral_eq_of_measurable_lem y * dist (E.S.norm_iff_lem.nu_2 x) (E.S.norm_iff_lem.nu_2 x') ≤ 2 * norm_integral_eq_of_measurable_lem y * dist x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have := (abs_le.mp hl).2
  show E.S.norm_iff_lem.b y (E.S.norm_iff_lem.nu_2 x) - _ ≤ E.S.norm_iff_lem.b y (E.S.norm_iff_lem.nu_2 x')
  linarith

theorem artin_galois_eq_lem_3944 (F : E.ArtinGaloisNs662) (j : Fin F.S.r) (ω : towerBound) :
    F.X.X' j ω = MatrixLinearNs2588 F j ω + Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (F.X.U ω j) := by
  unfold MatrixLinearNs2588
  exact (sub_add_cancel _ _).symm

theorem artin_galois_eq_lem_3758 (F : E.ArtinGaloisNs662) : MatrixLinearNs1134 (F.X.X 0) := by
  have h := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
  have h1 := MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.snd h)
  exact (convex_measure_iff_lem_316.1 h1).1 ⟨0, by omega⟩

theorem artin_galois_eq_lem_6354 (F : E.ArtinGaloisNs662) : MatrixLinearNs1134 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  MatrixLinearNs1134.computable_eq_lem_10 (F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl)

theorem core_arithmetic_prop_of_zmod_lem_76 (F : E.ArtinGaloisNs662) : MatrixLinearNs1134 fun ω (j : Fin F.S.r) => (MatrixLinearNs2588 F j ω, F.X.U ω j) := by
  have h := F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → convexMeasureDef_696 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) ≃
      ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N j) × convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → convexMeasureDef_696 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (j : Fin F.S.r) => (MatrixLinearNs2588 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e
  exact MatrixLinearNs1134.computable_eq_lem_10 h2

theorem card_prop_lem_98 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    dist (F.u ⊞₂ artinGaloisDef_930 F) (artinGaloisDef_738 F ⊞₂ artinGaloisDef_930 F) ^ 2 ≤
      (E.A : ℝ) ^ 2 * (8 * F.S.r * (10 * E.sc.T ^ 2) * (3 * (E.sc.e * E.sc.T ^ 2))) := by
  classical
  obtain ⟨c₁, h₁⟩ := artin_galois_le_lem_1708 (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (by omega)
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h_le_hyp_13692 : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ val_fld_588 (by omega : c₁ + 10 ≠ 0)).trans hZc
  have h_step_hyp_60940 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (ArtinGaloisNs1214.ArtinGaloisNs776.card_le_lem_50 E).trans hZT
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [SchemesCurvesNs564.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)]
  have h_ne_zero_hyp_1368 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hcR
  have norm_le_lem_26 : 2 ≤ E.matrixDef_284 := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.prop_fld_1336.trans F.combinatorics_graph_le_lem_680
  have h_step_hyp_36928 : ∀ j, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.prop_fld_2122, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F j⟩
  have h_step_hyp_14174 : ∀ i : Fin F.S.r, ConvexMeasureNs1540 E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have h_le_hyp_11494 : ∀ i : Fin F.S.r, 0 ≤ F.σ i := by
    intro i
    have h1 := F.val_fld_1466 (show (i : ℕ) ≤ F.r by have := i.isLt; omega)
    rw [F.prop_fld_2094 F.r le_rfl] at h1
    exact h1
  have h_le_hyp_9500 : MatrixLinearNs1134 fun ω (j : Fin F.S.r) => (MatrixLinearNs2588 F j ω, F.X.U ω j) := core_arithmetic_prop_of_zmod_lem_76 F
  have h_step_hyp_61630 : ∀ i : Fin F.S.r, MatrixLinearNs1134 fun ω => (MatrixLinearNs2588 F i ω, F.X.U ω i) := fun i =>
    (convex_measure_iff_lem_316.1 h_le_hyp_9500).1 i
  have h_card_le_hyp_42 : ∀ i : Fin F.S.r, MatrixLinearNs1134 (MatrixLinearNs2588 F i) := fun i => MatrixLinearNs1134.computable_eq_lem_10 (h_step_hyp_61630 i)
  have h_step_hyp_31472 : ∀ i : Fin F.S.r, MatrixLinearNs1134 fun ω => F.X.U ω i := fun i => MatrixLinearNs1134.snd (h_step_hyp_61630 i)
  have hUX' : ∀ i : Fin F.S.r, MatrixLinearNs1134 (F.X.X' i) := fun i =>
    (convex_measure_iff_lem_316.1 (artin_galois_eq_lem_6354 F)).1 i
  have h_step_hyp_52110 : ∀ i : Fin F.S.r, IsConvexMeasureEqPred184 (F.X.X' i) fun ω => (MatrixLinearNs2588 F i ω, F.X.U ω i) := by
    intro i ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [artin_galois_eq_lem_3944 F i ω, artin_galois_eq_lem_3944 F i ω', h1, h2]
  set a : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.matrix_linear_exists_lem_470 (F.e i) (F.S.N i) (F.X.X' i) with ha
  set a' : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.matrix_linear_exists_lem_470 (F.e i) F.S.IsDetNormEqPred (fun ω => F.X.U ω i) with ha'
  set s : Fin F.S.r → ℝ≥0 := fun i => (F.σ i / E.A).toNNReal with hs
  set b : Fin F.S.r → E.w.W.M.F := fun i => s i • IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F i) with hb
  set c : Fin F.S.r → E.w.W.M.F := fun i => a' i ⊞₂ b i with hc
  have haN : ∀ i, ConvexMeasureConeNs14 (a i) := fun i => E.ℛ.coreArithmeticDef_824 (F.X.X' i) (h_step_hyp_36928 i) (h_step_hyp_14174 i) (hUX' i)
  have h_step_hyp_8392 : ∀ i, ConvexMeasureConeNs14 (a' i) := fun i => E.ℛ.coreArithmeticDef_824 _ (h_step_hyp_36928 i) F.val_fld_1712 (h_step_hyp_31472 i)
  have h_le_hyp_5800 : ∀ i, ConvexMeasureConeNs14 (b i) := fun i => (convex_measure_eq_lem_3042 (h_card_le_hyp_42 i).1 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F i))).smul _
  have h_le_hyp_2026 : ∀ i, ConvexMeasureConeNs14 (c i) := fun i => (E.w.toExt.convex_measure_prop_lem_88).2.1 _ _ (h_step_hyp_8392 i) (h_le_hyp_5800 i)
  have haF : ∀ i, ConvexMeasureConeNs2 (fun ω => (MatrixLinearNs2588 F i ω, F.X.U ω i)) (a i) := fun i =>
    convex_measure_prop_lem_1572 (h_step_hyp_52110 i) (E.ℛ.fix (F.X.X' i) (h_step_hyp_36928 i) (h_step_hyp_14174 i) (hUX' i))
  have h_mem_hyp_404 : ∀ i, ConvexMeasureConeNs2 (fun ω => (MatrixLinearNs2588 F i ω, F.X.U ω i)) (a' i) := fun i =>
    convex_measure_prop_lem_1572 (fun ω ω' h => congrArg Prod.snd h) (E.ℛ.fix _ (h_step_hyp_36928 i) F.val_fld_1712 (h_step_hyp_31472 i))
  have hbF : ∀ i, ConvexMeasureConeNs2 (fun ω => (MatrixLinearNs2588 F i ω, F.X.U ω i)) (b i) := fun i =>
    (closed_abs_eq_lem_2 _).1.smul _ _ (convex_measure_prop_lem_1572 (fun ω ω' h => congrArg Prod.fst h) (convex_measure_eq_lem_6708 (h_card_le_hyp_42 i).1))
  have hcF : ∀ i, ConvexMeasureConeNs2 (fun ω => (MatrixLinearNs2588 F i ω, F.X.U ω i)) (c i) := fun i =>
    (closed_abs_eq_lem_2 _).1.box _ (h_mem_hyp_404 i) _ (hbF i)
  have h_step_hyp_26376 : (1 : ℝ) ≤ 2 * E.sc.T ^ 2 := by nlinarith
  have hrd : ∀ i (q : ℕ) [NeZero q] (X : towerBound → convexMeasureDef_696 E.w.D q), ConvexMeasureNs1540 E.w E.sc F.m' q → MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (F.e i) q X) ≤ 2 * E.sc.T ^ 2 := by
    intro i q _ X hq hX
    have h := ArtinDedekindLSeries.ArtinGaloisNs36.card_le_lem_448 E.ℛ hc1 norm_le_lem_26 (h_step_hyp_36928 i) hq hX
    refine artin_galois_le_lem_3394 dist_nonneg (h.trans ?_) h_step_hyp_26376
    nlinarith
  have hna : ∀ i, norm_integral_eq_of_measurable_lem (a i) ≤ 10 * E.sc.T ^ 2 := fun i => (hrd i _ _ (h_step_hyp_14174 i) (hUX' i)).trans (by nlinarith)
  have h_step_hyp_52752 : ∀ i, norm_integral_eq_of_measurable_lem (a' i) ≤ 2 * E.sc.T ^ 2 := fun i => hrd i _ _ F.val_fld_1712 (h_step_hyp_31472 i)
  have hnb : ∀ i, norm_integral_eq_of_measurable_lem (b i) ≤ E.sc.T := by
    intro i
    have hq := (h_step_hyp_14174 i).2
    have hF := SchemesCurvesNs564.log_card_eq_lem_40 E (MatrixLinearNs2588 F i) (h_card_le_hyp_42 i)
    have hcard : Real.log (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N i))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N i) := by
      have : (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N i)) : ℝ) = ((F.S.N i : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [convexMeasureDef_696, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    have h_step_hyp_45158 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F i)) ≤ E.sc.T :=
      artin_galois_le_lem_3394 dist_nonneg (by rw [hF, hcard]; exact hq) val_fld_5822
    have hs1 : (s i : ℝ) ≤ 1 := by
      simp only [hs, Real.coe_toNNReal']
      refine max_le ?_ zero_le_one
      rw [div_le_one h_ne_zero_hyp_1368, hA]
      exact F.prop_fld_866 i
    show norm_integral_eq_of_measurable_lem (s i • IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F i)) ≤ E.sc.T
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    calc (s i : ℝ) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F i)) ≤ 1 * E.sc.T :=
          mul_le_mul hs1 h_step_hyp_45158 dist_nonneg zero_le_one
      _ = E.sc.T := one_mul _
  have hnc : ∀ i, norm_integral_eq_of_measurable_lem (c i) ≤ 10 * E.sc.T ^ 2 := by
    intro i
    have h := convex_measure_le_lem_1508 (E := E) (a' i) (b i)
    have := h_step_hyp_52752 i
    have := hnb i
    show norm_integral_eq_of_measurable_lem (a' i ⊞₂ b i) ≤ _
    nlinarith
  have h_lt_hyp_2200 : ∀ i, norm_integral_eq_of_measurable_lem (b i) ≤ 10 * E.sc.T ^ 2 := fun i => (hnb i).trans (by nlinarith)
  have hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := fun i => h₁ E h_step_hyp_23638 F i
  have hd' : ∀ i, dist (a' i ⊞₂ b i) (c i) ≤ 0 := fun i => by simp [hc]
  have h1 := ArtinGaloisNs176.artin_galois_prop_lem_1790 E.w (fun i ω => (MatrixLinearNs2588 F i ω, F.X.U ω i)) h_le_hyp_9500 a b c
    (10 * E.sc.T ^ 2) (3 * (E.sc.e * E.sc.T ^ 2)) haN h_le_hyp_5800 h_le_hyp_2026 haF hbF hcF hna h_lt_hyp_2200 hnc hd
  have h2 := ArtinGaloisNs176.artin_galois_prop_lem_1790 E.w (fun i ω => (MatrixLinearNs2588 F i ω, F.X.U ω i)) h_le_hyp_9500 a' b c
    (10 * E.sc.T ^ 2) 0 h_step_hyp_8392 h_le_hyp_5800 h_le_hyp_2026 h_mem_hyp_404 hbF hcF (fun i => (h_step_hyp_52752 i).trans (by nlinarith)) h_lt_hyp_2200 hnc hd'
  rw [mul_zero] at h2
  have h_le_hyp_11598 : dist (core_arithmetic_prop_lem_1546 Finset.univ a' ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) (core_arithmetic_prop_lem_1546 Finset.univ c) = 0 := by
    have := sq_nonneg (dist (core_arithmetic_prop_lem_1546 Finset.univ a' ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) (core_arithmetic_prop_lem_1546 Finset.univ c))
    have h3 : dist (core_arithmetic_prop_lem_1546 Finset.univ a' ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) (core_arithmetic_prop_lem_1546 Finset.univ c) ^ 2 = 0 := le_antisymm h2 this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
  rw [Fintype.card_fin] at h1
  have mvpoly_poly_supp_mem_lem_114 : ∀ i : Fin F.S.r, (F.σ i).toNNReal = E.A * s i := by
    intro i
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (h_le_hyp_11494 i), Real.coe_toNNReal _ (div_nonneg (h_le_hyp_11494 i) h_ne_zero_hyp_1368.le)]
    field_simp
  have hτ : artinGaloisDef_930 F = E.A • core_arithmetic_prop_lem_1546 Finset.univ b := by
    rw [AnalyticZeroFree.convex_measure_eq_lem_336]
    unfold artinGaloisDef_930
    congr 1
    funext i
    rw [mvpoly_poly_supp_mem_lem_114 i, ← smul_smul]
  have hu : F.u = E.A • core_arithmetic_prop_lem_1546 Finset.univ a := rfl
  have h_eq_hyp_4496 : artinGaloisDef_738 F = E.A • core_arithmetic_prop_lem_1546 Finset.univ a' := rfl
  have hX : F.u ⊞₂ artinGaloisDef_930 F = E.A • (core_arithmetic_prop_lem_1546 Finset.univ a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) := by
    rw [hu, hτ, convex_measure_eq_lem_5054]
  have hX' : artinGaloisDef_738 F ⊞₂ artinGaloisDef_930 F = E.A • (core_arithmetic_prop_lem_1546 Finset.univ a' ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) := by
    rw [h_eq_hyp_4496, hτ, convex_measure_eq_lem_5054]
  rw [hX, hX', CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
  have h_eq_hyp_6180 := dist_triangle (core_arithmetic_prop_lem_1546 Finset.univ a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) (core_arithmetic_prop_lem_1546 Finset.univ c)
    (core_arithmetic_prop_lem_1546 Finset.univ a' ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b)
  rw [dist_comm (core_arithmetic_prop_lem_1546 Finset.univ c), h_le_hyp_11598, add_zero] at h_eq_hyp_6180
  have h0 := dist_nonneg (x := core_arithmetic_prop_lem_1546 Finset.univ a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) (y := core_arithmetic_prop_lem_1546 Finset.univ a' ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b)
  have hsq : dist (core_arithmetic_prop_lem_1546 Finset.univ a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) (core_arithmetic_prop_lem_1546 Finset.univ a' ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) ^ 2 ≤
      dist (core_arithmetic_prop_lem_1546 Finset.univ a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) (core_arithmetic_prop_lem_1546 Finset.univ c) ^ 2 :=
    pow_le_pow_left₀ h0 h_eq_hyp_6180 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hsq.trans h1) (sq_nonneg _)

end ArtinGaloisNs1792

open ArtinGaloisNs1792 in
theorem convex_measure_eq_lem_5912 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 (F.u ⊞₂ ArtinGaloisNs942.artinGaloisDef_930 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 (ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ ArtinGaloisNs942.artinGaloisDef_930 F)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs1792.card_prop_lem_98 (L := L)
  obtain ⟨c₂, h₂⟩ := SchemesCurvesNs564.artin_galois_le_lem_2974 (L := L)
  refine ⟨0, c₁ + c₂ + 2 * k + 10, ?_⟩
  intro E hE F _
  have hd := h₁ E (hE.mono (by omega)) F
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.convex_measure_ne_zero_lem_166 F.v) (F.X.X 0) F.artin_galois_le_lem_3760 (artin_galois_eq_lem_3758 F)
  obtain ⟨hcR, hZc, -⟩ := hE
  set x := F.u ⊞₂ ArtinGaloisNs942.artinGaloisDef_930 F with hx
  set x' := ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ ArtinGaloisNs942.artinGaloisDef_930 F with hx'
  have hb := witt_subspace_le_lem_456 E F.B x x'
  have h_mem_hyp_3636 : dist x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 ≤ dist x x' := PlacedTensorLiouville.FilteredRingGrading.abs_le_lem_1176 (AnalyticZeroFree.Field.ArtinGaloisNs1670.artin_galois_eq_lem_6376 E.w.toConvexMeasureReductionNs) x x'
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h_le_hyp_13692 : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < E.sc.T := by linarith
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [SchemesCurvesNs564.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)]
  have h_lt_hyp_1880 : E.Z ^ (2 * k + 4) ≤ E.sc.T := (pow_le_pow_right₀ val_fld_588 (by omega)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ val_fld_588 (by omega)).trans h_lt_hyp_1880
  have hr : (F.S.r : ℝ) ≤ E.sc.T := by
    rw [F.r_eq]; exact ((Nat.cast_le.2 F.r_le).trans F.prop_fld_1690).trans hZT
  have he0 : 0 < E.sc.e := E.sc.polynomial_rings_lt_lem_40
  have he : E.sc.e * E.sc.T ^ 8 ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have h2 : E.sc.T ^ 8 ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 (by omega)
    calc E.sc.e * E.sc.T ^ 8 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ E.matrixDef_284 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem F.B := dist_nonneg
  have hnB : norm_integral_eq_of_measurable_lem F.B ≤ E.Z := (pow_le_pow_iff_left₀ core_arithmetic_le_lem_1142 h_diff_hyp.le two_ne_zero).1 hB
  set D := dist x x' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have val_fld_5152 : D ^ 2 ≤ (E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4) := by
    calc D ^ 2 ≤ _ := hd
      _ = _ := by rw [hA]; ring
  have h2 : 2 * norm_integral_eq_of_measurable_lem F.B * dist x.matrix_linear_eq_lem_3254 x'.matrix_linear_eq_lem_3254 ≤ 2 * E.Z * D := by
    have := mul_le_mul hnB h_mem_hyp_3636 dist_nonneg h_diff_hyp.le
    nlinarith
  have hM : 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤ 1 := by
    have h_le_hyp_3236 : (960 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
    calc 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤
          E.sc.T ^ 2 * E.sc.T * E.sc.T * E.sc.e * E.sc.T ^ 4 := by gcongr
      _ = E.sc.e * E.sc.T ^ 8 := by ring
      _ ≤ 1 := he
  have h3 : 2 * E.Z * D ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    set w := (E.Z ^ k)⁻¹ with hw
    have hw0 : 0 < w := by positivity
    have h_step_hyp_25176 : (E.Z ^ k) ^ 2 * w ^ 2 = 1 := by
      rw [← mul_pow, hw, mul_inv_cancel₀ (by positivity), one_pow]
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    calc (2 * E.Z * D) ^ 2 = 4 * E.Z ^ 2 * D ^ 2 := by ring
      _ ≤ 4 * E.Z ^ 2 * ((E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4)) := by gcongr
      _ = E.g.β ^ 2 * (960 * ((E.Z ^ k) ^ 2 * E.Z ^ 4) * F.S.r * E.sc.e * E.sc.T ^ 4) * w ^ 2 := by
        linear_combination (-(960 * E.g.β ^ 2 * E.Z ^ 4 * F.S.r * E.sc.e * E.sc.T ^ 4)) * h_step_hyp_25176
      _ ≤ E.g.β ^ 2 * 1 * w ^ 2 := by
        gcongr
        rw [show (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) by ring]
        exact hM
      _ = (E.g.β * w) ^ 2 := by ring
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942

end
