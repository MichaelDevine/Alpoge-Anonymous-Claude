module

public import Proofs.ArtinGalois.ArtinGaloisNs942MatrixLinearNs2588
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs828
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2206

variable {E : SchemesCurvesNs564 L}

theorem convex_measure_le_lem_1508 (x y : E.w.W.M.F) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_eq_lem_7224 x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem artin_galois_le_lem_84 (M : ℝ) : ∀ l : List E.w.W.M.F, (∀ x ∈ l, norm_integral_eq_of_measurable_lem x ≤ M) →
    norm_integral_eq_of_measurable_lem (l.foldr (· ⊞₂ ·) 0) ≤ l.length * M
  | [], _ => by
    show dist (0 : E.w.W.M.F) 0 ≤ ((0 : ℕ) : ℝ) * M
    simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := artin_galois_le_lem_84 M l (fun y hy => h y (by simp [hy]))
    have h3 := convex_measure_le_lem_1508 (E := E) x (l.foldr (· ⊞₂ ·) 0)
    simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem sum_le_lem_1500 {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) (M : ℝ) (h : ∀ i ∈ s, norm_integral_eq_of_measurable_lem (u i) ≤ M) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ s.card * M := by
  have h1 := artin_galois_le_lem_84 (E := E) M (s.toList.map u) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (Finset.mem_toList.1 hi))
  rw [List.length_map, Finset.length_toList] at h1
  exact h1

theorem artin_galois_eq_lem_3758 (F : E.ArtinGaloisNs662) : MatrixLinearNs1134 (F.X.X 0) := by
  have h := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
  have h1 := MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.snd h)
  exact (convex_measure_iff_lem_316.1 h1).1 ⟨0, by omega⟩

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

theorem log_card_le_lem_172 (E : SchemesCurvesNs564 L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) :
    Real.log (Fintype.card (convexMeasureDef_696 E.w.D q)) ≤ E.Z ^ 8 := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (convexMeasureDef_696 E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [convexMeasureDef_696, Fintype.card_pi, ZMod.card]
  have h_step_hyp_29356 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have h_log_le_hyp_12 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_log_card_le_hyp_18 : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ val_fld_588
    linarith
  have h_step_hyp_34944 : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [SchemesCurvesNs564.top]
  have hqt : (q : ℝ) ≤ ((E.top : ℕ) : ℝ) := by exact_mod_cast hq
  have hlq : Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := by
    rw [← Real.log_pow, ← h_step_hyp_34944]; exact Real.log_le_log polynomial_rings_eq_lem_1442 hqt
  rw [hcard, Real.log_pow]
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlq core_arithmetic_exists_lem_828
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) := by ring
    _ ≤ 2 * E.Z ^ 5 * E.Z :=
        mul_le_mul hceil (h_log_card_le_hyp_18.trans h_log_card_le_hyp_24) (mul_nonneg core_arithmetic_exists_lem_828 h_log_le_hyp_12) (by positivity)
    _ ≤ E.Z ^ 2 * E.Z ^ 5 * E.Z := by gcongr
    _ = E.Z ^ 8 := by ring

theorem core_arithmetic_le_of_zmod_lem_10 (E : SchemesCurvesNs564 L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) (V : towerBound → convexMeasureDef_696 E.w.D q)
    (hV : MatrixLinearNs1134 V) : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ≤ E.Z ^ 4 := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h := SchemesCurvesNs564.log_card_eq_lem_40 E V hV
  have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
    rw [h, ← pow_mul]; exact log_card_le_lem_172 E q hq
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h2

theorem artin_galois_le_lem_986 (E : SchemesCurvesNs564 L) (F : E.ArtinGaloisNs662) (q : Fin F.S.r → ℕ) [∀ j, NeZero (q j)]
    (hq : ∀ j, q j ≤ E.top) (V : ∀ j, towerBound → convexMeasureDef_696 E.w.D (q j)) (hV : ∀ j, MatrixLinearNs1134 (V j)) :
    norm_integral_eq_of_measurable_lem (E.A⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (V j)) ≤ E.Z ^ 5 := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have h_ne_zero_hyp_1368 : E.A ≠ 0 := by
    unfold SchemesCurvesNs564.A; exact (Real.toNNReal_pos.2 (mul_pos h_ne_zero_hyp_1696 h_diff_hyp)).ne'
  have h_lin_indep_hyp_70 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.prop_fld_1690
  rw [AnalyticZeroFree.convex_measure_eq_lem_336]
  have h_abs_hyp_36 : ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      norm_integral_eq_of_measurable_lem (E.A⁻¹ • ((F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (V j))) ≤ E.Z ^ 4 := by
    intro j _
    have hle : (F.σ j).toNNReal ≤ E.A := by
      unfold SchemesCurvesNs564.A; exact Real.toNNReal_le_toNNReal (F.prop_fld_866 j)
    have h1 : E.A⁻¹ * (F.σ j).toNNReal ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans (inv_mul_cancel₀ h_ne_zero_hyp_1368).le
    have h_eq_hyp_8490 : ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [smul_smul, CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    have hF := core_arithmetic_le_of_zmod_lem_10 E (q j) (hq j) (V j) (hV j)
    calc ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (V j)) ≤ 1 * E.Z ^ 4 :=
          mul_le_mul h_eq_hyp_8490 hF dist_nonneg zero_le_one
      _ = E.Z ^ 4 := one_mul _
  have h := sum_le_lem_1500 Finset.univ _ (E.Z ^ 4) h_abs_hyp_36
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc _ ≤ (F.S.r : ℝ) * E.Z ^ 4 := h
    _ ≤ E.Z * E.Z ^ 4 := by gcongr
    _ = E.Z ^ 5 := by ring

end ArtinGaloisNs2206

open ArtinGaloisNs2206 in
theorem abs_le_lem_2132 : ∃ κ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    norm_integral_eq_of_measurable_lem F.B ≤ E.Z ^ κ ∧
      norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.IsDetNormEqPred) (fun j ω => F.X.U ω j) ⊞₂
        E.A⁻¹ • ArtinGaloisNs942.artinGaloisDef_930 F) ≤ E.Z ^ κ ∧
      norm_integral_eq_of_measurable_lem (E.A⁻¹ • ArtinGaloisNs942.artinGaloisDef_552 F) ≤ E.Z ^ κ := by
  obtain ⟨c₂, h₂⟩ := SchemesCurvesNs564.artin_galois_le_lem_2974 (L := L)
  obtain ⟨c₃, h₃⟩ := SchemesCurvesNs564.card_le_lem_878 (L := L) 1
  refine ⟨10, c₂ + c₃, ?_⟩
  intro E hE F
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h_lin_indep_hyp_70 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.prop_fld_1690
  have h_le_hyp_9500 := core_arithmetic_prop_of_zmod_lem_76 F
  have h_step_hyp_61630 : ∀ i : Fin F.S.r, MatrixLinearNs1134 fun ω => (MatrixLinearNs2588 F i ω, F.X.U ω i) := fun i => (convex_measure_iff_lem_316.1 h_le_hyp_9500).1 i
  have h_le_hyp_11730 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_tendsto_hyp_50 : ∀ j, j ≤ F.r → F.S.N j ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · exact (Nat.le_mul_of_pos_right _ h_le_hyp_11730).trans h
    · exact h.le
  have h_le_hyp_4840 : F.S.IsDetNormEqPred ≤ E.top :=
    ((Nat.le_mul_of_pos_left _ h_le_hyp_11730).trans F.core_arithmetic_le_lem_1444).trans (h_tendsto_hyp_50 F.r le_rfl)
  have h_le_hyp_7250 : E.Z ≤ E.Z ^ 10 := le_self_pow₀ val_fld_588 (by norm_num)
  have h_le_hyp_11548 : E.Z ^ 5 ≤ E.Z ^ 10 := pow_le_pow_right₀ val_fld_588 (by norm_num)
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.convex_measure_ne_zero_lem_166 F.v) (F.X.X 0) F.artin_galois_le_lem_3760 (artin_galois_eq_lem_3758 F)
  have hnB : norm_integral_eq_of_measurable_lem F.B ≤ E.Z := (pow_le_pow_iff_left₀ dist_nonneg h_diff_hyp.le two_ne_zero).1 hB
  have hS := h₃ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun _ => F.S.IsDetNormEqPred)
    (fun j ω => F.X.U ω j) (by rw [Fintype.card_fin, pow_one]; exact h_lin_indep_hyp_70)
    (fun j => ⟨F.prop_fld_1336.trans F.combinatorics_graph_le_lem_680, F.prop_fld_2122, F.prop_fld_1690, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F j, F.val_fld_1712⟩)
    (fun j => MatrixLinearNs1134.snd (h_step_hyp_61630 j))
  have h_mem_hyp_2108 : norm_integral_eq_of_measurable_lem (E.A⁻¹ • ArtinGaloisNs942.artinGaloisDef_930 F) ≤ E.Z ^ 5 :=
    artin_galois_le_lem_986 E F (fun j => F.S.N j)
      (fun j => h_tendsto_hyp_50 j (by have := j.isLt; have := F.r_eq; omega)) (MatrixLinearNs2588 F) (fun j => MatrixLinearNs1134.computable_eq_lem_10 (h_step_hyp_61630 j))
  have h_step_hyp_39528 : norm_integral_eq_of_measurable_lem (E.A⁻¹ • ArtinGaloisNs942.artinGaloisDef_552 F) ≤ E.Z ^ 5 :=
    artin_galois_le_lem_986 E F (fun _ => F.S.IsDetNormEqPred) (fun _ => h_le_hyp_4840) (fun j ω => F.X.U ω j)
      (fun j => MatrixLinearNs1134.snd (h_step_hyp_61630 j))
  refine ⟨hnB.trans h_le_hyp_7250, ?_, h_step_hyp_39528.trans h_le_hyp_11548⟩
  have h := convex_measure_le_lem_1508 (E := E) (E.artinGaloisDef_332 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.IsDetNormEqPred) (fun j ω => F.X.U ω j))
    (E.A⁻¹ • ArtinGaloisNs942.artinGaloisDef_930 F)
  have h_le_hyp_6742 : E.Z ^ (1 + 1) ≤ E.Z ^ 5 := pow_le_pow_right₀ val_fld_588 (by norm_num)
  have h2 : (2 : ℝ) ≤ E.Z ^ 5 := by linarith [le_self_pow₀ val_fld_588 (by norm_num : (5 : ℕ) ≠ 0)]
  have core_arithmetic_eq_lem_23628 : 2 * E.Z ^ 5 ≤ E.Z ^ 10 := by
    calc 2 * E.Z ^ 5 ≤ E.Z ^ 5 * E.Z ^ 5 := by gcongr
      _ = E.Z ^ 10 := by ring
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs828

end
