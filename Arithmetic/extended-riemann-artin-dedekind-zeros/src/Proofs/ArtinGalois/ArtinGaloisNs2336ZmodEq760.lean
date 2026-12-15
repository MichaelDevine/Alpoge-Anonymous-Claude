module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2336
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_760 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, zmodDef_370, Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, artin_galois_eq_lem_6138]

theorem artin_galois_prop_lem_566 (E : SchemesCurvesNs564 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : towerBound → convexMeasureDef_696 E.w.D E.top) (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y H)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E.tensor_liouville_le_lem_2 r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let coreArithmeticDef_2922 : convexMeasureDef_696 E.w.D E.top →+ convexMeasureDef_696 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_mem_hyp_16 : Function.Surjective coreArithmeticDef_2922 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : convexMeasureDef_696 E.w.D E.top × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) →+ convexMeasureDef_696 E.w.D (E.P ^ r) × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) :=
    coreArithmeticDef_2922.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := h_mem_hyp_16 y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := MatrixLinearNs1134.comp h (convex_measure_prop_of_surj_lem_8 f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.tensor_liouville_le_lem_2 r Y o j = ZMod.cast (Y o j)
  rw [zmod_eq_lem_760, ZMod.cast_eq_val, Int.cast_natCast]

theorem artin_galois_prop_lem_2910 (E : SchemesCurvesNs564 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : towerBound → convexMeasureDef_696 E.w.D E.top) (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y H)) :
    MatrixLinearNs1134 (E.artin_galois_prop_of_card_lem_82 r Y H) := by
  have hp := artin_galois_prop_lem_566 E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.artinGaloisDef_740 r = N →
      MatrixLinearNs1134 (fun o (j : E.w.D) => ((((E.tensor_liouville_le_lem_2 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (ArtinGaloisNs36.artin_galois_prop_of_card_lem_82 (E.tensor_liouville_le_lem_2 r Y) H hp).1
  exact key E.top (by simp only [SchemesCurvesNs564.artinGaloisDef_740, SchemesCurvesNs564.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem artin_galois_le_lem_2732 (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 7) {m r : ℕ} (hs : E.SchemesCurvesNs40 m r E.top) : ConvexMeasureNs1540 E.w E.sc m E.top := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have hW := E.exp_eventually_lem_18.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) hW.2.2.1
  have hlo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ val_fld_5822)) hW.2.2.2.1
  have h_step_hyp_29356 : 5 ≤ E.P := E.core_arithmetic_le_lem_6742
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have h_le_hyp_814 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [SchemesCurvesNs564.Υ, Nat.cast_pow]; exact E.prop_fld_1228
  have h_le_hyp_11730 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have h_le_hyp_15214 : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ hlo (by norm_num)
    have a2 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ h_le_hyp_11730 (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · exact (mul_le_mul_of_nonneg_left h_le_hyp_15214 hY).trans hs.1
    · have : E.sc.Y ^ m * E.sc.lo ≤ 0 := by nlinarith
      exact this.trans (Nat.cast_nonneg _)
  · have h_eq_hyp_4996 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_eq_hyp_4996
    have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
      rw [SchemesCurvesNs564.top, Nat.cast_pow, Real.log_pow]
    have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ val_fld_588 (by norm_num)
    have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.prop_fld_1142]
    rw [htop]
    calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_log_card_le_hyp_24) (by positivity) (by positivity)
      _ = E.Z ^ 6 + E.Z := by ring
      _ ≤ E.Z ^ 7 := by linarith
      _ ≤ E.sc.T := hE.2.1

theorem artin_galois_ne_lem_80 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a : ConvexMeasureNs884 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.SchemesCurvesNs40 m r E.top → ∀ δ : ℝ, E.IsArtinGaloisLePred38 m r δ a → ∀ (Y Y' : towerBound → convexMeasureDef_696 E.w.D E.top), MatrixLinearNs1134 Y → MatrixLinearNs1134 Y' →
        card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r Y o ≠ E.tensor_liouville_le_lem_2 r Y' o) ≤ E.sc.τ / 4 →
        dist (E.core_arithmetic_le_lem_14 a E.top Y) (E.core_arithmetic_le_lem_14 a E.top Y') ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 7, ?_⟩
  intro E hE m r a hm h_mem_hyp_2948 hmn ha hr hs δ hT Y Y' hY hY' hres
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h_eq_hyp_5682 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_step_hyp_20874 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ val_fld_588 (by norm_num)
    exact_mod_cast hr.trans (h_step_hyp_20874.trans (Nat.le_ceil _))
  obtain ⟨H, hH, hind⟩ := ArtinGaloisNs36.artin_galois_eq_lem_1820 (fun i : Fin 2 => ![Y, Y'] i)
    (fun i => by fin_cases i; exacts [hY.1, hY'.1]) (convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))
  have h_eq_hyp_9734 : ∀ i : Fin 2, IsConvexMeasureEqPred184 (![Y, Y'] i) (fun o (i' : Fin 2) => ![Y, Y'] i' o) :=
    fun i ω ω' h => congrFun h i
  have h_step_hyp_52336 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y H) := ConvexMeasureNs506.matrix_linear_prop_of_lin_indep_zmod_lem_2 hY hH (Indep.mono hind (h_eq_hyp_9734 0) (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 H))
  have h_step_hyp_9196 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y' H) :=
    ConvexMeasureNs506.matrix_linear_prop_of_lin_indep_zmod_lem_2 hY' hH (Indep.mono hind (h_eq_hyp_9734 1) (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 H))
  have h1 := hT hs Y H h_step_hyp_52336
  have h2 := hT hs Y' H h_step_hyp_9196
  have hU := artin_galois_prop_lem_2910 E r h_eq_hyp_5682 Y H h_step_hyp_52336
  have hU' := artin_galois_prop_lem_2910 E r h_eq_hyp_5682 Y' H h_step_hyp_9196
  have hsub : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (E.artin_galois_prop_of_card_lem_82 r Y H) o ≠ E.w.artinGaloisDef_1058 1 (E.artin_galois_prop_of_card_lem_82 r Y' H) o) ≤
      card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r Y o ≠ E.tensor_liouville_le_lem_2 r Y' o) :=
    ConvexMeasureNs506.convex_measure_iff_lem_124 (fun o coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem (by
      have hx : E.artin_galois_prop_of_card_lem_82 r Y H o = E.artin_galois_prop_of_card_lem_82 r Y' H o := by
        funext j
        show ((((E.tensor_liouville_le_lem_2 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top) =
          ((((E.tensor_liouville_le_lem_2 r Y' o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top)
        rw [heq]
      show core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.artin_galois_prop_of_card_lem_82 r Y H o) = core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.artin_galois_prop_of_card_lem_82 r Y' H o)
      rw [hx]))
  have h_step_hyp_48690 : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (E.artin_galois_prop_of_card_lem_82 r Y H) o ≠ E.w.artinGaloisDef_1058 1 (E.artin_galois_prop_of_card_lem_82 r Y' H) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.core_arithmetic_lt_lem_244]
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨hm, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ha⟩
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have hadm := artin_galois_le_lem_2732 E (hE.mono (by omega)) hs
  have h_step_hyp_47996 := E.ℛ.artin_galois_le_lem_2136 hc1 core_arithmetic_prop_lem_2528 hadm hadm hU hU' h_step_hyp_48690
  have he : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have hcR : k + 2 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
    have h_lt_hyp_1728 : 0 < E.sc.T := by linarith
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ val_fld_588 (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hcR)) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hZT k)
  have hmid : dist (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r Y H)) (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r Y' H)) ≤ E.sc.e * E.sc.T ^ 2 :=
    (E.S.res.core_arithmetic_le_of_prime_lem_46 _ _).trans h_step_hyp_47996
  calc dist (E.core_arithmetic_le_lem_14 a E.top Y) (E.core_arithmetic_le_lem_14 a E.top Y')
      ≤ dist (E.core_arithmetic_le_lem_14 a E.top Y) (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r Y H)) +
          dist (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r Y H)) (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r Y' H)) +
          dist (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r Y' H)) (E.core_arithmetic_le_lem_14 a E.top Y') := dist_triangle4 _ _ _ _
    _ ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
        rw [dist_comm (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r Y' H))]
        linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2336

end
