module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ArtinGalois.ArtinGaloisNs1888CoreArithmeticInj
public import Proofs.ArtinGalois.ArtinGaloisNs1888ConvexMeasure528
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGalois1838
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart15
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ModelMvpolyPolyEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1888

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1174

theorem artin_galois_prop_lem_2486 (w : Quantitative.CombinatoricsGraphNs232 L) {Γ Δ : Type} {Y : towerBound → Γ} {Z : towerBound → Δ} (h : IsConvexMeasureEqPred184 Y Z)
    {y : w.W.M.F} (hy : ConvexMeasureConeNs2 Y y) : ConvexMeasureConeNs2 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem artin_galois_eq_lem_7990 (w : Quantitative.CombinatoricsGraphNs232 L) : ConvexMeasureConeNs14 (0 : w.W.M.F) := by
  have h0 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W (fun _ : towerBound => ())) := convex_measure_eq_lem_3042 ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.convex_measure_prop_lem_88).2.2 0 _ h0
  rwa [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at this

theorem artin_galois_prop_lem_2450 (w : Quantitative.CombinatoricsGraphNs232 L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, ConvexMeasureConeNs14 (u i)) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => exact artin_galois_eq_lem_7990 w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.convex_measure_prop_lem_88).2.1 _ _ (hu a) ih

theorem core_arithmetic_ne_zero_lem_660 (w : Quantitative.CombinatoricsGraphNs232 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : towerBound → Γ} {T' : towerBound → Δ}
    (hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T T')) {a b r : w.W.M.F} (ha : ConvexMeasureConeNs2 T a) (hb : ConvexMeasureConeNs2 T b) (hr : ConvexMeasureConeNs2 T' r) (haN : ConvexMeasureConeNs14 a)
    (h_le_hyp_5800 : ConvexMeasureConeNs14 b) (hrN : ConvexMeasureConeNs14 r) : dist (a ⊞₂ r) (b ⊞₂ r) = dist a b := by
  have h1 := (convex_measure_prop_lem_528 w hT ha hb hr hr haN h_le_hyp_5800 hrN hrN).2
  have h2 := (convex_measure_prop_lem_528 w hT ha ha hr hr haN haN hrN hrN).2
  have h3 := (convex_measure_prop_lem_528 w hT hb hb hr hr h_le_hyp_5800 h_le_hyp_5800 hrN hrN).2
  have e1 := CoreArithmeticNs3666.abs_le_lem_16 (a ⊞₂ r) (b ⊞₂ r)
  have e2 := CoreArithmeticNs3666.abs_le_lem_16 a b
  have core_arithmetic_le_lem_4728 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 (a ⊞₂ r)
  have core_arithmetic_le_lem_2850 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 (b ⊞₂ r)
  have core_arithmetic_le_lem_3670 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 a
  have core_arithmetic_le_lem_3792 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 b
  have hsq : dist (a ⊞₂ r) (b ⊞₂ r) ^ 2 = dist a b ^ 2 := by linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq

end ArtinGaloisNs1174

open ArtinGaloisNs1174

theorem move : ∀ inf_place_fld_8 : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ (Θ : ι → ConvexMeasureNs884 L) (s : ℝ), (∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (Θ b)) → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      dist (E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172)
        (E.A • (E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁) ⊞₂
          (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
            (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172))) ≤ 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
  intro inf_place_fld_8
  refine ⟨inf_place_fld_8 + 1, ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF Θ s h_mem_hyp_1824 hΘ hsA h_step_hyp_48522 k₁
  obtain ⟨hU, h_le_hyp_12146⟩ := core_arithmetic_prop_of_inj_lem_2 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF
  obtain ⟨h_step_hyp_62514, hpr, -⟩ := h_le_hyp_12146 k₁
  obtain ⟨hm1, h_mem_hyp_2948, h_step_hyp_2584, -, -, h_step_hyp_7586, -, h_step_hyp_14174, h_eq_hyp_8330, -, -, -⟩ := hF
  set b₀ := core_arithmetic_eq_lem_17920 k₁ with hb₀
  set wittSubspaceDef_422 : towerBound → κ → convexMeasureDef_696 E.w.D q := fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o with h_mem_hyp_714
  set T : towerBound → convexMeasureDef_696 E.w.D q' × (κ → convexMeasureDef_696 E.w.D q) := mvpoly_poly_eq_lem_28 (artinGaloisDef_1172 b₀) wittSubspaceDef_422 with hT
  set T' : towerBound → {b // b ≠ b₀} → convexMeasureDef_696 E.w.D q' := fun o b => artinGaloisDef_1172 b.1 o with hT'
  have h_step_hyp_51060 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T T') := by
    let e : (ι → convexMeasureDef_696 E.w.D q') × (κ → convexMeasureDef_696 E.w.D q) ≃
        (convexMeasureDef_696 E.w.D q' × (κ → convexMeasureDef_696 E.w.D q)) × ({b // b ≠ b₀} → convexMeasureDef_696 E.w.D q') :=
      { toFun := fun p => ((p.1 b₀, p.2), fun b => p.1 b.1)
        invFun := fun r => (fun b => if h : b = b₀ then r.1.1 else r.2 ⟨b, h⟩, r.1.2)
        left_inv := fun p => by
          refine Prod.ext (funext fun b => ?_) rfl
          by_cases h : b = b₀
          · subst h; simp
          · simp [h]
        right_inv := fun r => by
          refine Prod.ext (Prod.ext (by simp) rfl) (funext fun b => ?_)
          simp [b.2] }
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e
  have hUT : MatrixLinearNs1134 T := MatrixLinearNs1134.computable_eq_lem_10 h_step_hyp_51060
  have hUT' : MatrixLinearNs1134 T' := MatrixLinearNs1134.snd h_step_hyp_51060
  have h_step_hyp_5158 : MatrixLinearNs1134 (artinGaloisDef_1172 b₀) := MatrixLinearNs1134.computable_eq_lem_10 hUT
  have h_card_le_hyp_42 : MatrixLinearNs1134 wittSubspaceDef_422 := MatrixLinearNs1134.snd hUT
  have h_step_hyp_22230 : MatrixLinearNs1134 (fun o b => artinGaloisDef_1172 b o) := MatrixLinearNs1134.computable_eq_lem_10 hU
  have h_step_hyp_39754 : ∀ b, MatrixLinearNs1134 (artinGaloisDef_1172 b) := fun b => MatrixLinearNs1134.mvpoly_poly_eq_lem h_step_hyp_22230 b
  have h_step_hyp_14992 : MatrixLinearNs1134 (fun o k => X k o) := MatrixLinearNs1134.computable_eq_lem_10 h_step_hyp_2584
  have h_step_hyp_62138 : MatrixLinearNs1134 (X k₁) := (convex_measure_iff_lem_316.1 h_step_hyp_14992).1 k₁
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_mem_hyp_2948.trans E.prop_fld_2272
  have h_step_hyp_36928 : ∀ b, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_mem_hyp_1824 b⟩
  have hfB : IsConvexMeasureEqPred184 (artinGaloisDef_1172 b₀) T := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    exact h1
  have h_lin_indep_hyp_18 : IsConvexMeasureEqPred184 wittSubspaceDef_422 T := by
    intro ω ω' h
    have h1 := congrArg Prod.snd h
    exact h1
  have hfK : IsConvexMeasureEqPred184 (X k₁) T := by
    intro ω ω' h
    apply h_step_hyp_62514 ω ω'
    exact Prod.ext (hfB ω ω' h) (congrFun (h_lin_indep_hyp_18 ω ω' h) k₁)
  have hfR : ∀ b, b ≠ b₀ → IsConvexMeasureEqPred184 (artinGaloisDef_1172 b) T' := fun b hb ω ω' h => congrFun h ⟨b, hb⟩
  set x := E.ℛ.matrix_linear_exists_lem_470 (Θ b₀) q' (artinGaloisDef_1172 b₀) with hx
  set y := E.ℛ.matrix_linear_exists_lem_470 (Θ b₀) q (X k₁) with hy
  set t := (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 with ht
  set IsCombinatoricsGraphLtPred14 := core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ b₀) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) with h_prod_mem_hyp_4
  have hxF : ConvexMeasureConeNs2 T x := artin_galois_prop_lem_2486 E.w hfB (E.ℛ.fix (artinGaloisDef_1172 b₀) (h_step_hyp_36928 b₀) h_eq_hyp_8330 h_step_hyp_5158)
  have polynomial_rings_eq_lem_5492 : ConvexMeasureConeNs2 T y := artin_galois_prop_lem_2486 E.w hfK (E.ℛ.fix (X k₁) (h_step_hyp_36928 b₀) h_step_hyp_14174 h_step_hyp_62138)
  have h_mem_hyp_3406 : ConvexMeasureConeNs2 T (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := artin_galois_prop_lem_2486 E.w h_lin_indep_hyp_18 (convex_measure_eq_lem_6708 h_card_le_hyp_42.1)
  have htF : ConvexMeasureConeNs2 T t := (closed_abs_eq_lem_2 T).1.smul _ _ h_mem_hyp_3406
  have h_step_hyp_29440 : ConvexMeasureConeNs2 T' IsCombinatoricsGraphLtPred14 := (closed_abs_eq_lem_2 T').1.core_arithmetic_prop_lem_1546 fun b hb =>
    artin_galois_prop_lem_2486 E.w (hfR b (Finset.mem_filter.1 hb).2) (E.ℛ.fix (artinGaloisDef_1172 b) (h_step_hyp_36928 b) h_eq_hyp_8330 (h_step_hyp_39754 b))
  have h_step_hyp_51182 : ConvexMeasureConeNs2 T' (0 : E.w.W.M.F) := (closed_abs_eq_lem_2 T').1.zero
  have h_step_hyp_16150 : ConvexMeasureConeNs14 x := E.ℛ.coreArithmeticDef_824 (artinGaloisDef_1172 b₀) (h_step_hyp_36928 b₀) h_eq_hyp_8330 h_step_hyp_5158
  have h_le_hyp_5110 : ConvexMeasureConeNs14 y := E.ℛ.coreArithmeticDef_824 (X k₁) (h_step_hyp_36928 b₀) h_step_hyp_14174 h_step_hyp_62138
  have h_eq_hyp_1834 : ConvexMeasureConeNs14 t := (convex_measure_eq_lem_3042 h_card_le_hyp_42.1 : ConvexMeasureConeNs14 (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)).smul _
  have hrN : ConvexMeasureConeNs14 IsCombinatoricsGraphLtPred14 := artin_galois_prop_lem_2450 E.w _ _ fun b => E.ℛ.coreArithmeticDef_824 (artinGaloisDef_1172 b) (h_step_hyp_36928 b) h_eq_hyp_8330 (h_step_hyp_39754 b)
  have h_le_hyp_7226 : ConvexMeasureConeNs14 (0 : E.w.W.M.F) := artin_galois_eq_lem_7990 E.w
  have hP : (x ⊞₂ IsCombinatoricsGraphLtPred14) ⊞₂ t = (x ⊞₂ t) ⊞₂ IsCombinatoricsGraphLtPred14 := by
    have h := (convex_measure_prop_lem_528 E.w h_step_hyp_51060 hxF htF h_step_hyp_29440 h_step_hyp_51182 h_step_hyp_16150 h_eq_hyp_1834 hrN h_le_hyp_7226).1
    rwa [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852] at h
  have hQ : y ⊞₂ (IsCombinatoricsGraphLtPred14 ⊞₂ t) = (y ⊞₂ t) ⊞₂ IsCombinatoricsGraphLtPred14 := by
    have h := (convex_measure_prop_lem_528 E.w h_step_hyp_51060 polynomial_rings_eq_lem_5492 htF h_step_hyp_51182 h_step_hyp_29440 h_le_hyp_5110 h_eq_hyp_1834 h_le_hyp_7226 hrN).1
    rwa [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438, convex_measure_eq_lem_5090 t IsCombinatoricsGraphLtPred14] at h
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [SchemesCurvesNs564.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)]
  have h_ne_zero_hyp_1368 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := h_ne_zero_hyp_1696.le.trans h_step_hyp_48522
  have mvpoly_poly_supp_mem_lem_114 : s.toNNReal = E.A * (s / E.A).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ (div_nonneg hs0 h_ne_zero_hyp_1368.le)]
    field_simp
  have hu : E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172 = E.A • ((x ⊞₂ IsCombinatoricsGraphLtPred14) ⊞₂ t) := by
    have h_mem_hyp_2722 : (Finset.univ : Finset ι) = insert b₀ (Finset.univ.filter fun b => b ≠ b₀) := by
      ext b; by_cases h : b = b₀ <;> simp [h]
    have hnot : b₀ ∉ Finset.univ.filter fun b => b ≠ b₀ := by simp
    have hsplit : core_arithmetic_prop_lem_1546 Finset.univ (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) = x ⊞₂ IsCombinatoricsGraphLtPred14 := by
      rw [h_mem_hyp_2722]
      exact ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_eq_lem_5106 h_step_hyp_22230 _ (fun b => E.ℛ.coreArithmeticDef_824 (artinGaloisDef_1172 b) (h_step_hyp_36928 b) h_eq_hyp_8330 (h_step_hyp_39754 b))
        (fun b => E.ℛ.fix (artinGaloisDef_1172 b) (h_step_hyp_36928 b) h_eq_hyp_8330 (h_step_hyp_39754 b)) hnot
    rw [SchemesCurvesNs564.artinGaloisDef_1304, show core_arithmetic_prop_lem_1546 Finset.univ (fun b => E.A • E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) =
        E.A • core_arithmetic_prop_lem_1546 Finset.univ (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) from (AnalyticZeroFree.convex_measure_eq_lem_336 _ _ _).symm,
      hsplit, mvpoly_poly_supp_mem_lem_114, ← smul_smul, convex_measure_eq_lem_5054 E.A (x ⊞₂ IsCombinatoricsGraphLtPred14) t, ht]
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have hH : H wittSubspaceDef_422 ≤ E.sc.T ^ 2 := by
    have h_mem_hyp_2262 : H wittSubspaceDef_422 = E.logCardDef_2 κ q := by
      rw [MatrixLinearNs1134.H h_card_le_hyp_42, SchemesCurvesNs564.logCardDef_2, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    rw [h_mem_hyp_2262]
    calc E.logCardDef_2 κ q ≤ E.Z ^ inf_place_fld_8 := h_step_hyp_7586
      _ ≤ E.Z ^ (inf_place_fld_8 + 1) := pow_le_pow_right₀ val_fld_588 (by omega)
      _ ≤ E.sc.T := hE.2.1
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have h_eq_hyp_4096 : ∀ τ j μ, Θ b₀ τ j μ ≤ (s / E.A).toNNReal := by
    intro τ j μ
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg hs0 h_ne_zero_hyp_1368.le), le_div_iff₀ h_ne_zero_hyp_1368]
    linarith [hΘ b₀ τ j μ]
  have hs1 : (s / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]
    exact (div_le_one h_ne_zero_hyp_1368).2 hsA
  have h_not_hyp_156 : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (X k₁) o ≠
      1 * E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b₀) o + (fun z : κ → convexMeasureDef_696 E.w.D q => core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z k₁)) (wittSubspaceDef_422 o)) ≤
      E.sc.τ / 8 := by
    have he : (fun o => E.w.artinGaloisDef_1058 1 (X k₁) o ≠
        1 * E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b₀) o + (fun z : κ → convexMeasureDef_696 E.w.D q => core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z k₁)) (wittSubspaceDef_422 o)) =
        (fun o => E.w.artinGaloisDef_1058 1 (X k₁) o ≠ E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b₀) o + E.w.artinGaloisDef_1058 1 (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) o) := by
      funext o
      rw [one_mul]
    rw [he]
    linarith [E.sc.core_arithmetic_lt_lem_244]
  have h_coeff_eq_hyp_48 := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_prop_lem_2688 E.ℛ hc1 (h_step_hyp_36928 b₀) h_eq_hyp_8330 h_step_hyp_14174 hUT h_step_hyp_62138 hH h_eq_hyp_4096 hs1 1
    (Or.inl rfl) (fun z : κ → convexMeasureDef_696 E.w.D q => core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z k₁)) h_not_hyp_156
  have h_step_hyp_60102 : ConvexMeasureConeNs2 T (x ⊞₂ t) := (closed_abs_eq_lem_2 T).1.box _ hxF _ htF
  have h_step_hyp_21850 : ConvexMeasureConeNs2 T (y ⊞₂ t) := (closed_abs_eq_lem_2 T).1.box _ polynomial_rings_eq_lem_5492 _ htF
  have h_step_hyp_6022 : ConvexMeasureConeNs14 (x ⊞₂ t) := (E.w.toExt.convex_measure_prop_lem_88).2.1 _ _ h_step_hyp_16150 h_eq_hyp_1834
  have h_step_hyp_62126 : ConvexMeasureConeNs14 (y ⊞₂ t) := (E.w.toExt.convex_measure_prop_lem_88).2.1 _ _ h_le_hyp_5110 h_eq_hyp_1834
  have hd : dist ((x ⊞₂ t) ⊞₂ IsCombinatoricsGraphLtPred14) ((y ⊞₂ t) ⊞₂ IsCombinatoricsGraphLtPred14) = dist (x ⊞₂ t) (y ⊞₂ t) :=
    core_arithmetic_ne_zero_lem_660 E.w h_step_hyp_51060 h_step_hyp_60102 h_step_hyp_21850 h_step_hyp_29440 h_step_hyp_6022 h_step_hyp_62126 hrN
  have key : dist (E.A • ((x ⊞₂ IsCombinatoricsGraphLtPred14) ⊞₂ t)) (E.A • (y ⊞₂ (IsCombinatoricsGraphLtPred14 ⊞₂ t))) ≤
      3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
    rw [CoreArithmeticNs3666.tensor_liouville_eq_lem_858, hP, hQ, hd, dist_comm]
    calc (E.A : ℝ) * dist (y ⊞₂ t) (x ⊞₂ t) ≤ E.A * (3 * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul_of_nonneg_left h_coeff_eq_hyp_48 E.A.coe_nonneg
      _ = 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by ring
  rw [hu]
  exact key

end ArtinDedekindLSeries.ArtinGaloisNs1888

end
