module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76
public import Proofs.ArtinGalois.SchemesCurvesNs564LogCardLePart3
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs2036ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs3168ArtinGaloisEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370FlatConvexMeasureFlatPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986.ArtinGaloisNs3168
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_9236 (E : SchemesCurvesNs564 L) (F : E.ArtinGaloisNs662) (o : towerBound) (c : E.w.D) :
    (F.X.X 0 o c).val = F.S.Ω * (F.X.V o c).val + (F.X.IsAbsLePred26 o c).val := by
  have h_le_hyp_14208 : (F.X.IsAbsLePred26 o c).val < F.S.Ω := ZMod.val_lt _
  have hV : (F.X.V o c).val < F.S.cardSumZmodDef := ZMod.val_lt _
  have hlt : F.S.Ω * (F.X.V o c).val + (F.X.IsAbsLePred26 o c).val < F.S.N 0 := by
    rw [Local2.CoreArithmeticNs3248.CoreArithmeticNs3722.core_arithmetic_eq_lem_10904]
    nlinarith
  have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.IsAbsLePred26 o c).val : ℕ) : ZMod (F.S.N 0)) := by
    simp [Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.X, Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.IsAbsEqZeroPred22, Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.T,
      Local2.CoreArithmeticNs3248.TensorLiouvilleStruct26]
  rw [hX, ZMod.val_natCast_of_lt hlt]

theorem artin_galois_le_lem_1560 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef F.B) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k', c₁, h₁⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_1156 (L := L) 6 k
  obtain ⟨c₂, h₂⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_46 (L := L) 6
  obtain ⟨c₃, h₃⟩ := artin_galois_eq_zero_lem_760 (L := L)
  refine ⟨k', max c₁ (max c₂ c₃), fun E hE F hR => ?_⟩
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have val_fld_2138 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨-, -, -, hVn, -, -⟩ := h₃ E val_fld_2138 F
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have h_step_hyp_1534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) := by
    let f : convexMeasureDef_696 E.w.D F.S.Ω × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef × ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) →+ convexMeasureDef_696 E.w.D F.S.Ω × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact MatrixLinearNs1134.comp F.X.deriv_norm_eventually_lem (convex_measure_prop_of_surj_lem_8 f hf)
  have hV : MatrixLinearNs1134 F.X.V := (convex_measure_iff_lem_102.mp h_step_hyp_1534).2.1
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
  have : NeZero (E.P ^ F.r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ F.r ∣ F.S.Ω := by
    unfold Local2.CoreArithmeticNs3248.CoreArithmeticNs3722.Ω
    rw [F.matrix_linear_eq_lem_6592, F.r_eq]
    exact dvd_mul_right _ _
  have h_ne_zero_hyp_572 : ((F.S.Ω : ℕ) : ZMod (E.P ^ F.r)) = 0 := (CharP.cast_eq_zero_iff (ZMod (E.P ^ F.r)) _ _).2 hdvd
  have hres : ∀ o, E.tensor_liouville_le_lem_2 F.r (F.X.X 0) o = E.tensor_liouville_le_lem_2 F.r F.X.IsAbsLePred26 o := fun o => by
    funext j
    rw [ArtinGaloisNs2036.artin_galois_eq_lem_202, ArtinGaloisNs2036.artin_galois_eq_lem_202, artin_galois_eq_lem_9236 E F o j]
    push_cast
    rw [h_ne_zero_hyp_572, zero_mul, zero_add]
  have h_le_hyp_11556 : MatrixLinearNs1134 (fun ω => ((fun _ : Unit => E.tensor_liouville_le_lem_2 F.r (F.X.X 0) ω), F.X.V ω)) := by
    have h0 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E.tensor_liouville_le_lem_2 F.r F.X.IsAbsLePred26) F.X.V) :=
      ArtinGaloisNs2036.artin_galois_prop_lem_566 E F.r hdvd F.X.IsAbsLePred26 F.X.V h_step_hyp_1534
    let f : convexMeasureDef_696 E.w.D (E.P ^ F.r) × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef →+ (Unit → convexMeasureDef_696 E.w.D (E.P ^ F.r)) × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef :=
      { toFun := fun p => (fun _ => p.1, p.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y => ⟨(y.1 (), y.2), Prod.ext (funext fun _ => rfl) rfl⟩
    have e : (fun ω => ((fun _ : Unit => E.tensor_liouville_le_lem_2 F.r (F.X.X 0) ω), F.X.V ω)) =
        fun ω => f (mvpoly_poly_eq_lem_28 (E.tensor_liouville_le_lem_2 F.r F.X.IsAbsLePred26) F.X.V ω) := by
      funext ω
      rw [hres ω]
      rfl
    rw [e]
    exact MatrixLinearNs1134.comp h0 (convex_measure_prop_of_surj_lem_8 f hf)
  have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 (fun _ : Unit => F.X.X 0) := by
    let g : convexMeasureDef_696 E.w.D (F.S.N 0) →+ (Unit → convexMeasureDef_696 E.w.D (F.S.N 0)) :=
      { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := fun y => ⟨y (), funext fun _ => rfl⟩
    exact MatrixLinearNs1134.comp h_step_hyp_61424 (convex_measure_prop_of_surj_lem_8 g hg)
  have diff_on_diff_exists_lem_8 : Real.log (Fintype.card (convexMeasureDef_696 E.w.D F.S.cardSumZmodDef)) ≤ E.Z ^ 6 := by
    rw [← log_card_eq_lem_40 E F.X.V hV]
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hVn 2
  have matrix_linear_le_lem_796 : (Fintype.card Unit : ℝ) ≤ E.Z ^ 6 := by
    rw [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ val_fld_588
  have hT := h₂ E val_fld_1674 (ν := Unit) (μ := Unit) F.m (fun _ => E.convex_measure_ne_zero_lem_166 F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => convexMeasureDef_696 E.w.D F.S.cardSumZmodDef) (fun _ => F.X.V) (fun _ => 0) (fun _ => 1) matrix_linear_le_lem_796 matrix_linear_le_lem_796
    (fun _ => F.artin_galois_le_lem_3760) (fun _ => h_step_hyp_61424) (fun _ => hV) (fun _ => diff_on_diff_exists_lem_8) (fun _ => zero_le_one) (fun _ => le_rfl)
  rw [Finset.univ_unique, MatrixLinearNs2036.convex_measure_mem_lem_64, MatrixLinearNs2036.convex_measure_mem_lem_64, CoreArithmeticNs3666.zero_smul',
    one_smul, CoreArithmeticNs3666.convex_measure_eq_lem_2438] at hT
  have h_step_hyp_43650 : ConvexMeasureConeNs2 F.X.V (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) := convex_measure_eq_lem_6708 hV.1
  have hm : (F.m : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.combinatorics_graph_le_lem_680) F.prop_fld_1690
  have hr : (F.r : ℝ) ≤ E.Z ^ 3 :=
    le_trans (le_trans (by exact_mod_cast F.r_le) F.prop_fld_1690) (le_self_pow₀ val_fld_588 (by norm_num))
  have h_step_hyp_42836 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) ≤ E.Z ^ 6 := hVn.trans (pow_le_pow_right₀ val_fld_588 (by norm_num))
  have hpr : ∀ i : Unit, card_abs_prod_le_lem (fun ω => (fun _ : Unit => E.tensor_liouville_le_lem_2 F.r (F.X.X 0)) i ω ≠
      E.tensor_liouville_le_lem_2 F.r ((fun _ : Unit => F.X.X 0) i) ω) ≤ E.sc.τ / 8 := fun _ => by
    have h0 : (fun ω => E.tensor_liouville_le_lem_2 F.r (F.X.X 0) ω ≠ E.tensor_liouville_le_lem_2 F.r (F.X.X 0) ω) = fun _ => False :=
      funext fun ω => by simp
    show card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 F.r (F.X.X 0) ω ≠ E.tensor_liouville_le_lem_2 F.r (F.X.X 0) ω) ≤ E.sc.τ / 8
    rw [h0]
    have hp0 : card_abs_prod_le_lem (fun _ : towerBound => False) = 0 := by simp [card_abs_prod_le_lem]
    rw [hp0]
    exact div_nonneg E.sc.core_arithmetic_lt_lem_244.le (by norm_num)
  have h := h₁ E val_fld_2826 (ν := Unit) F.m F.r (fun _ => E.convex_measure_ne_zero_lem_166 F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0)
    (fun _ => E.tensor_liouville_le_lem_2 F.r (F.X.X 0)) F.X.V (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) matrix_linear_le_lem_796 hm hr (fun _ => F.artin_galois_le_lem_3760) (fun _ => hR)
    (fun _ => F.side 0 (Nat.zero_le _)) matrix_eq_zero_lem_168 h_le_hyp_11556 hpr hT h_step_hyp_42836 h_step_hyp_43650
  have hs : E.artinGaloisDef_332 (fun _ : Unit => E.convex_measure_ne_zero_lem_166 F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0) = F.B := by
    unfold SchemesCurvesNs564.artinGaloisDef_332
    rw [Finset.univ_unique, MatrixLinearNs2036.convex_measure_mem_lem_64]
    rfl
  rwa [hs] at h

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986.ArtinGaloisNs3168

end
