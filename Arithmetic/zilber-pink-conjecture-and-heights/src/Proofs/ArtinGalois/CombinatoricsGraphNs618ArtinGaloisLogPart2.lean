module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPred10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLogCard
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLogPart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field CombinatoricsGraphNs48

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {convexMeasureDef_462 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → WittSubspaceNs8 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594}
  {p : CoreArithmeticNs226 L} {s : σ → ℝ} {cS : ℕ}

theorem artin_galois_prop_of_log_card_lem_18 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS)
    (h_step_hyp_30200 : ∀ α, (S α).Below (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (hW : w.artinGaloisDef_1328 ^ 10 ≤ sc.T)
    (π : 𝓞 L) (h_step_hyp_33522 : p.1.ι π = 0) (nat_deg_lt_fld_2 : π ≠ 0) (h_step_hyp_41560 : NumberField.house (π : L) ≤ sc.T)
    (h_eq_hyp_3336 : NumberField.house ((π : L)⁻¹) ≤ sc.T) {η : ℝ}
    (hη : ∀ (U : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.val_fld_1148 α)) (IsArtinGaloisLtPred22 : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)),
      MatrixLinearNs1134 (fun ω α => (U α ω, IsArtinGaloisLtPred22 α ω)) →
      dist ((w.norm_iff_lem p).nu_2 (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) U ⊞₂
          w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) IsArtinGaloisLtPred22))
        ((w.norm_iff_lem p).nu_2 (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (ST.val_fld_1148 α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (IsArtinGaloisLtPred22 α ω))) ⊞₂
          w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) IsArtinGaloisLtPred22)) ≤ η)
    {h_eq_hyp_460 : σ → Type} [∀ α, Fintype (h_eq_hyp_460 α)] [∀ α, Nonempty (h_eq_hyp_460 α)]
    (X : towerBound → ∀ α, convexMeasureDef_696 w.D (q α)) (Rx : towerBound → ∀ α, h_eq_hyp_460 α) (G : towerBound → ST.CoreArithmeticNs2822) (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G)) :
    ∃ (Y₀ : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.D α)) (X'' : towerBound → ∀ α, convexMeasureDef_696 w.D (q α)),
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G) ∧
      (∀ ω α, X ω α = X'' ω α - zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (Y₀ ω α))) ∧
      ∑ α, s α * (sumIntegralDef sc.n (S α).convex_measure_eq_lem_2594 (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
            IsPrimeSumIntegralNeZeroPred sc.n (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) -
          Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.val_fld_3164.e + artinGaloisDef_178 ST) +
            400 * ST.val_fld_3164.e * sc.T ^ 2) -
          3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.val_fld_3164.e + 20 * artinGaloisDef_178 ST)) -
          Fintype.card σ * (70 * ST.val_fld_3164.e + 40 * artinGaloisDef_178 ST) * (10 * s₀ * √(Fintype.card σ * z)) ≤
        (w.norm_iff_lem p).b (w.IsZmodEqPred2 J fun α ω => X ω α)
          ((w.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
            artinGaloisDef_1214 ST s₀ G)) := by
  classical
  have hI : IsArtinGaloisEqPred1330 w.toConvexMeasureReductionNs := artin_galois_eq_lem_4758 w.toConvexMeasureReductionNs
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ sc.T := by
    rcases le_total w.artinGaloisDef_1328 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num : (10 : ℕ) ≠ 0)).trans hW
  have prop_fld_290 : w.artinGaloisDef_1328 ≤ ST.val_fld_3164.T := by rw [ST.val_fld_3396.2.2.2.2]; linarith
  have h_step_hyp_43328 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hq α).trans hz
  let U : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α) := fun ω => (G ω).1
  let V₀ : towerBound → ∀ _ : σ, convexMeasureDef_696 w.D (ST.h ^ 2) := fun ω => (G ω).2.1
  let H : towerBound → ∀ _ : σ, convexMeasureDef_696 w.D ST.h := fun ω => (G ω).2.2.1
  let Lt : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.D α) := fun ω => (G ω).2.2.2
  have hG : mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H Lt)) = G := rfl
  have hU' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H Lt)))) := by rw [hG]; exact hU
  obtain ⟨Y₀, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782, h_val_hyp_28, h_le_hyp_7820, h_le_hyp_9886, h_mvpoly_poly_eq_hyp_6, h_le_hyp_7926, h_le_hyp_2444, h_step_hyp_570, h_step_hyp_32206, h_step_hyp_23708, h_step_hyp_30960, h_step_hyp_60038⟩ :=
    combinatorics_graph_prop_lem_340 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) q ST.val_fld_1148 (fun _ => ST.h) ST.D (fun _ => π) X Rx U V₀ H Lt hU'
  refine ⟨Y₀, IsCombinatoricsGraphPropPred (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) q ST.val_fld_1148 (fun _ => ST.h) ST.D (fun _ => π)
    (IsCombinatoricsGraphPropPred22 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) q ST.val_fld_1148 (fun _ => ST.h) ST.D (fun _ => π) X U (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀))
      U V₀, ?_, h_le_hyp_7926, ?_⟩
  · rw [← hG]; exact h_le_hyp_2444
  ·
    set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hs'
    have hs'₀ : ∀ α, s' α ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
    let IsArtinGaloisLtPred22 := IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := IsCombinatoricsGraphPropPred22 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) q ST.val_fld_1148 (fun _ => ST.h) ST.D (fun _ => π) X U IsArtinGaloisLtPred22
    let W := IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H Lt Y₀
    let IsArtinGaloisEqPred1428 : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.val_fld_1148 α) := fun α ω =>
      U ω α - zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (ST.val_fld_1148 α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (IsArtinGaloisLtPred22 ω α))
    let combinatoricsGraphDef_120 := w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 s' (fun α ω => U ω α)
    let e₀ := w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 s' IsArtinGaloisEqPred1428
    let h_eq_hyp_7200 := w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 s' (fun α ω => IsArtinGaloisLtPred22 ω α)
    let h_eq_hyp_6896 := w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 s' (fun α ω => IsCombinatoricsGraphPropPred18 (fun _ => ST.h) ST.D IsArtinGaloisLtPred22 W ω α)
    let h_eq_hyp_5420 := w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 s' (fun α ω => IsArtinGaloisPropPred10 ST V₀ H Lt ω α)
    let κ : (∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α)) × (∀ α, convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)) → (∀ α, convexMeasureDef_696 w.D (q α)) :=
      fun uy α => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (uy.1 α)) -
        zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (uy.2 α))
    let κ' : ST.CoreArithmeticNs2822 → (∀ α, convexMeasureDef_696 w.D (q α)) :=
      fun gg α => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (gg.1 α)) -
        zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (π * (ST.D α • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (gg.2.1 α)))
    let m : (towerBound → ∀ α, convexMeasureDef_696 w.D (q α)) → w.W.M.F := fun E => coreArithmeticDef_1216 w.W (fun α ω => E ω α) s'
    let IsAbelianHeightsLtPred32 : (towerBound → ∀ α, convexMeasureDef_696 w.D (q α)) → w.W.M.F := fun E => w.IsZmodEqPred2 J fun α ω => E ω α
    have hXκ : (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) = X := by
      funext ω α
      have := h_mvpoly_poly_eq_hyp_6 ω α
      simp only [Pi.add_apply, κ]
      rw [this]; abel
    have h_eq_hyp_6708 : ∀ X' : ∀ α, towerBound → convexMeasureDef_696 w.D (q α), w.IsZmodEqPred2 J X' = w.IsZmodZmodEqPred12 J (fun _ => 1) X' := fun X' => by
      simp only [CombinatoricsGraphNs232.IsZmodEqPred2, CombinatoricsGraphNs232.IsZmodZmodEqPred12, one_smul]
    have h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32 := by
      intro g E hE
      simp only [IsAbelianHeightsLtPred32, h_eq_hyp_6708]
      exact w.zmod_eq_lem_346 J _ g E hE
    have h_ne_zero_hyp_1232 : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (IsAbelianHeightsLtPred32 E) := fun E hE => by
      simp only [IsAbelianHeightsLtPred32, h_eq_hyp_6708]
      exact w.combinatorics_graph_eq_zero_of_zmod_lem_8 J _ hE
    have h_step_hyp_46596 : MatrixLinearNs1134 G := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hU
    have hX : MatrixLinearNs1134 X := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hU)
    have h_step_hyp_62246 : MatrixLinearNs1134 U := by
      have h' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H Lt))) := by rw [hG]; exact h_step_hyp_46596
      exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h'
    have h_step_hyp_51294 : MatrixLinearNs1134 IsArtinGaloisLtPred22 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_log_le_hyp_782))
    have h_step_hyp_29240 : MatrixLinearNs1134 (IsCombinatoricsGraphPropPred18 (fun _ => ST.h) ST.D IsArtinGaloisLtPred22 W) := by
      rw [← h_step_hyp_60038]; exact h_step_hyp_51294.convex_measure_eq_lem_1760 h_step_hyp_570
    obtain ⟨hn1, hn2, hn3, h_le_hyp_8176, h_le_hyp_11738⟩ := log_card_le_lem_282 ST h_step_hyp_43328 h_step_hyp_41560 hW
    obtain ⟨h_step_hyp_40688, h_step_hyp_47418, h_step_hyp_7716, h_step_hyp_41858, h_step_hyp_14868⟩ := core_arithmetic_prop_of_zmod_lem_42 ST h_step_hyp_43328 h_step_hyp_41560 hW X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨h_step_hyp_44252, h_lt_hyp_1022⟩ := core_arithmetic_eq_of_zmod_lem_230 ST X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨h_step_hyp_3728, h_step_hyp_28074⟩ := core_arithmetic_prop_of_zmod_lem_30 ST (π := π) X Rx U V₀ H Lt Y₀ hv1 h_step_hyp_570 h_step_hyp_32206 h_step_hyp_23708 h_step_hyp_30960 h_step_hyp_60038
    have h_step_hyp_44738 : MatrixLinearNs1134 (fun ω α => IsArtinGaloisEqPred1428 α ω) := h_step_hyp_47418
    have h_step_hyp_16648 : MatrixLinearNs1134 (IsArtinGaloisPropPred10 ST V₀ H Lt) := h_step_hyp_44252
    have h_step_hyp_48068 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 G Y₀)) := by rw [← hG]; exact matrix_linear_eq_lem_4296
    have hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 IsArtinGaloisLtPred22 W))) := h_log_le_hyp_782
    have h_le_hyp_15224 : IsConvexMeasureEqPred184 U G := by rw [← hG]; exact h_val_hyp_28
    have h_step_hyp_5208 : IsConvexMeasureEqPred184 IsArtinGaloisLtPred22 (mvpoly_poly_eq_lem_28 G Y₀) := by rw [← hG]; exact h_le_hyp_7820
    have h_eq_hyp_7034 : IsConvexMeasureEqPred184 W (mvpoly_poly_eq_lem_28 G Y₀) := by rw [← hG]; exact h_le_hyp_9886
    have heU : ConvexMeasureConeNs2 U combinatoricsGraphDef_120 := w.combinatorics_graph_eq_of_zmod_lem_94 ST.CoreArithmeticNs896 s' h_step_hyp_62246
    have he₀ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) e₀ := by
      refine (w.combinatorics_graph_eq_of_zmod_lem_94 ST.CoreArithmeticNs896 s' h_step_hyp_44738).mono ?_
      intro ω ω' h
      have h1 : U ω = U ω' := (Prod.ext_iff.1 h).1
      have h2 : IsArtinGaloisLtPred22 ω = IsArtinGaloisLtPred22 ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [IsArtinGaloisEqPred1428, h1, h2]
    have h_step_hyp_23988 : ConvexMeasureConeNs2 IsArtinGaloisLtPred22 h_eq_hyp_7200 := w.combinatorics_graph_eq_of_zmod_lem_94 ST.CoreArithmeticNs684 s' h_step_hyp_51294
    have h_mem_hyp_4118 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 IsArtinGaloisLtPred22 W) h_eq_hyp_6896 := by
      refine (w.combinatorics_graph_eq_of_zmod_lem_94 ST.CoreArithmeticNs684 s' h_step_hyp_29240).mono ?_
      intro ω ω' h
      have h1 : IsArtinGaloisLtPred22 ω = IsArtinGaloisLtPred22 ω' := congrArg Prod.fst h
      have h2 : W ω = W ω' := congrArg Prod.snd h
      funext α j
      change IsArtinGaloisLtPred22 ω α j + (((W ω α j).val : ℕ) : ZMod _) = IsArtinGaloisLtPred22 ω' α j + (((W ω' α j).val : ℕ) : ZMod _)
      rw [h1, h2]
    have h_step_hyp_39666 : ConvexMeasureConeNs2 G h_eq_hyp_5420 := by
      refine (w.combinatorics_graph_eq_of_zmod_lem_94 ST.CoreArithmeticNs684 s' h_step_hyp_16648).mono ?_
      intro ω ω' h
      funext α
      show IsArtinGaloisPropPred10 ST V₀ H Lt ω α = IsArtinGaloisPropPred10 ST V₀ H Lt ω' α
      have e : ∀ o, IsArtinGaloisPropPred10 ST V₀ H Lt o =
          IsArtinGaloisPropPred10 ST (fun _ => (G o).2.1) (fun _ => (G o).2.2.1) (fun _ => (G o).2.2.2) ω := fun o => rfl
      rw [e ω, e ω', h]
    have h_le_hyp_13544 : ConvexMeasureConeNs14 combinatoricsGraphDef_120 := w.combinatorics_graph_eq_zero_of_zmod_lem_8 ST.CoreArithmeticNs896 s' h_step_hyp_62246
    have h_le_hyp_13278 : ConvexMeasureConeNs14 e₀ := w.combinatorics_graph_eq_zero_of_zmod_lem_8 ST.CoreArithmeticNs896 s' h_step_hyp_44738
    have h_step_hyp_52314 : ConvexMeasureConeNs14 h_eq_hyp_7200 := w.combinatorics_graph_eq_zero_of_zmod_lem_8 ST.CoreArithmeticNs684 s' h_step_hyp_51294
    have h_step_hyp_6496 : ConvexMeasureConeNs14 h_eq_hyp_6896 := w.combinatorics_graph_eq_zero_of_zmod_lem_8 ST.CoreArithmeticNs684 s' h_step_hyp_29240
    have h_step_hyp_12904 : ConvexMeasureConeNs14 h_eq_hyp_5420 := w.combinatorics_graph_eq_zero_of_zmod_lem_8 ST.CoreArithmeticNs684 s' h_step_hyp_16648
    have h_zmod_eq_hyp_50 : h_step_hyp_570 • h_eq_hyp_7200 = h_eq_hyp_6896 := by
      have := w.zmod_eq_lem_346 ST.CoreArithmeticNs684 s' h_step_hyp_570 IsArtinGaloisLtPred22 h_step_hyp_51294
      exact this.trans (by rw [h_step_hyp_60038])
    have val_fld_128 : dist ((w.norm_iff_lem p).nu_2 (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_7200)) ((w.norm_iff_lem p).nu_2 (e₀ ⊞₂ h_eq_hyp_7200)) ≤ η := by
      have h_step_hyp_8994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 IsArtinGaloisLtPred22 W)) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_log_le_hyp_782
      obtain ⟨val_fld_4958, hYW, h_step_hyp_62736⟩ := convex_measure_iff_lem_102.1 h_step_hyp_8994
      obtain ⟨h_le_hyp_11368, -, -⟩ := convex_measure_iff_lem_102.1 hYW
      have hUY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) :=
        convex_measure_iff_lem_102.2 ⟨val_fld_4958, h_le_hyp_11368, h_step_hyp_62736.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 U) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 IsArtinGaloisLtPred22 W)⟩
      let e : (∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α)) × (∀ α, convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)) ≃
          ∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α) × convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2) :=
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact hη (fun α ω => U ω α) (fun α ω => IsArtinGaloisLtPred22 ω α) (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hUY e)
    have hT : ST.val_fld_3164.T = 2 * sc.T := ST.val_fld_3396.2.2.2.2
    have h_mem_hyp_1934 : (∑ α, s α * sumIntegralDef sc.n (S α).convex_measure_eq_lem_2594 (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
        Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.val_fld_3164.e + artinGaloisDef_178 ST))) ≤
        tensorLiouvilleDef_126 (IsAbelianHeightsLtPred32 fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) ((e₀ ⊞₂ h_eq_hyp_7200) ⊞₂ m Z) := by
      have hpg := w.artin_galois_prop_lem_858 ST.val_fld_1388 prop_fld_290 ST.CoreArithmeticNs896 ST.CoreArithmeticNs684 hs'₀ (fun α ω => X ω α) (fun α ω => Z ω α) IsArtinGaloisEqPred1428
        (fun α ω => IsArtinGaloisLtPred22 ω α) h_step_hyp_40688 h_step_hyp_7716 h_step_hyp_41858 hn1 h_step_hyp_14868
      have e2 : IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) = w.IsZmodEqPred2 ST.val_fld_1388 (fun α ω => X ω α) := by
        rw [hXκ]; simp only [IsAbelianHeightsLtPred32, CombinatoricsGraphNs232.IsZmodEqPred2, ST.sum_eq_lem_1426]
      rw [e2]
      have hn : ST.val_fld_3164.n = sc.n := ST.val_fld_3396.2.1
      have hs0 : ∀ α, 0 ≤ s α := fun α => by
        rcases hs α with h | h
        · exact h.ge
        · exact (div_nonneg g.val_fld_5168.le (by linarith)).trans h.1
      have hsum : ∑ α, ((s' α : ℝ≥0) : ℝ) * sumIntegralDef ST.val_fld_3164.n (S α).convex_measure_eq_lem_2594
            (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) =
          ∑ α, s α * sumIntegralDef sc.n (S α).convex_measure_eq_lem_2594 (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) := by
        rw [hn]; congr 1; funext α; rw [hs', Real.coe_toNNReal _ (hs0 α)]
      simp only [artinGaloisDef_178]
      rw [hsum, hT] at hpg
      rw [hT]
      exact hpg
    have ho : dist (IsAbelianHeightsLtPred32 (convex_measure_eq_lem_1760 h_step_hyp_570 fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W W)
        (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W W) ≤
        Fintype.card σ * (70 * ST.val_fld_3164.e + 40 * artinGaloisDef_178 ST) := by
      have h_step_hyp_15522 : ∀ α, MatrixLinearNs1134 (fun ω => convex_measure_eq_lem_1760 h_step_hyp_570 X ω α) := (convex_measure_iff_lem_316.1 (hX.convex_measure_eq_lem_1760 h_step_hyp_570)).1
      have hps := w.artin_galois_prop_of_log_card_lem_28 ST.val_fld_1388 prop_fld_290 (fun α ω => X ω α) (fun α ω => convex_measure_eq_lem_1760 h_step_hyp_570 X ω α) (fun α ω => W ω α) h_le_hyp_8176
        h_step_hyp_3728 h_step_hyp_15522 (fun α d => -(π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) d)) hn1 h_le_hyp_11738 (fun α => (h_step_hyp_28074 α).trans hn2)
      have e1 : IsAbelianHeightsLtPred32 (convex_measure_eq_lem_1760 h_step_hyp_570 fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) = w.IsZmodEqPred2 ST.val_fld_1388 (fun α ω => convex_measure_eq_lem_1760 h_step_hyp_570 X ω α) := by
        rw [hXκ]; simp only [IsAbelianHeightsLtPred32, CombinatoricsGraphNs232.IsZmodEqPred2, ST.sum_eq_lem_1426]
      have e2 : IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) = w.IsZmodEqPred2 ST.val_fld_1388 (fun α ω => X ω α) := by
        rw [hXκ]; simp only [IsAbelianHeightsLtPred32, CombinatoricsGraphNs232.IsZmodEqPred2, ST.sum_eq_lem_1426]
      rw [e1, e2]
      exact hps
    have ho' : dist h_eq_hyp_6896 h_eq_hyp_5420 ≤ Fintype.card σ * s₀ * (20 * ST.val_fld_3164.e + 20 * artinGaloisDef_178 ST) :=
      w.card_le_lem_378 ST.CoreArithmeticNs684 prop_fld_290 hs'₀ (fun α ω => IsCombinatoricsGraphPropPred18 (fun _ => ST.h) ST.D IsArtinGaloisLtPred22 W ω α)
        (fun α ω => IsArtinGaloisPropPred10 ST V₀ H Lt ω α) (convex_measure_iff_lem_316.1 h_step_hyp_29240).1 (convex_measure_iff_lem_316.1 h_step_hyp_16648).1 hn1
        (fun α => (h_lt_hyp_1022 α).trans hn3)
    have h_step_hyp_56032 : ∀ B : WittSubspaceNs122, B.Is W → -(∑ α, s α * IsPrimeSumIntegralNeZeroPred sc.n
        (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.val_fld_3164.e * sc.T ^ 2)) ≤ tensorLiouvilleDef_126 h_eq_hyp_6896 (B.mvpoly_poly_eq_lem_14 w.W) :=
      fun B hB => sum_prop_of_log_card_lem_2 ST hσ hs hs₀ hq hz _ (convex_measure_iff_lem_316.1 h_step_hyp_29240).1 W B hB
    have h_lt_hyp_82 : norm_integral_eq_of_measurable_lem ((combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_6896) ⊞₂ m Z) ≤ 10 * s₀ * √(Fintype.card σ * z) :=
      artin_galois_prop_of_log_card_lem ST h_step_hyp_30200 hf hP hσ hs hs₀ h_eq_hyp_9780 hq hz (fun α ω => U ω α) h_step_hyp_62246
        (fun α ω => IsCombinatoricsGraphPropPred18 (fun _ => ST.h) ST.D IsArtinGaloisLtPred22 W ω α) h_step_hyp_29240 Z (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hZU)
    have key := core_arithmetic_prop_of_prime_lem_60 hI p m (convex_measure_prop_lem_406 s') (zmod_eq_lem_122 hs'₀) (fun E hE => combinatorics_graph_eq_of_zmod_lem_158 s' hE) IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232
      Z G Y₀ U IsArtinGaloisLtPred22 W h_step_hyp_48068 hZU h_le_hyp_15224 h_step_hyp_5208 h_eq_hyp_7034 heU he₀ h_step_hyp_23988 h_mem_hyp_4118 h_step_hyp_39666 h_le_hyp_13544 h_le_hyp_13278 h_step_hyp_52314 h_step_hyp_6496 h_step_hyp_12904 κ κ' h_step_hyp_570 h_step_hyp_32206 h_step_hyp_23708
      h_step_hyp_30960 h_zmod_eq_hyp_50 val_fld_128 h_mem_hyp_1934 ho ho' h_step_hyp_56032 h_lt_hyp_82
    have hB : IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) = w.IsZmodEqPred2 J fun α ω => X ω α := by
      simp only [IsAbelianHeightsLtPred32]; congr 1; funext α ω; exact congrFun (congrFun hXκ ω) α
    have hM : m (fun ω => Z ω + κ' (G ω)) = coreArithmeticDef_1216 w.W (fun α ω => IsCombinatoricsGraphPropPred (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) q ST.val_fld_1148 (fun _ => ST.h)
        ST.D (fun _ => π) Z U V₀ ω α) s' := by
      simp only [m]; congr 1; funext α ω; simp only [Pi.add_apply, κ', IsCombinatoricsGraphPropPred]; abel
    have hR : (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_5420) ⊞₂ s₀ • IsMvpolyPolyIdealEqZeroPred12 w.W G = artinGaloisDef_1214 ST s₀ G := rfl
    rw [hB, hM, hR] at key
    have hN : norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J fun α ω => X ω α) ≤ 3 * sc.T :=
      artin_galois_prop_of_log_card_lem_4 ST h_step_hyp_30200 hf hP hσ hs hs₀ h_eq_hyp_9780 hq hz (fun α ω => X ω α) hX
    have h_lt_hyp_1032 : 0 ≤ η := dist_nonneg.trans val_fld_128
    have hΦ : 0 ≤ artinGaloisDef_178 ST := Real.sqrt_nonneg _
    have he'' : 0 < ST.val_fld_3164.e := ST.val_fld_3164.polynomial_rings_lt_lem_40
    have h_le_hyp_12722 : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (20 * ST.val_fld_3164.e + 20 * artinGaloisDef_178 ST) := by positivity
    have h_step_hyp_34784 : norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J fun α ω => X ω α) * (η + Fintype.card σ * s₀ * (20 * ST.val_fld_3164.e + 20 * artinGaloisDef_178 ST)) ≤
        3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.val_fld_3164.e + 20 * artinGaloisDef_178 ST)) :=
      mul_le_mul_of_nonneg_right hN (by linarith)
    have hsum : ∑ α, s α * (sumIntegralDef sc.n (S α).convex_measure_eq_lem_2594 (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          IsPrimeSumIntegralNeZeroPred sc.n (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) =
        ∑ α, s α * sumIntegralDef sc.n (S α).convex_measure_eq_lem_2594 (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          ∑ α, s α * IsPrimeSumIntegralNeZeroPred sc.n (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext α; ring
    rw [hsum]
    nlinarith [key, h_step_hyp_34784]

end AnalyticZeroFree.Field.Quantitative
