module

public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.ArtinGalois.CoreArithmeticNs2400ArtinGalois1894
public import Proofs.ConvexMeasure.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs276SubmoduleMatrixCard
public import Proofs.ConvexMeasure.ConvexMeasureBasicNs2BasicConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisHostNsHostArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs1798

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

private theorem artin_galois_prop_lem_2702 {J : Finset CombinatoricsGraphNs16} {x : h.W.M.F} (hx : ConvexMeasureConeNs26 J x) (a : ℝ) :
    ConvexMeasureConeNs26 J (FilteredRingGrading.propIndicator (x.step a)) := by
  intro g I' hg hd
  have e : h.W.matrix_linear_eq_lem_120 g x = x := hx g I' hg hd
  show h.W.matrix_linear_eq_lem_120 g (FilteredRingGrading.propIndicator (x.step a)) = FilteredRingGrading.propIndicator (x.step a)
  refine FilteredRingGrading.ext (funext fun b => ?_)
  rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs
  · simp
  · rw [← ConvexMeasureNs210.convex_measure_eq_lem_2926, e]
  · simp

private theorem artin_galois_eq_lem_3928 {J : Finset CombinatoricsGraphNs16} {w : h.W.M.F} (hw : ConvexMeasureConeNs26 J w) : ConvexMeasureConeNs26 J w.matrix_linear_eq_lem_3254 := by
  intro g I' hg hd
  have e : h.W.matrix_linear_eq_lem_120 g w = w := hw g I' hg hd
  show h.W.matrix_linear_eq_lem_120 g w.matrix_linear_eq_lem_3254 = w.matrix_linear_eq_lem_3254
  unfold FilteredRingGrading.matrix_linear_eq_lem_3254
  rw [ConvexMeasureNs210.convex_measure_eq_lem_1200, e]

private theorem artin_galois_eq_lem_10446 (n : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X) (z : h.W.M.F) :
    convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n z.matrix_linear_eq_lem_3254 = convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) n z := by
  unfold convex_measure_eq_lem_4730
  split_ifs with hb
  · simp only [Place.nu_2, FilteredRingGrading.convex_measure_eq_zero_lem_670 (AnalyticZeroFree.Field.ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 h.toExt)]
  · rfl

private theorem artin_galois_mem_lem_340 (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset CombinatoricsGraphNs16, ConvexMeasureConeNs26 I x) :
    ∃ J₀ : Finset CombinatoricsGraphNs16, ∀ x ∈ l, ConvexMeasureConeNs26 J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (matrix_eq_zero_lem_168 x hx).mono Finset.subset_union_right

theorem artin_galois_le_of_disjoint_lem_2 (U : ConvexMeasureNs30 h p ℓ A ρ o) (i : ι) {J : Finset CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : Disjoint U.I₀ J)
    {x : h.W.M.F} (hx : ConvexMeasureConeNs26 J x) (a : ℝ) :
    tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef (U.val_fld_2370 i).1).matrix_linear_eq_lem_3254 (FilteredRingGrading.propIndicator (U.s.prodDef_4.res.red (x.step a))).matrix_linear_eq_lem_3254 ≤ U.e := by
  have hm1 := AnalyticZeroFree.Field.ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 h.toExt
  rw [← ArtinDedekindLSeries.ConvexMeasureIncNs.convex_measure_eq_lem_4052 U.s.prodDef_4.res (U.val_fld_2370 i).1 (x.step a)]
  have core_arithmetic_eq_lem_15176 : U.s.prodDef_4.convex_measure_eq_lem_7024 (U.s.prodDef_4.nu_2 (FilteredRingGrading.propIndicator (x.step a))) = 0 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs.artin_galois_eq_zero_lem_230 _ _
  change U.s.prodDef_4.b (U.val_fld_2370 i).1 (U.s.prodDef_4.nu_2 (FilteredRingGrading.propIndicator (x.step a))) ≤ U.e
  rw [U.s.artin_galois_eq_lem_8352 (U.val_fld_2370 i).1 core_arithmetic_eq_lem_15176, U.s.artin_galois_eq_lem_2824]
  obtain ⟨J₀, hJ₀⟩ := artin_galois_mem_lem_340 U.s.IsSchemesCurvesNeZeroPred10 (fun z hz => let ⟨I', _, hI'⟩ := U.s.log_eventually_lem_8 z hz; ⟨I', hI'⟩)
  obtain ⟨σ, h_step_hyp_50652, h_step_hyp_6148, val_fld_1388, h_norm_le_hyp_172, -, h_le_hyp_6006⟩ := artin_galois_prop_of_disjoint_lem_10 U.s J₀ hJ₀ matrix_eq_zero_lem_168
  have hind : ConvexMeasureConeNs26 J (FilteredRingGrading.propIndicator (x.step a)) := artin_galois_prop_lem_2702 hx a
  have e1 := ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs2400.artin_galois_eq_lem_8996 U.s σ h_step_hyp_50652 ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1) ((injDef_80 h.toExt).φ (FilteredRingGrading.propIndicator (x.step a)))
  rw [h_step_hyp_6148 _ (U.abs_eq_zero_fld i).1] at e1
  obtain ⟨matrixLinearDef_936, hg0⟩ := (injDef_80 h.toExt).spec J
  have hφ : (injDef_80 h.toExt).φ (FilteredRingGrading.propIndicator (x.step a)) = matrixLinearDef_936 • FilteredRingGrading.propIndicator (x.step a) := hg0 _ hind
  have hI1 : ConvexMeasureExactNs (FilteredRingGrading.propIndicator (x.step a)) 1 := by
    refine ⟨by rw [FilteredRingGrading.convex_measure_le_lem_1502, if_pos (by norm_num)], fun b hb => ?_⟩
    rw [FilteredRingGrading.convex_measure_le_lem_1502, if_neg (by linarith), if_neg (by linarith)]
  have val_fld_4384 : ConvexMeasureExactNs (σ • (injDef_80 h.toExt).φ (FilteredRingGrading.propIndicator (x.step a))) 1 := by
    rw [hφ, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14]
    exact AnalyticZeroFree.Field.ConvexMeasureBasicNs2.galois_le_lem_8 h.toExt σ (AnalyticZeroFree.Field.ConvexMeasureBasicNs2.galois_le_lem_8 h.toExt matrixLinearDef_936 hI1)
  have h_mem_hyp_204 : norm_integral_eq_of_measurable_lem (σ • (injDef_80 h.toExt).φ (FilteredRingGrading.propIndicator (x.step a))) ≤ 1 := by
    rw [hφ, ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs276.convex_measure_mem_lem_478, ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs276.convex_measure_mem_lem_478]
    exact PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_le_lem_1518 hm1 _
  have hA : (σ • (injDef_80 h.toExt).φ (FilteredRingGrading.propIndicator (x.step a))).matrix_linear_eq_lem_3254 ∈ IsAbsExistsPred58 h.toExt U.r' := by
    refine ⟨FilteredRingGrading.convex_measure_eq_zero_lem_532 hm1 _, ⟨_, val_fld_4384.convex_measure_eq_lem_126 _⟩, ?_, val_fld_1388, h_norm_le_hyp_172, artin_galois_eq_lem_3928 (h_le_hyp_6006 _ hind)⟩
    exact (FilteredRingGrading.matrix_linear_le_lem_668 hm1 _).trans (h_mem_hyp_204.trans U.one_le)
  have hμ : (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 (σ • (injDef_80 h.toExt).φ (FilteredRingGrading.propIndicator (x.step a))).matrix_linear_eq_lem_3254 ∈
      (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).coreArithmeticDef_120 (IsAbsExistsPred58 h.toExt U.r') U.s.IsConvexMeasureExistsPred2 2 :=
    Or.inl (Or.inr ⟨U.s.IsConvexMeasureExistsPred2, Set.mem_singleton _, _, hA, rfl⟩)
  have key := U.schemes_curves_eq_lem_248.abelian_heights_le_lem_226 _ hμ _ (U.mem i).1
  have h_le_hyp_12520 : (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 (σ • (injDef_80 h.toExt).φ (FilteredRingGrading.propIndicator (x.step a))).matrix_linear_eq_lem_3254 =
      (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 (σ • (injDef_80 h.toExt).φ (FilteredRingGrading.propIndicator (x.step a))) :=
    artin_galois_eq_lem_10446 _ _
  rw [h_le_hyp_12520, e1] at key
  exact key

theorem artin_galois_eq_zero_lem_110 (U : ConvexMeasureNs30 h p ℓ A ρ o) (i : ι) : (U.val_fld_2370 i).1.integrable_integral_eq_of_tendsto_lem = 0 := by
  have hc : ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1).integrable_integral_eq_of_tendsto_lem = 0 := (U.IsCoreArithmeticMemPred22.1 _ (U.mem i).1).1
  obtain ⟨matrixLinearDef_936, hg0⟩ := (injDef_80 h.toExt).spec U.I₀
  rw [hg0 _ (U.abs_eq_zero_fld i).1, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_6816] at hc
  exact hc

end ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs1798
