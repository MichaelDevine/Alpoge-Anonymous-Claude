module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleGenConvexMeasureGenPart2

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 ConvexMeasureNs826 CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem card_eq_lem_550 (X : M.Sub Unit) : matrixLinearDef_900 (M := M) (X.pow ι) = Fintype.card ι * matrixLinearDef_900 X := by
  simpa [matrixLinearDef_900, matrix_linear_eq_zero_lem_454, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (M.toCoreArithmeticNs3730.card_eq_lem_648 ι X ⊥)

theorem convex_measure_prop_of_matrix_lem_38 (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) (A ⊓ X.pow ι) ≤
      matrixLinearDef_900 (M := M) (A ⊓ tensorLiouvilleDef_10 t ⊥ ⊓ X.pow ι) + matrixLinearDef_900 (M := M) (A.map t ⊓ X.pow κ) := by
  rw [inf_right_comm]
  have h := ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_inf (matrix_le_lem_6 t (@inf_le_left _ _ A _))
    ((matrix_le_lem_6 t inf_le_right).trans (sum_le_of_matrix_lem_28 t X)))
  rw [convex_measure_eq_lem_1920, convex_measure_eq_lem_1920] at h
  linarith [convex_measure_eq_of_matrix_lem_64 t (A ⊓ X.pow ι)]

theorem core_arithmetic_eq_of_matrix_lem_142 (t : Matrix κ ι R) (B : M.Sub κ) :
    matrixLinearDef_900 (M := M) (⊤ : M.Sub ι) + matrixLinearDef_900 (M := M) (B ⊓ map t ⊤) =
      matrixLinearDef_900 (M := M) (B.tensorLiouvilleDef_10 t) + matrixLinearDef_900 (M := M) (map t ⊤) := by
  have h₁ := convex_measure_eq_of_matrix_lem_64 t (⊤ : M.Sub ι)
  have h₂ := convex_measure_eq_of_matrix_lem_64 t (tensorLiouvilleDef_10 t B)
  rw [← top_inf_eq (tensorLiouvilleDef_10 t B), submodule_matrix_eq_lem_14, inf_assoc, ← matrix_eq_lem_32, inf_bot_eq] at h₂
  simp only [top_inf_eq, inf_comm _ B] at h₁ h₂
  linarith

theorem convex_measure_prop_of_matrix_lem_30 (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    matrixLinearDef_900 (M := M) (⊤ ⊓ X.pow ι) + matrixLinearDef_900 (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      matrixLinearDef_900 (M := M) (B.tensorLiouvilleDef_10 t ⊓ X.pow ι) + matrixLinearDef_900 (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have h₂ := convex_measure_eq_of_matrix_lem_64 t (X.pow ι ⊓ tensorLiouvilleDef_10 t B)
  rw [submodule_matrix_eq_lem_14, inf_assoc, ← matrix_eq_lem_32, inf_bot_eq, inf_comm _ B] at h₂
  have h₃ := ConvexMeasureNs2062.core_arithmetic_le_lem_1416 B (le_inf (matrix_le_lem_6 t le_top) (sum_le_of_matrix_lem_28 t X))
  simp only [convex_measure_eq_lem_1920] at h₃
  rw [top_inf_eq, inf_comm (tensorLiouvilleDef_10 t B), inf_assoc B]
  linarith [convex_measure_eq_of_matrix_lem_64 t (X.pow ι)]

def convexMeasureDef_420 (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  matrixLinearDef_900 (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then matrixLinearDef_900 S else 0

def integralDef_28 (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, convexMeasureDef_420 x S a

theorem convex_measure_eq_zero_lem_620 (x : M.F) (S : M.Sub Unit) : integralDef_28 x S = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) x := by
  rw [FilteredRingGrading.integral_le_lem_134, integralDef_28]
  congr 1 with a
  rw [convexMeasureDef_420, matrix_mem_lem_262, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920]

theorem card_ne_zero_lem_56 [IsEmpty ι] (x : M.F) (S : M.Sub ι) : convexMeasureDef_420 x S = 0 := by
  funext a
  simp [convexMeasureDef_420, matrix_linear_eq_lem_11300 S ⊥, convex_measure_eq_zero_lem_754]

section Power

variable (M ι) [Nonempty ι]

theorem card_ne_zero_lem_20 : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp

abbrev ConvexMeasureStruct40 : Type := (M.mvpolyPolyDegDef _ (card_ne_zero_lem_20 ι)).Sub ι

variable {M ι}

def cardDef_40 (S : M.Sub ι) : ConvexMeasureStruct40 M ι := S

theorem card_eq_lem_50 (S : M.Sub ι) : val (cardDef_40 S) = matrixLinearDef_900 S / Fintype.card ι :=
  (convex_measure_prop_lem_1324 M _ (card_ne_zero_lem_20 ι) S).trans (by rw [div_eq_inv_mul]; simp)

variable (ι)

def convexMeasureDef_322 : M.Sub Unit →o ConvexMeasureStruct40 M ι := ⟨fun U => U.pow ι, fun _ _ h => matrix_linear_le_lem_1692 h⟩

theorem card_ne_zero_lem_8 (U : M.Sub Unit) : val (convexMeasureDef_322 ι U) = val U := by
  change ConvexMeasureNs2062.val (cardDef_40 (CoreArithmeticNs170.Sub.pow ι U)) = _
  rw [card_eq_lem_50, card_eq_lem_550, ConvexMeasureNs826.convex_measure_eq_lem_1920, mul_div_cancel_left₀ _ (by positivity)]

theorem convex_measure_eq_lem_680 : convexMeasureDef_322 ι (⊤ : M.Sub Unit) = ⊤ := CoreArithmeticNs170.Sub.matrix_linear_le_lem_1510

def convexMeasureDef_772 (x : M.F) : FilteredRingGrading (ConvexMeasureStruct40 M ι) := FilteredRingGrading.convex_measure_prop_lem_10 (convexMeasureDef_322 ι) (card_ne_zero_lem_8 ι) (convex_measure_eq_lem_680 ι) x

theorem convex_measure_eq_lem_4754 (x y : M.F) : dist (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι y) = dist x y :=
  FilteredRingGrading.convex_measure_eq_lem_2182 _ (card_ne_zero_lem_8 ι) (convex_measure_eq_lem_680 ι) (fun U V => CoreArithmeticNs170.Sub.submodule_eq_lem_288 U V) x y

theorem convex_measure_eq_lem_6954 (x : M.F) : norm_integral_eq_of_measurable_lem (convexMeasureDef_772 ι x) = norm_integral_eq_of_measurable_lem x := by
  have h0 : convexMeasureDef_772 ι (0 : M.F) = 0 := FilteredRingGrading.convex_measure_eq_zero_lem_252 _ (card_ne_zero_lem_8 ι) (convex_measure_eq_lem_680 ι)
  rw [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ← h0, convex_measure_eq_lem_4754]

theorem convex_measure_eq_lem_6242 (x y : M.F) : convexMeasureDef_772 ι (x ⊞₂ y) = convexMeasureDef_772 ι x ⊞₂ convexMeasureDef_772 ι y :=
  FilteredRingGrading.abs_mem_lem_208 _ (card_ne_zero_lem_8 ι) (convex_measure_eq_lem_680 ι) (fun U V => CoreArithmeticNs170.Sub.submodule_eq_lem_288 U V) x y

variable {ι}

theorem card_le_lem_424 (x : M.F) (S : M.Sub ι) (a : ℝ) : convexMeasureDef_420 x S a = Fintype.card ι *
    (val (cardDef_40 S ⊓ (convexMeasureDef_772 ι x).step a) - if a ≤ 0 then val (cardDef_40 S) else 0) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [show (convexMeasureDef_772 ι x).step a = CoreArithmeticNs170.Sub.pow ι (x.step a) from
    FilteredRingGrading.convex_measure_eq_lem_466 _ (card_ne_zero_lem_8 ι) (convex_measure_eq_lem_680 ι) x a, convexMeasureDef_420]
  change _ = _ * (ConvexMeasureNs2062.val (cardDef_40 (S ⊓ CoreArithmeticNs170.Sub.pow ι (x.step a))) - _)
  rw [card_eq_lem_50, card_eq_lem_50, mul_sub, mul_div_cancel₀ _ hc]
  split_ifs <;> simp [mul_div_cancel₀ _ hc]

theorem integrable_card_eq_lem (x : M.F) (S : M.Sub ι) :
    integralDef_28 x S = Fintype.card ι * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (cardDef_40 S)) (convexMeasureDef_772 ι x) := by
  rw [integralDef_28, FilteredRingGrading.integral_le_lem_134, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (card_le_lem_424 x S))

end Power

theorem integrable_le_lem_18 (x : M.F) (S : M.Sub ι) : Integrable (convexMeasureDef_420 x S) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact card_ne_zero_lem_56 x S ▸ integrable_zero _ _ _
  · exact funext (card_le_lem_424 x S) ▸ (FilteredRingGrading.integrable_le_lem_4 (cardDef_40 S) (convexMeasureDef_772 ι x)).const_mul _

private theorem convex_measure_eq_zero_lem_686 [IsEmpty ι] (x : M.F) (S : M.Sub ι) : integralDef_28 x S = 0 := by
  simp [integralDef_28, card_ne_zero_lem_56 x S]

theorem convex_measure_exists_lem_382 (x y : M.F) (S : M.Sub ι) : integralDef_28 x S + integralDef_28 y S ≤ integralDef_28 (x ⊞₂ y) S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [convex_measure_eq_zero_lem_686]
  · rw [integrable_card_eq_lem, integrable_card_eq_lem, integrable_card_eq_lem, convex_measure_eq_lem_6242, ← mul_add]
    exact mul_le_mul_of_nonneg_left (CoreArithmeticNs3666.convex_measure_le_lem_3684 _ _ _) (Nat.cast_nonneg _)

theorem card_le_lem_926 (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, integralDef_28 x S ≤ C * norm_integral_eq_of_measurable_lem x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, le_rfl, fun x => by simp [convex_measure_eq_zero_lem_686]⟩
  refine ⟨Fintype.card ι * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator (cardDef_40 S)),
    mul_nonneg (Nat.cast_nonneg _) dist_nonneg, fun x => ?_⟩
  rw [integrable_card_eq_lem, mul_assoc, ← convex_measure_eq_lem_6954 ι x]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (CoreArithmeticNs3666.abs_le_lem_606 _ _)) (by positivity)

theorem convex_measure_eq_lem_7446 (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    integralDef_28 ((FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 c) S = matrixLinearDef_900 (M := M) (S ⊓ U.pow ι) + c * matrixLinearDef_900 S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [convex_measure_eq_zero_lem_686, matrix_linear_eq_lem_11300 S ⊥, matrix_linear_eq_lem_11300 (S ⊓ U.pow ι) ⊥, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  have hP : convexMeasureDef_772 ι ((FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 c) = (convexMeasureDef_772 ι (FilteredRingGrading.propIndicator U)).convex_measure_eq_lem_126 c := rfl
  have hV : val (cardDef_40 S ⊓ convexMeasureDef_322 ι U) = ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ CoreArithmeticNs170.Sub.pow ι U) / Fintype.card ι :=
    card_eq_lem_50 (S ⊓ CoreArithmeticNs170.Sub.pow ι U)
  rw [integrable_card_eq_lem, hP, FilteredRingGrading.convex_measure_eq_lem_5708, show convexMeasureDef_772 ι (FilteredRingGrading.propIndicator U) = FilteredRingGrading.propIndicator (convexMeasureDef_322 ι U)
    from FilteredRingGrading.convex_measure_eq_lem_568 _ _ _ _, FilteredRingGrading.convex_measure_eq_lem_1918, FilteredRingGrading.convex_measure_eq_lem_3758, hV, card_eq_lem_50]
  field_simp

theorem card_eq_lem_326 (x : M.F) : integralDef_28 x (⊤ : M.Sub ι) = Fintype.card ι * x.integrable_integral_eq_of_tendsto_lem := by
  rw [← FilteredRingGrading.convex_measure_eq_lem_2104, ← convex_measure_eq_zero_lem_620, integralDef_28, integralDef_28, ← integral_const_mul]
  congr 1 with a
  simp only [convexMeasureDef_420, top_inf_eq, card_eq_lem_550, ConvexMeasureNs826.card_eq_lem_38]; split_ifs <;> simp [mul_sub]

theorem convex_measure_eq_zero_lem_820 (x : M.F) : integralDef_28 x (⊥ : M.Sub ι) = 0 := by
  simp [integralDef_28, convexMeasureDef_420, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]

theorem convex_measure_prop_lem_380 {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {x : M.F} {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, matrixLinearDef_900 (M := M) (A ⊓ X.pow _) + matrixLinearDef_900 (M := M) (B ⊓ X.pow _) ≤
      matrixLinearDef_900 (M := M) (C ⊓ X.pow _) + matrixLinearDef_900 (M := M) (D ⊓ X.pow _)) (e : matrixLinearDef_900 A + matrixLinearDef_900 B = matrixLinearDef_900 C + matrixLinearDef_900 D) :
    integralDef_28 x A + integralDef_28 x B ≤ integralDef_28 x C + integralDef_28 x D := by
  have hI {ι : Type} [Fintype ι] (T : M.Sub ι) := integrable_le_lem_18 x T
  rw [integralDef_28, integralDef_28, integralDef_28, integralDef_28, ← integral_add (hI A) (hI B), ← integral_add (hI C) (hI D)]
  refine integral_mono ((hI A).add (hI B)) ((hI C).add (hI D)) fun a => ?_
  simp only [convexMeasureDef_420]; split_ifs <;> linarith [h (x.step a)]

theorem convex_measure_le_lem_690 (x : M.F) (A B : M.Sub ι) :
    integralDef_28 x A + integralDef_28 x B ≤ integralDef_28 x (A ⊔ B) + integralDef_28 x (A ⊓ B) := by
  refine convex_measure_prop_lem_380 (fun X => ?_) (by rw [ConvexMeasureNs826.convex_measure_eq_lem_6674])
  have h1 := ConvexMeasureNs826.convex_measure_eq_lem_6674 (A ⊓ CoreArithmeticNs170.Sub.pow ι X) (B ⊓ CoreArithmeticNs170.Sub.pow ι X)
  rw [inf_inf_inf_comm, inf_idem] at h1
  linarith [ConvexMeasureNs826.core_arithmetic_le_lem_1328 (sup_le (inf_le_inf_right (CoreArithmeticNs170.Sub.pow ι X) (le_sup_left (b := B)))
    (inf_le_inf_right (CoreArithmeticNs170.Sub.pow ι X) (le_sup_right (a := A))))]

theorem convex_measure_le_of_matrix_lem_22 (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    integralDef_28 x A ≤ integralDef_28 x (A ⊓ tensorLiouvilleDef_10 t ⊥ : M.Sub ι) + integralDef_28 x (A.map t : M.Sub κ) := by
  simpa [convex_measure_eq_zero_lem_820] using convex_measure_prop_lem_380 (x := x) (B := (⊥ : M.Sub ι))
    (fun X => by simpa [ConvexMeasureNs826.convex_measure_eq_zero_lem_754] using convex_measure_prop_of_matrix_lem_38 X t A)
    (by rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t A]; ring)

theorem convex_measure_le_of_matrix_lem_6 (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) :
    integralDef_28 x (⊤ : M.Sub ι) + integralDef_28 x (B ⊓ map t ⊤ : M.Sub κ) ≤
      integralDef_28 x (B.tensorLiouvilleDef_10 t : M.Sub ι) + integralDef_28 x (map t ⊤ : M.Sub κ) :=
  convex_measure_prop_lem_380 (fun X => convex_measure_prop_of_matrix_lem_30 X t B) (core_arithmetic_eq_of_matrix_lem_142 t B)

theorem convex_measure_eq_zero_lem_848 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.integrable_integral_eq_of_tendsto_lem = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), ConvexMeasureNs104 𝒰 ι S → integralDef_28 x S ≤ 0)
    (gen : ∀ U ∈ 𝒰, integralDef_28 x U = 0) {S : M.Sub ι} (hS : ConvexMeasureNs104 𝒰 ι S) : integralDef_28 x S = 0 := by
  induction hS with
  | gen hU => exact gen _ hU
  | bot ι => exact convex_measure_eq_zero_lem_820 x
  | @inf ι _ A B hA hB h_step_hyp_39254 h_step_hyp_59888 | @sup ι _ A B hA hB h_step_hyp_39254 h_step_hyp_59888 =>
    linarith [convex_measure_le_lem_690 x A B, le _ _ (hA.sup hB), le _ _ (hA.inf hB)]
  | @map ι κ _ _ t A hA h_step_hyp_39254 =>
    linarith [convex_measure_le_of_matrix_lem_22 x t A, le _ _ (CoreArithmeticNs170.ConvexMeasureNs104.map t hA),
      le _ _ (hA.inf (CoreArithmeticNs170.ConvexMeasureNs104.comap t (CoreArithmeticNs170.ConvexMeasureNs104.bot _)))]
  | @comap ι κ _ _ t B hB h_step_hyp_59888 =>
    have htop := card_eq_lem_326 (ι := ι) x
    have hT : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 κ (CoreArithmeticNs170.Sub.map t ⊤) := CoreArithmeticNs170.ConvexMeasureNs104.map t (CoreArithmeticNs170.ConvexMeasureNs104.top ι)
    rw [hm, mul_zero] at htop
    linarith [convex_measure_le_of_matrix_lem_6 x t B, convex_measure_le_lem_690 x B (CoreArithmeticNs170.Sub.map t ⊤),
      le _ _ hT, le _ _ (hB.sup hT), le _ _ (CoreArithmeticNs170.ConvexMeasureNs104.comap t hB)]

private theorem convex_measure_eq_zero_lem_716 {𝒰 : Set (M.Sub Unit)} {x : M.F}
    (h : ∀ S, ConvexMeasureNs104 𝒰 Unit S → integralDef_28 x S = 0) {T : M.Sub Unit} (hT : T ∈ M.ConvexMeasureGenNs 𝒰 Unit) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) x = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have hp : 0 < |tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) x| := abs_pos.2 coeff_ne_zero_of_val_lem
  have hn : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  obtain ⟨B, hB, hd⟩ := hT ((|tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) x| / (norm_integral_eq_of_measurable_lem x + 1)) ^ 2) (by positivity)
  have h1 := FilteredRingGrading.abs_le_lem_810 T B x
  rw [← convex_measure_eq_zero_lem_620 x B, h B hB, sub_zero] at h1
  have hs : √(ConvexMeasureNs2062.convexMeasureDef_34 T B) < |tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) x| / (norm_integral_eq_of_measurable_lem x + 1) :=
    (Real.sqrt_lt' (by positivity)).2 hd
  have h2 : norm_integral_eq_of_measurable_lem x * (|tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) x| / (norm_integral_eq_of_measurable_lem x + 1)) < |tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) x| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs.le hn]

theorem convex_measure_eq_zero_lem_718 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.integrable_integral_eq_of_tendsto_lem = 0)
    (h : ∀ S, ConvexMeasureNs104 𝒰 Unit S → integralDef_28 x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.ConvexMeasureGenNs 𝒰 Unit) :
    tensorLiouvilleDef_126 x y = 0 := by
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, FilteredRingGrading.integrable_integral_le_lem_6 y x]
  simp [convex_measure_eq_zero_lem_716 h (hy _), hm]

end PlacedTensorLiouville.MatrixLinearNs370
