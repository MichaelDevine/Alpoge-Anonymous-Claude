module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleGenConvexMeasureGen

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs826 CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem card_eq_lem_550 (X : M.Sub Unit) : matrixLinearDef_900 (M := M) (X.pow ι) = Fintype.card ι * matrixLinearDef_900 X := by
  rw [matrixLinearDef_900, ← matrix_linear_eq_zero_lem_454 (ι := ι), M.card_eq_lem_648, ENNReal.toReal_mul, ENNReal.toReal_natCast, matrixLinearDef_900]

theorem convex_measure_prop_of_matrix_lem_38 (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) (A ⊓ X.pow ι) ≤ matrixLinearDef_900 (M := M) (A ⊓ tensorLiouvilleDef_10 t ⊥ ⊓ X.pow ι) + matrixLinearDef_900 (M := M) (A.map t ⊓ X.pow κ) := by
  have h : matrixLinearDef_900 (M := M) ((A ⊓ X.pow ι).map t) ≤ matrixLinearDef_900 (M := M) (A.map t ⊓ X.pow κ) :=
    core_arithmetic_le_lem_1328 ((matrix_le_lem t _ _).trans (inf_le_inf_left _ (sum_le_of_matrix_lem_28 t X)))
  rw [convex_measure_eq_of_matrix_lem_64 t, inf_right_comm]
  linarith

theorem core_arithmetic_eq_of_matrix_lem_142 (t : Matrix κ ι R) (B : M.Sub κ) :
    matrixLinearDef_900 (M := M) (⊤ : M.Sub ι) + matrixLinearDef_900 (M := M) (B ⊓ map t ⊤) = matrixLinearDef_900 (M := M) (B.tensorLiouvilleDef_10 t) + matrixLinearDef_900 (M := M) (map t ⊤) := by
  rw [convex_measure_eq_of_matrix_lem_64 t (B.tensorLiouvilleDef_10 t), convex_measure_eq_of_matrix_lem_64 t ⊤, matrix_linear_eq_lem_28, ← matrix_eq_lem_32, inf_bot_eq, top_inf_eq, inf_comm B]
  ring

theorem convex_measure_prop_of_matrix_lem_30 (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    matrixLinearDef_900 (M := M) (⊤ ⊓ X.pow ι) + matrixLinearDef_900 (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      matrixLinearDef_900 (M := M) (B.tensorLiouvilleDef_10 t ⊓ X.pow ι) + matrixLinearDef_900 (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have le : (X.pow ι).map t ≤ map t ⊤ ⊓ X.pow κ := le_inf (matrix_le_lem_6 t le_top) (sum_le_of_matrix_lem_28 t X)
  have h₁ := ConvexMeasureNs2062.core_arithmetic_le_lem_1416 (L := M.Sub κ) B le
  have h₂ := convex_measure_eq_of_matrix_lem_64 (M := M) t (X.pow ι)
  have h₃ := convex_measure_eq_of_matrix_lem_64 (M := M) t (X.pow ι ⊓ B.tensorLiouvilleDef_10 t)
  rw [submodule_matrix_eq_lem_14, inf_assoc, ← matrix_eq_lem_32, inf_bot_eq, inf_comm _ B] at h₃
  simp only [convex_measure_eq_lem_1920] at h₁
  rw [top_inf_eq, inf_assoc, inf_comm (B.tensorLiouvilleDef_10 t)]
  linarith

def convexMeasureDef_420 (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  matrixLinearDef_900 (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then matrixLinearDef_900 S else 0
def integralDef_28 (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, convexMeasureDef_420 x S a

theorem convex_measure_eq_zero_lem_620 (x : M.F) (S : M.Sub Unit) : integralDef_28 x S = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) x := by
  simp only [integralDef_28, convexMeasureDef_420, matrix_mem_lem_262, FilteredRingGrading.integral_le_lem_134, convex_measure_eq_lem_1920]

theorem card_ne_zero_lem_56 [IsEmpty ι] (x : M.F) (S : M.Sub ι) : convexMeasureDef_420 x S = 0 := by
  funext a
  simp [convexMeasureDef_420, matrix_linear_eq_lem_11300 S ⊥, convex_measure_eq_zero_lem_754]

section Power
variable (M ι) [Nonempty ι]
theorem card_ne_zero_lem_20 : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp
abbrev ConvexMeasureStruct40 : Type := (M.mvpolyPolyDegDef _ (card_ne_zero_lem_20 ι)).Sub ι
variable {M ι}
def cardDef_40 (S : M.Sub ι) : ConvexMeasureStruct40 M ι := S
theorem card_eq_lem_50 (S : M.Sub ι) : val (cardDef_40 S) = matrixLinearDef_900 S / Fintype.card ι := by
  change ((((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) * M.rel S ⊥).toReal = _
  rw [ENNReal.toReal_mul, matrixLinearDef_900, div_eq_inv_mul]
  simp
variable (ι)
def convexMeasureDef_322 : M.Sub Unit →o ConvexMeasureStruct40 M ι := ⟨fun U => U.pow ι, fun _ _ h => matrix_linear_le_lem_1692 h⟩
theorem card_ne_zero_lem_8 (U : M.Sub Unit) : val (convexMeasureDef_322 ι U) = val U := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  rw [convex_measure_eq_lem_1920 U, ← mul_div_cancel_left₀ (matrixLinearDef_900 U) this, ← card_eq_lem_550, ← card_eq_lem_50]
  rfl
theorem convex_measure_eq_lem_680 : convexMeasureDef_322 ι (⊤ : M.Sub Unit) = ⊤ := matrix_linear_le_lem_1510
def convexMeasureDef_772 (x : M.F) : FilteredRingGrading (ConvexMeasureStruct40 M ι) := FilteredRingGrading.convex_measure_prop_lem_10 (convexMeasureDef_322 ι) (card_ne_zero_lem_8 ι) (convex_measure_eq_lem_680 ι) x
theorem convex_measure_eq_lem_4754 (x y : M.F) : dist (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι y) = dist x y :=
  FilteredRingGrading.convex_measure_eq_lem_2182 _ _ _ (fun U V => submodule_eq_lem_288 U V) x y
theorem convex_measure_eq_lem_6954 (x : M.F) : norm_integral_eq_of_measurable_lem (convexMeasureDef_772 ι x) = norm_integral_eq_of_measurable_lem x := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ x x).2
theorem convex_measure_eq_lem_6242 (x y : M.F) : convexMeasureDef_772 ι (x ⊞₂ y) = convexMeasureDef_772 ι x ⊞₂ convexMeasureDef_772 ι y :=
  FilteredRingGrading.convex_measure_eq_lem_5756 _ _ _ x y (by
    rw [tensorLiouvilleDef_126, tensorLiouvilleDef_126, ← convex_measure_eq_lem_6954 ι x, ← convex_measure_eq_lem_6954 ι y, ← convex_measure_eq_lem_4754 ι x y]; rfl)
variable {ι}
theorem card_le_lem_424 (x : M.F) (S : M.Sub ι) (a : ℝ) : convexMeasureDef_420 x S a = Fintype.card ι *
    (val (cardDef_40 S ⊓ (convexMeasureDef_772 ι x).step a) - if a ≤ 0 then val (cardDef_40 S) else 0) := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have e : val (cardDef_40 S ⊓ (convexMeasureDef_772 ι x).step a) = matrixLinearDef_900 (M := M) (S ⊓ (x.step a).pow ι) / Fintype.card ι :=
    card_eq_lem_50 (M := M) (S ⊓ (x.step a).pow ι)
  rw [e, card_eq_lem_50, convexMeasureDef_420, mul_sub, mul_ite, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this, mul_zero]
theorem integrable_card_eq_lem (x : M.F) (S : M.Sub ι) : integralDef_28 x S = Fintype.card ι * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (cardDef_40 S)) (convexMeasureDef_772 ι x) := by
  simp only [integralDef_28, card_le_lem_424, integral_const_mul, FilteredRingGrading.integral_le_lem_134]
end Power

theorem integrable_le_lem_18 (x : M.F) (S : M.Sub ι) : Integrable (convexMeasureDef_420 x S) := by
  cases isEmpty_or_nonempty ι
  · rw [card_ne_zero_lem_56]; exact integrable_zero _ _ _
  · exact funext (card_le_lem_424 x S) ▸ (FilteredRingGrading.integrable_le_lem_4 _ _).const_mul _

theorem convex_measure_exists_lem_382 (x y : M.F) (S : M.Sub ι) : integralDef_28 x S + integralDef_28 y S ≤ integralDef_28 (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [integralDef_28, card_ne_zero_lem_56]
  · rw [integrable_card_eq_lem, integrable_card_eq_lem, integrable_card_eq_lem, convex_measure_eq_lem_6242, ← mul_add]
    exact mul_le_mul_of_nonneg_left (convex_measure_le_lem_3684 _ _ _) (Nat.cast_nonneg _)

theorem card_le_lem_926 (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, integralDef_28 x S ≤ C * norm_integral_eq_of_measurable_lem x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x => by simp [integralDef_28, card_ne_zero_lem_56]⟩
  · refine ⟨Fintype.card ι * norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator (cardDef_40 S)), mul_nonneg (Nat.cast_nonneg _) (convex_measure_eq_zero_lem_728 _),
      fun x => ?_⟩
    rw [integrable_card_eq_lem, mul_assoc, ← convex_measure_eq_lem_6954 ι x]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_le_lem_606 _ _)) (Nat.cast_nonneg _)

theorem convex_measure_eq_lem_7446 (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    integralDef_28 ((FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 c) S = matrixLinearDef_900 (M := M) (S ⊓ U.pow ι) + c * matrixLinearDef_900 S := by
  cases isEmpty_or_nonempty ι
  · simp [integralDef_28, card_ne_zero_lem_56, matrix_linear_eq_lem_11300 S ⊥, convex_measure_eq_zero_lem_754]
  · have : (Fintype.card ι : ℝ) ≠ 0 := by simp
    have e : convexMeasureDef_772 ι ((FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 c) = (FilteredRingGrading.propIndicator (convexMeasureDef_322 ι U)).convex_measure_eq_lem_126 c := by
      rw [← FilteredRingGrading.convex_measure_eq_lem_568 _ (card_ne_zero_lem_8 ι)  (convex_measure_eq_lem_680 ι)]; rfl
    have e' : val (cardDef_40 S ⊓ convexMeasureDef_322 ι U) = matrixLinearDef_900 (M := M) (S ⊓ U.pow ι) / Fintype.card ι :=
      card_eq_lem_50 (M := M) (S ⊓ U.pow ι)
    rw [integrable_card_eq_lem, e, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_lem_1918, FilteredRingGrading.convex_measure_eq_lem_3758, e', card_eq_lem_50]
    field_simp

theorem card_eq_lem_326 (x : M.F) : integralDef_28 x (⊤ : M.Sub ι) = Fintype.card ι * x.integrable_integral_eq_of_tendsto_lem := by
  have e : ∀ a, convexMeasureDef_420 x (⊤ : M.Sub ι) a = Fintype.card ι * convexMeasureDef_420 x (⊤ : M.Sub Unit) a := fun a => by
    simp only [convexMeasureDef_420, top_inf_eq, card_eq_lem_550, card_eq_lem_38, Fintype.card_unit]
    split_ifs <;> ring
  rw [integralDef_28, funext e, integral_const_mul, ← integralDef_28, convex_measure_eq_zero_lem_620, FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul]

theorem convex_measure_eq_zero_lem_820 (x : M.F) : integralDef_28 x (⊥ : M.Sub ι) = 0 := by simp [integralDef_28, convexMeasureDef_420, convex_measure_eq_zero_lem_754]

theorem convex_measure_prop_lem_380 {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {x : M.F}
    {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, matrixLinearDef_900 (M := M) (A ⊓ X.pow _) + matrixLinearDef_900 (M := M) (B ⊓ X.pow _) ≤
      matrixLinearDef_900 (M := M) (C ⊓ X.pow _) + matrixLinearDef_900 (M := M) (D ⊓ X.pow _)) (e : matrixLinearDef_900 A + matrixLinearDef_900 B = matrixLinearDef_900 C + matrixLinearDef_900 D) :
    integralDef_28 x A + integralDef_28 x B ≤ integralDef_28 x C + integralDef_28 x D := by
  rw [integralDef_28, integralDef_28, integralDef_28, integralDef_28, ← integral_add (integrable_le_lem_18 _ _) (integrable_le_lem_18 _ _),
    ← integral_add (integrable_le_lem_18 _ _) (integrable_le_lem_18 _ _)]
  refine integral_mono ((integrable_le_lem_18 _ _).add (integrable_le_lem_18 _ _))
    ((integrable_le_lem_18 _ _).add (integrable_le_lem_18 _ _)) fun a => ?_
  have := h (x.step a)
  simp only [convexMeasureDef_420]
  split_ifs <;> linarith

theorem convex_measure_le_lem_690 (x : M.F) (A B : M.Sub ι) : integralDef_28 x A + integralDef_28 x B ≤ integralDef_28 x (A ⊔ B) + integralDef_28 x (A ⊓ B) :=
  convex_measure_prop_lem_380 (fun X => by
    simpa only [inf_comm (X.pow ι), convex_measure_eq_lem_1920] using ConvexMeasureNs2062.core_arithmetic_le_lem_6748 (L := M.Sub ι) (X.pow ι) A B)
    (convex_measure_eq_lem_6674 A B).symm

theorem convex_measure_le_of_matrix_lem_22 (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    integralDef_28 x A ≤ integralDef_28 x (A ⊓ tensorLiouvilleDef_10 t ⊥ : M.Sub ι) + integralDef_28 x (A.map t : M.Sub κ) := by
  have := convex_measure_prop_lem_380 (x := x) (A := A) (B := (⊥ : M.Sub ι)) (C := A ⊓ tensorLiouvilleDef_10 t ⊥) (D := A.map t)
    (fun X => by simpa [convex_measure_eq_zero_lem_754] using convex_measure_prop_of_matrix_lem_38 X t A) (by rw [convex_measure_eq_zero_lem_754, convex_measure_eq_of_matrix_lem_64 t A]; ring)
  rwa [convex_measure_eq_zero_lem_820, add_zero] at this

theorem convex_measure_le_of_matrix_lem_6 (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) : integralDef_28 x (⊤ : M.Sub ι) + integralDef_28 x (B ⊓ map t ⊤ : M.Sub κ) ≤
    integralDef_28 x (B.tensorLiouvilleDef_10 t : M.Sub ι) + integralDef_28 x (map t ⊤ : M.Sub κ) :=
  convex_measure_prop_lem_380 (fun X => convex_measure_prop_of_matrix_lem_30 X t B) (core_arithmetic_eq_of_matrix_lem_142 t B)

theorem convex_measure_eq_zero_lem_848 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.integrable_integral_eq_of_tendsto_lem = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), ConvexMeasureNs104 𝒰 ι S → integralDef_28 x S ≤ 0) (gen : ∀ U ∈ 𝒰, integralDef_28 x U = 0)
    {S : M.Sub ι} (hS : ConvexMeasureNs104 𝒰 ι S) : integralDef_28 x S = 0 := by
  have top : ∀ (ι : Type) [Fintype ι], integralDef_28 x (⊤ : M.Sub ι) = 0 := fun ι _ => by rw [card_eq_lem_326, hm, mul_zero]
  have polynomial_rings_ne_zero_of_matrix_abs_lem : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), ConvexMeasureNs104 𝒰 ι A → ConvexMeasureNs104 𝒰 ι B → integralDef_28 x A = 0 → integralDef_28 x B = 0 →
      integralDef_28 x (A ⊔ B) = 0 ∧ integralDef_28 x (A ⊓ B) = 0 := fun ι _ A B a b ha hb => by
    have h₁ := convex_measure_le_lem_690 x A B
    have h₂ := le _ _ (a.sup b)
    have h₃ := le _ _ (a.inf b)
    constructor <;> linarith
  have IsAbsExistsPred156 : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), ConvexMeasureNs104 𝒰 ι A → integralDef_28 x A = 0 →
      integralDef_28 x (A.map t : M.Sub κ) = 0 := fun ι κ _ _ t A a ha => by
    have h₁ := convex_measure_le_of_matrix_lem_22 x t A
    have h₂ := le _ _ (a.inf ((ConvexMeasureNs104.bot κ).comap t))
    have h₃ := le _ _ (a.map t)
    linarith
  induction hS with
  | gen h => exact gen _ h
  | bot => exact convex_measure_eq_zero_lem_820 x
  | inf a b ha hb => exact (polynomial_rings_ne_zero_of_matrix_abs_lem _ _ _ a b ha hb).2
  | sup a b ha hb => exact (polynomial_rings_ne_zero_of_matrix_abs_lem _ _ _ a b ha hb).1
  | map t a ha => exact IsAbsExistsPred156 _ _ t _ a ha
  | @comap ι κ _ _ t B b hb =>
    have h₀ := IsAbsExistsPred156 _ _ t ⊤ (.top ι) (top ι)
    have h₁ := convex_measure_le_of_matrix_lem_6 x t B
    have h₂ := (polynomial_rings_ne_zero_of_matrix_abs_lem _ _ _ b ((ConvexMeasureNs104.top ι).map t) hb h₀).2
    have h₃ := le _ _ (b.comap t)
    have h₄ := top ι
    linarith

theorem convex_measure_eq_zero_lem_718 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.integrable_integral_eq_of_tendsto_lem = 0)
    (h : ∀ S, ConvexMeasureNs104 𝒰 Unit S → integralDef_28 x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.ConvexMeasureGenNs 𝒰 Unit) : tensorLiouvilleDef_126 x y = 0 := by
  have step : ∀ a, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (y.step a)) x = 0 := fun a => by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hn : 0 < norm_integral_eq_of_measurable_lem x + 1 := by linarith [convex_measure_eq_zero_lem_728 x]
    obtain ⟨S, hS, sum_ne_zero_of_abs_lem⟩ := hy a ((ε / (norm_integral_eq_of_measurable_lem x + 1)) ^ 2) (by positivity)
    have h₁ := abs_le_lem_896 x (FilteredRingGrading.propIndicator (y.step a)) (FilteredRingGrading.propIndicator S)
    rw [convex_measure_eq_lem_500 x (FilteredRingGrading.propIndicator S), ← convex_measure_eq_zero_lem_620, h S hS, sub_zero, convex_measure_eq_lem_500] at h₁
    rw [← FilteredRingGrading.tendsto_lt_lem_4] at sum_ne_zero_of_abs_lem
    have h₂ := (lt_div_iff₀ hn).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) sum_ne_zero_of_abs_lem)
    nlinarith [dist_nonneg (x := FilteredRingGrading.propIndicator (y.step a)) (y := FilteredRingGrading.propIndicator S)]
  simp [convex_measure_eq_lem_500 x, FilteredRingGrading.integrable_integral_le_lem_6 y, step, hm]

end PlacedTensorLiouville.MatrixLinearNs370
