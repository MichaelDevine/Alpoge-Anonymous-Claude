module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEqPart2
import Proofs.ConvexMeasure.CoreArithmeticNs3408MatrixLinearEq

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs398
variable {A B C : Type}

structure ConvexMeasureNs1128 (pos : A → EuclideanPlaneR2) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, coreArithmeticDef_940 θ (pos a) ≤ coreArithmeticDef_940 θ (pos (s θ))
  measurable_exp_eq_of_cont_lem_2 : ∀ a, MeasurableSet {θ | s θ = a}

theorem convex_measure_exists_lem_114 (pos : A → EuclideanPlaneR2) {T : Set A} (hT : T.Finite) (coeff_ne_zero_of_val_lem : T.Nonempty) :
    ∃ s, ConvexMeasureNs1128 pos T s := by
  classical
  have key (S : Finset A) (hS : S.Nonempty) : ∃ s, ConvexMeasureNs1128 pos (S : Set A) s := by
    refine hS.cons_induction
      (fun a => ⟨fun _ => a, fun _ => by simp, by simp, fun _ => .const _⟩) ?_
    rintro a S ha - ⟨s, hs⟩
    set P : Set ℝ := {θ | ∀ b ∈ S, coreArithmeticDef_940 θ (pos b) ≤ coreArithmeticDef_940 θ (pos a)} with h_step_hyp_50862
    have hP : MeasurableSet P := by
      simp only [h_step_hyp_50862, Set.setOf_forall]
      exact S.measurableSet_biInter fun b _ => (isClosed_le (CoreArithmeticNs3408.cont_eq_lem_104 _)
        (CoreArithmeticNs3408.cont_eq_lem_104 _)).measurableSet
    refine ⟨fun θ => if θ ∈ P then a else s θ, fun θ => ?_, fun θ b hb => ?_, fun c => ?_⟩
    · split_ifs <;> simp [Finset.mem_coe.1 (hs.mem θ)]
    · obtain rfl | hb := Finset.mem_cons.1 hb <;> split_ifs with hθ
      · exact le_rfl
      · simp only [h_step_hyp_50862, Set.mem_ofPred_eq, not_forall, not_le] at hθ
        obtain ⟨c, hc, hlt⟩ := hθ
        exact hlt.le.trans (hs.max θ c hc)
      · exact hθ b hb
      · exact hs.max θ b hb
    · simp only [ite_eq_iff]
      exact (hP.inter (.const _)).union (hP.compl.inter (hs.measurable_exp_eq_of_cont_lem_2 c))
  simpa using key hT.toFinset (by simpa using coeff_ne_zero_of_val_lem)

theorem ConvexMeasureNs1128.convex_measure_eq_lem_82 {pos : A → EuclideanPlaneR2} {T : Set A} {s : ℝ → A} (h : ConvexMeasureNs1128 pos T s)
    (hT : T.Finite) (θ : ℝ) :
    coreArithmeticDef_100 (pos '' T) θ = coreArithmeticDef_940 θ (pos (s θ)) :=
  le_antisymm (CoreArithmeticNs3408.tensor_liouville_le_lem_72 ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩
      fun _ ⟨a, ha, e⟩ => e ▸ h.max θ a ha)
    (CoreArithmeticNs3408.tensor_liouville_le_lem_12 (hT.image pos).isBounded (Set.mem_image_of_mem pos (h.mem θ)) θ)

variable (node : A → B) (pos : A → EuclideanPlaneR2) (val_fld_1856 : A → Option C) (val_fld_816 : C → B)

def absDef_478 (i : C) : Set A := {a | node a = val_fld_816 i ∧ val_fld_1856 a ≠ some i}

def Pair : Type := {j : C × A × A // val_fld_1856 j.2.1 = some j.1 ∧ j.2.2 ∈ absDef_478 node val_fld_1856 val_fld_816 j.1}

variable {node val_fld_1856 val_fld_816}

namespace Pair
variable (j : Pair node val_fld_1856 val_fld_816)

def convexMeasureDef_660 : C := j.1.1
def convexMeasureDef_372 : A := j.1.2.1
def convexMeasureDef_152 : A := j.1.2.2

theorem convex_measure_mem_lem_384 : val_fld_1856 j.convexMeasureDef_372 = some j.convexMeasureDef_660 := j.2.1
theorem convex_measure_mem_lem_438 : j.convexMeasureDef_152 ∈ absDef_478 node val_fld_1856 val_fld_816 j.convexMeasureDef_660 := j.2.2

theorem convex_measure_eq_of_measurable_lem [Finite A] [Finite C] : Finite (Pair node val_fld_1856 val_fld_816) := by
  unfold Pair; infer_instance

variable (k : B → ℝ → A) (x : C → ℝ → A)

def absDef_382 : Set ℝ := {θ | k (node j.convexMeasureDef_372) θ = j.convexMeasureDef_372 ∧ x j.convexMeasureDef_660 θ = j.convexMeasureDef_152}

def convexMeasureDef_24 : ℝ → ℝ := (j.absDef_382 k x).indicator fun θ => coreArithmeticDef_940 θ (pos j.convexMeasureDef_372) - coreArithmeticDef_940 θ (pos j.convexMeasureDef_152)

def mvpolyPolyIdealDef : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.convexMeasureDef_24 pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure ConvexMeasureNs1814 (node : A → B) (pos : A → EuclideanPlaneR2) (val_fld_1856 : A → Option C) (val_fld_816 : C → B)
    (k : B → ℝ → A) (x : C → ℝ → A) : Prop where
  prop_fld_188 : ∀ a i, val_fld_1856 a = some i → node a = val_fld_816 i
  top : ∀ b, ConvexMeasureNs1128 pos {a | node a = b} (k b)
  out : ∀ i, ConvexMeasureNs1128 pos (absDef_478 node val_fld_1856 val_fld_816 i) (x i)

namespace ConvexMeasureNs1814
variable (h : ConvexMeasureNs1814 node pos val_fld_1856 val_fld_816 k x)
include h

theorem convex_measure_le_lem_1736 (j : Pair node val_fld_1856 val_fld_816) : node j.convexMeasureDef_372 = val_fld_816 j.convexMeasureDef_660 :=
  h.prop_fld_188 _ _ j.convex_measure_mem_lem_384

theorem integrable_prop_lem_2 (j : Pair node val_fld_1856 val_fld_816) :
    IntervalIntegrable (j.convexMeasureDef_24 pos k x) volume 0 (2 * Real.pi) :=
  intervalIntegrable_iff.2 <| (intervalIntegrable_iff.1 <|
    ((CoreArithmeticNs3408.cont_eq_lem_104 _).sub (CoreArithmeticNs3408.cont_eq_lem_104 _)
      ).intervalIntegrable _ _).indicator (((h.top _).measurable_exp_eq_of_cont_lem_2 _).inter ((h.out _).measurable_exp_eq_of_cont_lem_2 _))

theorem witt_subspace_le_lem (j : Pair node val_fld_1856 val_fld_816) : 0 ≤ j.mvpolyPolyIdealDef pos k x := by
  unfold Pair.mvpolyPolyIdealDef Pair.convexMeasureDef_24
  refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
    Set.indicator_nonneg (fun θ hθ => ?_) θ) zero_le_two
  obtain ⟨h1, -⟩ := hθ
  have := (h.top _).max θ j.convexMeasureDef_152 (j.convex_measure_mem_lem_438.1.trans (h.convex_measure_le_lem_1736 j).symm)
  rw [h1] at this
  exact sub_nonneg.2 this

def convexMeasureDef_482 {b : B} {θ : ℝ} {i : C} (hi : val_fld_1856 (k b θ) = some i) : Pair node val_fld_1856 val_fld_816 :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem convex_measure_eq_lem_6602 {b : B} {θ : ℝ} {i : C} (hi : val_fld_1856 (k b θ) = some i) :
    (h.convexMeasureDef_482 hi).convexMeasureDef_24 pos k x θ = coreArithmeticDef_940 θ (pos (k b θ)) - coreArithmeticDef_940 θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  unfold Pair.convexMeasureDef_24
  rw [Set.indicator_of_mem]
  · rfl
  · exact ⟨show k (node (k b θ)) θ = k b θ by rw [hb], rfl⟩

theorem convex_measure_eq_zero_lem_8 {b : B} {θ : ℝ} {j : Pair node val_fld_1856 val_fld_816} (hb : node j.convexMeasureDef_372 = b)
    (hj : ∀ hi : val_fld_1856 (k b θ) = some j.convexMeasureDef_660, j ≠ h.convexMeasureDef_482 hi) : j.convexMeasureDef_24 pos k x θ = 0 := by
  unfold Pair.convexMeasureDef_24
  refine Set.indicator_of_notMem (fun hm => ?_) _
  obtain ⟨h1, h2⟩ := hm
  rw [hb] at h1
  exact hj (by rw [h1]; exact j.convex_measure_mem_lem_384) (Subtype.ext (Prod.ext rfl (Prod.ext h1.symm h2.symm)))

variable [Finite A] [Fintype (Pair node val_fld_1856 val_fld_816)]

private theorem abs_eq_of_sum_lem_6 [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node val_fld_1856 val_fld_816 with j.convexMeasureDef_660 = i, j.convexMeasureDef_24 pos k x θ =
      coreArithmeticDef_100 (pos '' {a | node a = val_fld_816 i}) θ - coreArithmeticDef_100 (pos '' absDef_478 node val_fld_1856 val_fld_816 i) θ := by
  rw [(h.top (val_fld_816 i)).convex_measure_eq_lem_82 (Set.toFinite _), (h.out i).convex_measure_eq_lem_82 (Set.toFinite _)]
  by_cases hi : val_fld_1856 (k (val_fld_816 i) θ) = some i
  · rw [Finset.sum_eq_single_of_mem (s := univ.filter fun j : Pair node val_fld_1856 val_fld_816 => j.convexMeasureDef_660 = i)
      (h.convexMeasureDef_482 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) fun j hj coeff_ne_zero_of_val_lem => ?_]
    · exact h.convex_measure_eq_lem_6602 hi
    · have hc : j.convexMeasureDef_660 = i := (Finset.mem_filter.1 hj).2
      exact h.convex_measure_eq_zero_lem_8 (hc ▸ h.convex_measure_le_lem_1736 j) fun hi' e =>
        coeff_ne_zero_of_val_lem (e.trans (Subtype.ext (by simp [convexMeasureDef_482, hc])))
  · rw [Finset.sum_eq_zero fun j hj => ?_, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ (And.intro ((h.top _).mem θ) hi))
        ((h.top _).max θ _ ((h.out i).mem θ).1)
    · have hc : j.convexMeasureDef_660 = i := (Finset.mem_filter.1 hj).2
      exact h.convex_measure_eq_zero_lem_8 (hc ▸ h.convex_measure_le_lem_1736 j) fun hi' => absurd (hc ▸ hi') hi

theorem sum_mem_lem_1722 [DecidableEq C] (i : C) :
    ∑ j : Pair node val_fld_1856 val_fld_816 with j.convexMeasureDef_660 = i, j.mvpolyPolyIdealDef pos k x =
    integralDef_36 (pos '' {a | node a = val_fld_816 i}) - integralDef_36 (pos '' absDef_478 node val_fld_1856 val_fld_816 i) := by
  have hI : ∀ K : Set EuclideanPlaneR2, IsBounded K → IntervalIntegrable (coreArithmeticDef_100 K) volume 0 (2 * Real.pi) :=
    fun K hK => (cont_abs_eq_lem_2 hK).intervalIntegrable _ _
  unfold Pair.mvpolyPolyIdealDef integralDef_36
  rw [← Finset.sum_div, ← sub_div, ← intervalIntegral.integral_finsetSum
      fun j _ => h.integrable_prop_lem_2 j, ← intervalIntegral.integral_sub
      (hI _ ((Set.toFinite _).image _).isBounded) (hI _ ((Set.toFinite _).image _).isBounded)]
  exact congrArg (· / 2) (intervalIntegral.integral_congr fun θ _ => h.abs_eq_of_sum_lem_6 i θ)

abbrev IsAbsSumLePred12 (pos : A → EuclideanPlaneR2) (t : Pair node val_fld_1856 val_fld_816 → ℝ) (b : B) : Set EuclideanPlaneR2 :=
  pos '' {a | node a = b ∧ val_fld_1856 a = none} ∪
    (fun j => AffineMap.lineMap (pos j.convexMeasureDef_372) (pos j.convexMeasureDef_152) (t j)) ''
      {j : Pair node val_fld_1856 val_fld_816 | node j.convexMeasureDef_372 = b}

omit h in
private theorem convex_measure_prop_lem_634 (t : Pair node val_fld_1856 val_fld_816 → ℝ) (b : B) :
    IsBounded (IsAbsSumLePred12 pos t b) :=
  (((Set.toFinite _).image _).union ((Set.toFinite _).image _)).isBounded

private theorem abs_sum_le_lem_244 [DecidableEq B] (t : Pair node val_fld_1856 val_fld_816 → ℝ) (b : B) (θ : ℝ) :
    coreArithmeticDef_100 (pos '' {a | node a = b}) θ - ∑ j with node (Pair.convexMeasureDef_372 j) = b, t j * Pair.convexMeasureDef_24 pos j k x θ ≤
      coreArithmeticDef_100 (IsAbsSumLePred12 pos t b) θ := by
  rw [(h.top b).convex_measure_eq_lem_82 (Set.toFinite _)]
  have abs_eq_lem_1206 : node (k b θ) = b := (h.top b).mem θ
  rcases hc : val_fld_1856 (k b θ) with _ | i
  · rw [Finset.sum_eq_zero fun j hj => ?_, sub_zero]
    · exact CoreArithmeticNs3408.tensor_liouville_le_lem_12 (convex_measure_prop_lem_634 t b)
        (Set.mem_union_left _ ⟨k b θ, ⟨abs_eq_lem_1206, hc⟩, rfl⟩) θ
    · rw [h.convex_measure_eq_zero_lem_8 (Finset.mem_filter.1 hj).2 fun hi => absurd (hc.symm.trans hi) (by simp),
        mul_zero]
  · rw [Finset.sum_eq_single_of_mem
      (s := univ.filter fun j : Pair node val_fld_1856 val_fld_816 => node j.convexMeasureDef_372 = b) (h.convexMeasureDef_482 hc)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, abs_eq_lem_1206⟩) fun j hj coeff_ne_zero_of_val_lem => ?_]
    · have hy := CoreArithmeticNs3408.tensor_liouville_le_lem_12 (convex_measure_prop_lem_634 (pos := pos) t b)
        (Set.mem_union_right _ ⟨h.convexMeasureDef_482 hc, abs_eq_lem_1206, rfl⟩) θ
      rw [h.convex_measure_eq_lem_6602 hc]
      simp only [Pair.convexMeasureDef_372, Pair.convexMeasureDef_152, convexMeasureDef_482, AffineMap.lineMap_apply_module,
        CoreArithmeticNs3408.tensor_liouville_eq_lem_776, CoreArithmeticNs3408.tensor_liouville_eq_zero_lem_38] at hy ⊢
      linarith
    · rw [h.convex_measure_eq_zero_lem_8 (Finset.mem_filter.1 hj).2 fun hi' e => coeff_ne_zero_of_val_lem (e.trans
        (Subtype.ext (by simp [convexMeasureDef_482, Option.some.inj (hi'.symm.trans hc)]))), mul_zero]

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 [DecidableEq B] (t : Pair node val_fld_1856 val_fld_816 → ℝ) (b : B) :
    integralDef_36 (pos '' {a | node a = b}) - ∑ j with node (Pair.convexMeasureDef_372 j) = b, t j * Pair.mvpolyPolyIdealDef pos j k x ≤
      integralDef_36 (IsAbsSumLePred12 pos t b) := by
  set s := univ.filter fun j : Pair node val_fld_1856 val_fld_816 => node j.convexMeasureDef_372 = b
  have hI : ∀ j ∈ s, IntervalIntegrable (fun θ => t j * Pair.convexMeasureDef_24 pos j k x θ) volume 0
      (2 * Real.pi) := fun j _ => (h.integrable_prop_lem_2 j).const_mul (t j)
  have hS := IntervalIntegrable.sum s hI
  rw [Finset.sum_fn] at hS
  have hK := (cont_abs_eq_lem_2 ((Set.toFinite {a | node a = b}).image pos).isBounded
    ).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have key := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hK.sub hS)
    ((cont_abs_eq_lem_2 (convex_measure_prop_lem_634 t b)).intervalIntegrable _ _)
    fun θ _ => h.abs_sum_le_lem_244 t b θ
  rw [intervalIntegral.integral_sub hK hS, intervalIntegral.integral_finsetSum hI] at key
  simp only [intervalIntegral.integral_const_mul] at key
  unfold integralDef_36 Pair.mvpolyPolyIdealDef
  simp only [← mul_div_assoc, ← Finset.sum_div]
  linarith

end ConvexMeasureNs1814

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs398
