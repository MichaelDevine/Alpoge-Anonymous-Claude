module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEq
import Proofs.ConvexMeasure.CoreArithmeticNs3408IntegralEq332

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
  let _ : MeasurableSpace A := ⊤
  lift T to Finset A using hT
  suffices h : ∃ s : ℝ → A, (∀ θ, s θ ∈ T) ∧ (∀ θ, ∀ a ∈ T, coreArithmeticDef_940 θ (pos a) ≤ coreArithmeticDef_940 θ (pos (s θ))) ∧
      Measurable s by
    obtain ⟨s, h1, h2, h3⟩ := h
    exact ⟨s, h1, h2, fun a => h3 (t := {a}) trivial⟩
  have hne' : T.Nonempty := coeff_ne_zero_of_val_lem
  clear coeff_ne_zero_of_val_lem
  induction hne' using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, by simp, by simp, measurable_const⟩
  | cons a T ha _ ih =>
    obtain ⟨s, hmem, hmax, hmeas⟩ := ih
    have h_closed_hyp_32 : MeasurableSet {θ | ∀ a' ∈ T, coreArithmeticDef_940 θ (pos a') ≤ coreArithmeticDef_940 θ (pos a)} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun a' => isClosed_iInter fun _ =>
        isClosed_le (CoreArithmeticNs3408.cont_eq_lem_104 _) (CoreArithmeticNs3408.cont_eq_lem_104 _)).measurableSet
    refine ⟨fun θ => if ∀ a' ∈ T, coreArithmeticDef_940 θ (pos a') ≤ coreArithmeticDef_940 θ (pos a) then a else s θ, fun θ => ?_,
      fun θ a' ha' => ?_, Measurable.ite h_closed_hyp_32 measurable_const hmeas⟩
    · beta_reduce
      split_ifs
      · exact mem_cons_self a T
      · exact mem_cons_of_mem (hmem θ)
    · beta_reduce
      split_ifs with hc
      · exact (mem_cons.1 ha').elim (fun h => h ▸ le_rfl) (hc a')
      · push Not at hc
        obtain ⟨a'', ha'', hlt⟩ := hc
        exact (mem_cons.1 ha').elim (fun h => h ▸ hlt.le.trans (hmax θ a'' ha'')) (hmax θ a')

theorem ConvexMeasureNs1128.convex_measure_eq_lem_82 {pos : A → EuclideanPlaneR2} {T : Set A} {s : ℝ → A} (h : ConvexMeasureNs1128 pos T s) (hT : T.Finite) (θ : ℝ) :
    coreArithmeticDef_100 (pos '' T) θ = coreArithmeticDef_940 θ (pos (s θ)) :=
  le_antisymm (CoreArithmeticNs3408.tensor_liouville_le_lem_72 ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩ (by rintro _ ⟨a, ha, rfl⟩; exact h.max θ a ha))
    (CoreArithmeticNs3408.tensor_liouville_le_lem_12 (hT.image pos).isBounded ⟨_, h.mem θ, rfl⟩ θ)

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

theorem ext' {j j' : Pair node val_fld_1856 val_fld_816} (hk : j.convexMeasureDef_372 = j'.convexMeasureDef_372) (hx : j.convexMeasureDef_660 = j'.convexMeasureDef_660 → j.convexMeasureDef_152 = j'.convexMeasureDef_152) : j = j' := by
  have hc : j.convexMeasureDef_660 = j'.convexMeasureDef_660 := Option.some.inj (j.convex_measure_mem_lem_384.symm.trans (hk ▸ j'.convex_measure_mem_lem_384))
  exact Subtype.ext (Prod.ext hc (Prod.ext hk (hx hc)))

theorem convex_measure_eq_of_measurable_lem [Finite A] [Finite C] : Finite (Pair node val_fld_1856 val_fld_816) := Subtype.finite

variable (k : B → ℝ → A) (x : C → ℝ → A)

def absDef_382 : Set ℝ := {θ | k (node j.convexMeasureDef_372) θ = j.convexMeasureDef_372 ∧ x j.convexMeasureDef_660 θ = j.convexMeasureDef_152}

def convexMeasureDef_24 : ℝ → ℝ := (j.absDef_382 k x).indicator fun θ => coreArithmeticDef_940 θ (pos j.convexMeasureDef_372) - coreArithmeticDef_940 θ (pos j.convexMeasureDef_152)

def mvpolyPolyIdealDef : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.convexMeasureDef_24 pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure ConvexMeasureNs1814 (node : A → B) (pos : A → EuclideanPlaneR2) (val_fld_1856 : A → Option C) (val_fld_816 : C → B) (k : B → ℝ → A)
    (x : C → ℝ → A) : Prop where
  prop_fld_188 : ∀ a i, val_fld_1856 a = some i → node a = val_fld_816 i
  top : ∀ b, ConvexMeasureNs1128 pos {a | node a = b} (k b)
  out : ∀ i, ConvexMeasureNs1128 pos (absDef_478 node val_fld_1856 val_fld_816 i) (x i)

namespace ConvexMeasureNs1814
variable (h : ConvexMeasureNs1814 node pos val_fld_1856 val_fld_816 k x)
include h

theorem convex_measure_le_lem_1736 (j : Pair node val_fld_1856 val_fld_816) : node j.convexMeasureDef_372 = val_fld_816 j.convexMeasureDef_660 := h.prop_fld_188 _ _ j.convex_measure_mem_lem_384

theorem convex_measure_le_lem_2978 (j : Pair node val_fld_1856 val_fld_816) (θ : ℝ) : 0 ≤ j.convexMeasureDef_24 pos k x θ := by
  refine Set.indicator_nonneg (fun θ hθ => sub_nonneg.2 ?_) θ
  have := (h.top (node j.convexMeasureDef_372)).max θ j.convexMeasureDef_152 (j.convex_measure_mem_lem_438.1.trans (h.convex_measure_le_lem_1736 j).symm)
  rwa [hθ.1] at this

theorem integrable_prop_lem_2 (j : Pair node val_fld_1856 val_fld_816) :
    IntervalIntegrable (j.convexMeasureDef_24 pos k x) volume 0 (2 * Real.pi) := by
  have hm : MeasurableSet (j.absDef_382 k x) := ((h.top _).measurable_exp_eq_of_cont_lem_2 _).inter ((h.out _).measurable_exp_eq_of_cont_lem_2 _)
  have hi : IntervalIntegrable (fun θ => coreArithmeticDef_940 θ (pos j.convexMeasureDef_372) - coreArithmeticDef_940 θ (pos j.convexMeasureDef_152)) volume 0 (2 * Real.pi) :=
    ((CoreArithmeticNs3408.cont_eq_lem_104 _).fun_sub (CoreArithmeticNs3408.cont_eq_lem_104 _)).intervalIntegrable _ _
  exact ⟨hi.1.indicator hm, hi.2.indicator hm⟩

theorem witt_subspace_le_lem (j : Pair node val_fld_1856 val_fld_816) : 0 ≤ j.mvpolyPolyIdealDef pos k x :=
  div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => h.convex_measure_le_lem_2978 j θ) zero_le_two

def convexMeasureDef_482 {b : B} {θ : ℝ} {i : C} (hi : val_fld_1856 (k b θ) = some i) : Pair node val_fld_1856 val_fld_816 :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem convex_measure_eq_lem_6602 {b : B} {θ : ℝ} {i : C} (hi : val_fld_1856 (k b θ) = some i) :
    (h.convexMeasureDef_482 hi).convexMeasureDef_24 pos k x θ = coreArithmeticDef_940 θ (pos (k b θ)) - coreArithmeticDef_940 θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  exact Set.indicator_of_mem (s := (h.convexMeasureDef_482 hi).absDef_382 k x) ⟨congrArg (k · θ) hb, rfl⟩ _

theorem convex_measure_eq_zero_lem_8 {b : B} {θ : ℝ} {j : Pair node val_fld_1856 val_fld_816} (hb : node j.convexMeasureDef_372 = b)
    (hj : ∀ hi : val_fld_1856 (k b θ) = some j.convexMeasureDef_660, j ≠ h.convexMeasureDef_482 hi) : j.convexMeasureDef_24 pos k x θ = 0 := by
  refine Set.indicator_of_notMem (fun hθ => ?_) _
  have hk : k b θ = j.convexMeasureDef_372 := hb ▸ hθ.1
  exact hj (hk ▸ j.convex_measure_mem_lem_384) (Pair.ext' hk.symm fun _ => hθ.2.symm)

variable [Finite A] [Fintype (Pair node val_fld_1856 val_fld_816)]

private theorem abs_eq_of_sum_lem_6 [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node val_fld_1856 val_fld_816 with j.convexMeasureDef_660 = i, j.convexMeasureDef_24 pos k x θ =
      coreArithmeticDef_100 (pos '' {a | node a = val_fld_816 i}) θ - coreArithmeticDef_100 (pos '' absDef_478 node val_fld_1856 val_fld_816 i) θ := by
  rw [(h.top _).convex_measure_eq_lem_82 (Set.toFinite _), (h.out _).convex_measure_eq_lem_82 (Set.toFinite _)]
  by_cases hi : val_fld_1856 (k (val_fld_816 i) θ) = some i
  · have hcap : (h.convexMeasureDef_482 hi).convexMeasureDef_660 = i := rfl
    rw [sum_eq_single_of_mem (h.convexMeasureDef_482 hi) (mem_filter.2 ⟨mem_univ _, hcap⟩), h.convex_measure_eq_lem_6602]
    intro j hj coeff_ne_zero_of_val_lem
    obtain rfl := (mem_filter.1 hj).2
    exact h.convex_measure_eq_zero_lem_8 (h.convex_measure_le_lem_1736 j) fun _ => coeff_ne_zero_of_val_lem
  · rw [sum_eq_zero, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ ⟨(h.top _).mem θ, hi⟩) ((h.top _).max θ _ ((h.out i).mem θ).1)
    · intro j hj
      obtain rfl := (mem_filter.1 hj).2
      exact h.convex_measure_eq_zero_lem_8 (h.convex_measure_le_lem_1736 j) fun hi' => absurd hi' hi

theorem sum_mem_lem_1722 [DecidableEq C] (i : C) :
    ∑ j : Pair node val_fld_1856 val_fld_816 with j.convexMeasureDef_660 = i, j.mvpolyPolyIdealDef pos k x =
    integralDef_36 (pos '' {a | node a = val_fld_816 i}) - integralDef_36 (pos '' absDef_478 node val_fld_1856 val_fld_816 i) := by
  have hc : ∀ T : Set A, IntervalIntegrable (coreArithmeticDef_100 (pos '' T)) volume 0 (2 * Real.pi) := fun T =>
    (cont_abs_eq_lem_2 ((Set.toFinite T).image pos).isBounded).intervalIntegrable _ _
  simp only [Pair.mvpolyPolyIdealDef, integralDef_36]
  rw [← sum_div, ← intervalIntegral.integral_finsetSum fun j _ => h.integrable_prop_lem_2 j, ← sub_div,
    ← intervalIntegral.integral_sub (hc _) (hc _)]
  simp only [h.abs_eq_of_sum_lem_6]

abbrev IsAbsSumLePred12 (pos : A → EuclideanPlaneR2) (t : Pair node val_fld_1856 val_fld_816 → ℝ) (b : B) : Set EuclideanPlaneR2 :=
  pos '' {a | node a = b ∧ val_fld_1856 a = none} ∪
    (fun j => AffineMap.lineMap (pos j.convexMeasureDef_372) (pos j.convexMeasureDef_152) (t j)) '' {j : Pair node val_fld_1856 val_fld_816 | node j.convexMeasureDef_372 = b}

private theorem abs_sum_le_lem_244 [DecidableEq B] (t : Pair node val_fld_1856 val_fld_816 → ℝ) (b : B) (θ : ℝ) :
    coreArithmeticDef_100 (pos '' {a | node a = b}) θ - ∑ j with node (Pair.convexMeasureDef_372 j) = b, t j * Pair.convexMeasureDef_24 pos j k x θ ≤
      coreArithmeticDef_100 (IsAbsSumLePred12 pos t b) θ := by
  have supp_coeff_le_of_mvpoly_poly_lem_80 : IsBounded (IsAbsSumLePred12 pos t b) := (Set.toFinite _).isBounded
  have hb : node (k b θ) = b := (h.top b).mem θ
  rw [(h.top _).convex_measure_eq_lem_82 (Set.toFinite _)]
  rcases hi : val_fld_1856 (k b θ) with _ | i
  · rw [sum_eq_zero, sub_zero]
    · exact CoreArithmeticNs3408.tensor_liouville_le_lem_12 supp_coeff_le_of_mvpoly_poly_lem_80 (Or.inl ⟨_, ⟨hb, hi⟩, rfl⟩) θ
    · intro j hj
      rw [h.convex_measure_eq_zero_lem_8 (mem_filter.1 hj).2 fun hi' => by simp [hi] at hi', mul_zero]
  · rw [sum_eq_single_of_mem (h.convexMeasureDef_482 hi) (mem_filter.2 ⟨mem_univ _, hb⟩), h.convex_measure_eq_lem_6602]
    · refine le_trans (le_of_eq ?_) (CoreArithmeticNs3408.tensor_liouville_le_lem_12 supp_coeff_le_of_mvpoly_poly_lem_80 (Or.inr ⟨h.convexMeasureDef_482 hi, hb, rfl⟩) θ)
      beta_reduce
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, CoreArithmeticNs3408.tensor_liouville_eq_lem_776, CoreArithmeticNs3408.tensor_liouville_eq_zero_lem_38, CoreArithmeticNs3408.tensor_liouville_eq_lem_486]
      change _ = _ * (coreArithmeticDef_940 θ (pos (x i θ)) - coreArithmeticDef_940 θ (pos (k b θ))) + coreArithmeticDef_940 θ (pos (k b θ))
      ring
    · intro j hj coeff_ne_zero_of_val_lem
      rw [h.convex_measure_eq_zero_lem_8 (mem_filter.1 hj).2 fun hi' => ?_, mul_zero]
      obtain rfl : i = j.convexMeasureDef_660 := Option.some.inj (hi.symm.trans hi')
      exact coeff_ne_zero_of_val_lem

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 [DecidableEq B] (t : Pair node val_fld_1856 val_fld_816 → ℝ) (b : B) :
    integralDef_36 (pos '' {a | node a = b}) - ∑ j with node (Pair.convexMeasureDef_372 j) = b, t j * Pair.mvpolyPolyIdealDef pos j k x ≤
      integralDef_36 (IsAbsSumLePred12 pos t b) := by
  have core_arithmetic_eq_lem_15176 : IntervalIntegrable (coreArithmeticDef_100 (pos '' {a | node a = b})) volume 0 (2 * Real.pi) :=
    (cont_abs_eq_lem_2 (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hs : IntervalIntegrable (coreArithmeticDef_100 (IsAbsSumLePred12 pos t b)) volume 0 (2 * Real.pi) :=
    (cont_abs_eq_lem_2 (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hd : ∀ j ∈ univ.filter fun j => node (Pair.convexMeasureDef_372 j) = b,
      IntervalIntegrable (fun θ => t j * Pair.convexMeasureDef_24 pos j k x θ) volume 0 (2 * Real.pi) :=
    fun j _ => (h.integrable_prop_lem_2 j).const_mul _
  have hsum := IntervalIntegrable.sum _ hd
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le (core_arithmetic_eq_lem_15176.sub hsum) hs fun θ _ => by
    simpa only [Finset.sum_apply] using h.abs_sum_le_lem_244 t b θ
  rw [intervalIntegral.integral_sub core_arithmetic_eq_lem_15176 hsum] at hint
  simp only [Finset.sum_apply] at hint
  rw [intervalIntegral.integral_finsetSum hd] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  simp only [Pair.mvpolyPolyIdealDef, integralDef_36, ← mul_div_assoc, ← sum_div]
  linarith

end ConvexMeasureNs1814

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs398
