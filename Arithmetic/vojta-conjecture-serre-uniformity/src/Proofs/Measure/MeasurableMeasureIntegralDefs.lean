module

public import Proofs.Convex.ConvexMeasureIntegralEq
import Proofs.Integration.IntegralComplexContinuousEq

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs754
variable {A B C : Type}

structure AuxNs3626 (pos : A → AuxNs119) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, aux_sym_3581 θ (pos a) ≤ aux_sym_3581 θ (pos (s θ))
  aux_sym_8596 : ∀ a, MeasurableSet {θ | s θ = a}

theorem aux_exists_lem_129 (pos : A → AuxNs119) {T : Set A} (hT : T.Finite) (aux_sym_8036 : T.Nonempty) :
    ∃ s, AuxNs3626 pos T s := by
  classical
  let _ : MeasurableSpace A := ⊤
  lift T to Finset A using hT
  suffices h : ∃ s : ℝ → A, (∀ θ, s θ ∈ T) ∧ (∀ θ, ∀ a ∈ T, aux_sym_3581 θ (pos a) ≤ aux_sym_3581 θ (pos (s θ))) ∧
      Measurable s by
    obtain ⟨s, h1, h2, h3⟩ := h
    exact ⟨s, h1, h2, fun a => h3 (t := {a}) trivial⟩
  have hne' : T.Nonempty := aux_sym_8036
  clear aux_sym_8036
  induction hne' using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, by simp, by simp, measurable_const⟩
  | cons a T ha _ ih =>
    obtain ⟨s, hmem, hmax, hmeas⟩ := ih
    have h_step_10179 : MeasurableSet {θ | ∀ a' ∈ T, aux_sym_3581 θ (pos a') ≤ aux_sym_3581 θ (pos a)} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun a' => isClosed_iInter fun _ =>
        isClosed_le (AuxNs5795.continuous_lem_50 _) (AuxNs5795.continuous_lem_50 _)).measurableSet
    refine ⟨fun θ => if ∀ a' ∈ T, aux_sym_3581 θ (pos a') ≤ aux_sym_3581 θ (pos a) then a else s θ, fun θ => ?_,
      fun θ a' ha' => ?_, Measurable.ite h_step_10179 measurable_const hmeas⟩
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

theorem AuxNs3626.aux_eq_lem_159 {pos : A → AuxNs119} {T : Set A} {s : ℝ → A} (h : AuxNs3626 pos T s) (hT : T.Finite) (θ : ℝ) :
    aux_decl_429 (pos '' T) θ = aux_sym_3581 θ (pos (s θ)) :=
  le_antisymm (AuxNs5795.aux_le_lem_2254 ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩ (by rintro _ ⟨a, ha, rfl⟩; exact h.max θ a ha))
    (AuxNs5795.aux_le_lem_192 (hT.image pos).isBounded ⟨_, h.mem θ, rfl⟩ θ)

variable (node : A → B) (pos : A → AuxNs119) (aux_sym_3239 : A → Option C) (aux_sym_1657 : C → B)

def aux_sym_9187 (i : C) : Set A := {a | node a = aux_sym_1657 i ∧ aux_sym_3239 a ≠ some i}

def Pair : Type := {j : C × A × A // aux_sym_3239 j.2.1 = some j.1 ∧ j.2.2 ∈ aux_sym_9187 node aux_sym_3239 aux_sym_1657 j.1}

variable {node aux_sym_3239 aux_sym_1657}

namespace Pair
variable (j : Pair node aux_sym_3239 aux_sym_1657)

def aux_sym_8227 : C := j.1.1
def aux_sym_4640 : A := j.1.2.1
def aux_sym_1878 : A := j.1.2.2

theorem aux_eq_lem_11764 : aux_sym_3239 j.aux_sym_4640 = some j.aux_sym_8227 := j.2.1
theorem aux_mem_lem_2328 : j.aux_sym_1878 ∈ aux_sym_9187 node aux_sym_3239 aux_sym_1657 j.aux_sym_8227 := j.2.2

theorem ext' {j j' : Pair node aux_sym_3239 aux_sym_1657} (hk : j.aux_sym_4640 = j'.aux_sym_4640) (hx : j.aux_sym_8227 = j'.aux_sym_8227 → j.aux_sym_1878 = j'.aux_sym_1878) : j = j' := by
  have hc : j.aux_sym_8227 = j'.aux_sym_8227 := Option.some.inj (j.aux_eq_lem_11764.symm.trans (hk ▸ j'.aux_eq_lem_11764))
  exact Subtype.ext (Prod.ext hc (Prod.ext hk (hx hc)))

theorem aux_lem_200 [Finite A] [Finite C] : Finite (Pair node aux_sym_3239 aux_sym_1657) := Subtype.finite

variable (k : B → ℝ → A) (x : C → ℝ → A)

def auxDef_9386 : Set ℝ := {θ | k (node j.aux_sym_4640) θ = j.aux_sym_4640 ∧ x j.aux_sym_8227 θ = j.aux_sym_1878}

def aux_decl_192 : ℝ → ℝ := (j.auxDef_9386 k x).indicator fun θ => aux_sym_3581 θ (pos j.aux_sym_4640) - aux_sym_3581 θ (pos j.aux_sym_1878)

def aux_sym_257 : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.aux_decl_192 pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure AuxNs5590 (node : A → B) (pos : A → AuxNs119) (aux_sym_3239 : A → Option C) (aux_sym_1657 : C → B) (k : B → ℝ → A)
    (x : C → ℝ → A) : Prop where
  fld_213 : ∀ a i, aux_sym_3239 a = some i → node a = aux_sym_1657 i
  top : ∀ b, AuxNs3626 pos {a | node a = b} (k b)
  out : ∀ i, AuxNs3626 pos (aux_sym_9187 node aux_sym_3239 aux_sym_1657 i) (x i)

namespace AuxNs5590
variable (h : AuxNs5590 node pos aux_sym_3239 aux_sym_1657 k x)
include h

theorem aux_eq_lem_6781 (j : Pair node aux_sym_3239 aux_sym_1657) : node j.aux_sym_4640 = aux_sym_1657 j.aux_sym_8227 := h.fld_213 _ _ j.aux_eq_lem_11764

theorem aux_le_lem_7279 (j : Pair node aux_sym_3239 aux_sym_1657) (θ : ℝ) : 0 ≤ j.aux_decl_192 pos k x θ := by
  refine Set.indicator_nonneg (fun θ hθ => sub_nonneg.2 ?_) θ
  have := (h.top (node j.aux_sym_4640)).max θ j.aux_sym_1878 (j.aux_mem_lem_2328.1.trans (h.aux_eq_lem_6781 j).symm)
  rwa [hθ.1] at this

theorem measure_lem_5 (j : Pair node aux_sym_3239 aux_sym_1657) :
    IntervalIntegrable (j.aux_decl_192 pos k x) volume 0 (2 * Real.pi) := by
  have hm : MeasurableSet (j.auxDef_9386 k x) := ((h.top _).aux_sym_8596 _).inter ((h.out _).aux_sym_8596 _)
  have hi : IntervalIntegrable (fun θ => aux_sym_3581 θ (pos j.aux_sym_4640) - aux_sym_3581 θ (pos j.aux_sym_1878)) volume 0 (2 * Real.pi) :=
    ((AuxNs5795.continuous_lem_50 _).fun_sub (AuxNs5795.continuous_lem_50 _)).intervalIntegrable _ _
  exact ⟨hi.1.indicator hm, hi.2.indicator hm⟩

theorem aux_le_lem_70 (j : Pair node aux_sym_3239 aux_sym_1657) : 0 ≤ j.aux_sym_257 pos k x :=
  div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => h.aux_le_lem_7279 j θ) zero_le_two

def auxDef_7721 {b : B} {θ : ℝ} {i : C} (hi : aux_sym_3239 (k b θ) = some i) : Pair node aux_sym_3239 aux_sym_1657 :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem aux_eq_lem_14305 {b : B} {θ : ℝ} {i : C} (hi : aux_sym_3239 (k b θ) = some i) :
    (h.auxDef_7721 hi).aux_decl_192 pos k x θ = aux_sym_3581 θ (pos (k b θ)) - aux_sym_3581 θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  exact Set.indicator_of_mem (s := (h.auxDef_7721 hi).auxDef_9386 k x) ⟨congrArg (k · θ) hb, rfl⟩ _

theorem aux_eq_zero_lem_7 {b : B} {θ : ℝ} {j : Pair node aux_sym_3239 aux_sym_1657} (hb : node j.aux_sym_4640 = b)
    (hj : ∀ hi : aux_sym_3239 (k b θ) = some j.aux_sym_8227, j ≠ h.auxDef_7721 hi) : j.aux_decl_192 pos k x θ = 0 := by
  refine Set.indicator_of_notMem (fun hθ => ?_) _
  have hk : k b θ = j.aux_sym_4640 := hb ▸ hθ.1
  exact hj (hk ▸ j.aux_eq_lem_11764) (Pair.ext' hk.symm fun _ => hθ.2.symm)

variable [Finite A] [Fintype (Pair node aux_sym_3239 aux_sym_1657)]

private theorem sum_eq_lem_626 [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node aux_sym_3239 aux_sym_1657 with j.aux_sym_8227 = i, j.aux_decl_192 pos k x θ =
      aux_decl_429 (pos '' {a | node a = aux_sym_1657 i}) θ - aux_decl_429 (pos '' aux_sym_9187 node aux_sym_3239 aux_sym_1657 i) θ := by
  rw [(h.top _).aux_eq_lem_159 (Set.toFinite _), (h.out _).aux_eq_lem_159 (Set.toFinite _)]
  by_cases hi : aux_sym_3239 (k (aux_sym_1657 i) θ) = some i
  · have hcap : (h.auxDef_7721 hi).aux_sym_8227 = i := rfl
    rw [sum_eq_single_of_mem (h.auxDef_7721 hi) (mem_filter.2 ⟨mem_univ _, hcap⟩), h.aux_eq_lem_14305]
    intro j hj aux_sym_8036
    obtain rfl := (mem_filter.1 hj).2
    exact h.aux_eq_zero_lem_7 (h.aux_eq_lem_6781 j) fun _ => aux_sym_8036
  · rw [sum_eq_zero, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ ⟨(h.top _).mem θ, hi⟩) ((h.top _).max θ _ ((h.out i).mem θ).1)
    · intro j hj
      obtain rfl := (mem_filter.1 hj).2
      exact h.aux_eq_zero_lem_7 (h.aux_eq_lem_6781 j) fun hi' => absurd hi' hi

theorem sum_eq_lem_738 [DecidableEq C] (i : C) :
    ∑ j : Pair node aux_sym_3239 aux_sym_1657 with j.aux_sym_8227 = i, j.aux_sym_257 pos k x =
    aux_sym_8658 (pos '' {a | node a = aux_sym_1657 i}) - aux_sym_8658 (pos '' aux_sym_9187 node aux_sym_3239 aux_sym_1657 i) := by
  have hc : ∀ T : Set A, IntervalIntegrable (aux_decl_429 (pos '' T)) volume 0 (2 * Real.pi) := fun T =>
    (continuous_lem_33 ((Set.toFinite T).image pos).isBounded).intervalIntegrable _ _
  simp only [Pair.aux_sym_257, aux_sym_8658]
  rw [← sum_div, ← intervalIntegral.integral_finsetSum fun j _ => h.measure_lem_5 j, ← sub_div,
    ← intervalIntegral.integral_sub (hc _) (hc _)]
  simp only [h.sum_eq_lem_626]

abbrev aux_sym_3301 (pos : A → AuxNs119) (t : Pair node aux_sym_3239 aux_sym_1657 → ℝ) (b : B) : Set AuxNs119 :=
  pos '' {a | node a = b ∧ aux_sym_3239 a = none} ∪
    (fun j => AffineMap.lineMap (pos j.aux_sym_4640) (pos j.aux_sym_1878) (t j)) '' {j : Pair node aux_sym_3239 aux_sym_1657 | node j.aux_sym_4640 = b}

private theorem sum_le_lem_447 [DecidableEq B] (t : Pair node aux_sym_3239 aux_sym_1657 → ℝ) (b : B) (θ : ℝ) :
    aux_decl_429 (pos '' {a | node a = b}) θ - ∑ j with node (Pair.aux_sym_4640 j) = b, t j * Pair.aux_decl_192 pos j k x θ ≤
      aux_decl_429 (aux_sym_3301 pos t b) θ := by
  have aux_sym_7917 : IsBounded (aux_sym_3301 pos t b) := (Set.toFinite _).isBounded
  have hb : node (k b θ) = b := (h.top b).mem θ
  rw [(h.top _).aux_eq_lem_159 (Set.toFinite _)]
  rcases hi : aux_sym_3239 (k b θ) with _ | i
  · rw [sum_eq_zero, sub_zero]
    · exact AuxNs5795.aux_le_lem_192 aux_sym_7917 (Or.inl ⟨_, ⟨hb, hi⟩, rfl⟩) θ
    · intro j hj
      rw [h.aux_eq_zero_lem_7 (mem_filter.1 hj).2 fun hi' => by simp [hi] at hi', mul_zero]
  · rw [sum_eq_single_of_mem (h.auxDef_7721 hi) (mem_filter.2 ⟨mem_univ _, hb⟩), h.aux_eq_lem_14305]
    · refine le_trans (le_of_eq ?_) (AuxNs5795.aux_le_lem_192 aux_sym_7917 (Or.inr ⟨h.auxDef_7721 hi, hb, rfl⟩) θ)
      beta_reduce
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, AuxNs5795.aux_eq_lem_13105, AuxNs5795.aux_eq_lem_8158, AuxNs5795.aux_eq_lem_8386]
      change _ = _ * (aux_sym_3581 θ (pos (x i θ)) - aux_sym_3581 θ (pos (k b θ))) + aux_sym_3581 θ (pos (k b θ))
      ring
    · intro j hj aux_sym_8036
      rw [h.aux_eq_zero_lem_7 (mem_filter.1 hj).2 fun hi' => ?_, mul_zero]
      obtain rfl : i = j.aux_sym_8227 := Option.some.inj (hi.symm.trans hi')
      exact aux_sym_8036

theorem aux_sym_378 [DecidableEq B] (t : Pair node aux_sym_3239 aux_sym_1657 → ℝ) (b : B) :
    aux_sym_8658 (pos '' {a | node a = b}) - ∑ j with node (Pair.aux_sym_4640 j) = b, t j * Pair.aux_sym_257 pos j k x ≤
      aux_sym_8658 (aux_sym_3301 pos t b) := by
  have aux_sym_6589 : IntervalIntegrable (aux_decl_429 (pos '' {a | node a = b})) volume 0 (2 * Real.pi) :=
    (continuous_lem_33 (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hs : IntervalIntegrable (aux_decl_429 (aux_sym_3301 pos t b)) volume 0 (2 * Real.pi) :=
    (continuous_lem_33 (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hd : ∀ j ∈ univ.filter fun j => node (Pair.aux_sym_4640 j) = b,
      IntervalIntegrable (fun θ => t j * Pair.aux_decl_192 pos j k x θ) volume 0 (2 * Real.pi) :=
    fun j _ => (h.measure_lem_5 j).const_mul _
  have hsum := IntervalIntegrable.sum _ hd
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le (aux_sym_6589.sub hsum) hs fun θ _ => by
    simpa only [Finset.sum_apply] using h.sum_le_lem_447 t b θ
  rw [intervalIntegral.integral_sub aux_sym_6589 hsum] at hint
  simp only [Finset.sum_apply] at hint
  rw [intervalIntegral.integral_finsetSum hd] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  simp only [Pair.aux_sym_257, aux_sym_8658, ← mul_div_assoc, ← sum_div]
  linarith

end AuxNs5590

end aux_sym_4249.AuxNs65.AuxNs754
