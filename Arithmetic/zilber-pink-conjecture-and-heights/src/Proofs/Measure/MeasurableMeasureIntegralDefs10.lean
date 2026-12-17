module

public import Proofs.Convex.ConvexMeasureIntegralEq2
import Proofs.Measure.MeasureIntegralComplex24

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
  have key (S : Finset A) (hS : S.Nonempty) : ∃ s, AuxNs3626 pos (S : Set A) s := by
    refine hS.cons_induction
      (fun a => ⟨fun _ => a, fun _ => by simp, by simp, fun _ => .const _⟩) ?_
    rintro a S ha - ⟨s, hs⟩
    set P : Set ℝ := {θ | ∀ b ∈ S, aux_sym_3581 θ (pos b) ≤ aux_sym_3581 θ (pos a)} with h_step_45036
    have hP : MeasurableSet P := by
      simp only [h_step_45036, Set.setOf_forall]
      exact S.measurableSet_biInter fun b _ => (isClosed_le (AuxNs5795.continuous_lem_50 _)
        (AuxNs5795.continuous_lem_50 _)).measurableSet
    refine ⟨fun θ => if θ ∈ P then a else s θ, fun θ => ?_, fun θ b hb => ?_, fun c => ?_⟩
    · split_ifs <;> simp [Finset.mem_coe.1 (hs.mem θ)]
    · obtain rfl | hb := Finset.mem_cons.1 hb <;> split_ifs with hθ
      · exact le_rfl
      · simp only [h_step_45036, Set.mem_ofPred_eq, not_forall, not_le] at hθ
        obtain ⟨c, hc, hlt⟩ := hθ
        exact hlt.le.trans (hs.max θ c hc)
      · exact hθ b hb
      · exact hs.max θ b hb
    · simp only [ite_eq_iff]
      exact (hP.inter (.const _)).union (hP.compl.inter (hs.aux_sym_8596 c))
  simpa using key hT.toFinset (by simpa using aux_sym_8036)

theorem AuxNs3626.aux_eq_lem_159 {pos : A → AuxNs119} {T : Set A} {s : ℝ → A} (h : AuxNs3626 pos T s)
    (hT : T.Finite) (θ : ℝ) :
    aux_decl_429 (pos '' T) θ = aux_sym_3581 θ (pos (s θ)) :=
  le_antisymm (AuxNs5795.aux_le_lem_2254 ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩
      fun _ ⟨a, ha, e⟩ => e ▸ h.max θ a ha)
    (AuxNs5795.aux_le_lem_192 (hT.image pos).isBounded (Set.mem_image_of_mem pos (h.mem θ)) θ)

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

theorem aux_lem_200 [Finite A] [Finite C] : Finite (Pair node aux_sym_3239 aux_sym_1657) := by
  unfold Pair; infer_instance

variable (k : B → ℝ → A) (x : C → ℝ → A)

def auxDef_9386 : Set ℝ := {θ | k (node j.aux_sym_4640) θ = j.aux_sym_4640 ∧ x j.aux_sym_8227 θ = j.aux_sym_1878}

def aux_decl_192 : ℝ → ℝ := (j.auxDef_9386 k x).indicator fun θ => aux_sym_3581 θ (pos j.aux_sym_4640) - aux_sym_3581 θ (pos j.aux_sym_1878)

def aux_sym_257 : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.aux_decl_192 pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure AuxNs5590 (node : A → B) (pos : A → AuxNs119) (aux_sym_3239 : A → Option C) (aux_sym_1657 : C → B)
    (k : B → ℝ → A) (x : C → ℝ → A) : Prop where
  fld_213 : ∀ a i, aux_sym_3239 a = some i → node a = aux_sym_1657 i
  top : ∀ b, AuxNs3626 pos {a | node a = b} (k b)
  out : ∀ i, AuxNs3626 pos (aux_sym_9187 node aux_sym_3239 aux_sym_1657 i) (x i)

namespace AuxNs5590
variable (h : AuxNs5590 node pos aux_sym_3239 aux_sym_1657 k x)
include h

theorem aux_eq_lem_6781 (j : Pair node aux_sym_3239 aux_sym_1657) : node j.aux_sym_4640 = aux_sym_1657 j.aux_sym_8227 :=
  h.fld_213 _ _ j.aux_eq_lem_11764

theorem measure_lem_5 (j : Pair node aux_sym_3239 aux_sym_1657) :
    IntervalIntegrable (j.aux_decl_192 pos k x) volume 0 (2 * Real.pi) :=
  intervalIntegrable_iff.2 <| (intervalIntegrable_iff.1 <|
    ((AuxNs5795.continuous_lem_50 _).sub (AuxNs5795.continuous_lem_50 _)
      ).intervalIntegrable _ _).indicator (((h.top _).aux_sym_8596 _).inter ((h.out _).aux_sym_8596 _))

theorem aux_le_lem_70 (j : Pair node aux_sym_3239 aux_sym_1657) : 0 ≤ j.aux_sym_257 pos k x := by
  unfold Pair.aux_sym_257 Pair.aux_decl_192
  refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
    Set.indicator_nonneg (fun θ hθ => ?_) θ) zero_le_two
  obtain ⟨h1, -⟩ := hθ
  have := (h.top _).max θ j.aux_sym_1878 (j.aux_mem_lem_2328.1.trans (h.aux_eq_lem_6781 j).symm)
  rw [h1] at this
  exact sub_nonneg.2 this

def auxDef_7721 {b : B} {θ : ℝ} {i : C} (hi : aux_sym_3239 (k b θ) = some i) : Pair node aux_sym_3239 aux_sym_1657 :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem aux_eq_lem_14305 {b : B} {θ : ℝ} {i : C} (hi : aux_sym_3239 (k b θ) = some i) :
    (h.auxDef_7721 hi).aux_decl_192 pos k x θ = aux_sym_3581 θ (pos (k b θ)) - aux_sym_3581 θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  unfold Pair.aux_decl_192
  rw [Set.indicator_of_mem]
  · rfl
  · exact ⟨show k (node (k b θ)) θ = k b θ by rw [hb], rfl⟩

theorem aux_eq_zero_lem_7 {b : B} {θ : ℝ} {j : Pair node aux_sym_3239 aux_sym_1657} (hb : node j.aux_sym_4640 = b)
    (hj : ∀ hi : aux_sym_3239 (k b θ) = some j.aux_sym_8227, j ≠ h.auxDef_7721 hi) : j.aux_decl_192 pos k x θ = 0 := by
  unfold Pair.aux_decl_192
  refine Set.indicator_of_notMem (fun hm => ?_) _
  obtain ⟨h1, h2⟩ := hm
  rw [hb] at h1
  exact hj (by rw [h1]; exact j.aux_eq_lem_11764) (Subtype.ext (Prod.ext rfl (Prod.ext h1.symm h2.symm)))

variable [Finite A] [Fintype (Pair node aux_sym_3239 aux_sym_1657)]

private theorem sum_eq_lem_626 [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node aux_sym_3239 aux_sym_1657 with j.aux_sym_8227 = i, j.aux_decl_192 pos k x θ =
      aux_decl_429 (pos '' {a | node a = aux_sym_1657 i}) θ - aux_decl_429 (pos '' aux_sym_9187 node aux_sym_3239 aux_sym_1657 i) θ := by
  rw [(h.top (aux_sym_1657 i)).aux_eq_lem_159 (Set.toFinite _), (h.out i).aux_eq_lem_159 (Set.toFinite _)]
  by_cases hi : aux_sym_3239 (k (aux_sym_1657 i) θ) = some i
  · rw [Finset.sum_eq_single_of_mem (s := univ.filter fun j : Pair node aux_sym_3239 aux_sym_1657 => j.aux_sym_8227 = i)
      (h.auxDef_7721 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) fun j hj aux_sym_8036 => ?_]
    · exact h.aux_eq_lem_14305 hi
    · have hc : j.aux_sym_8227 = i := (Finset.mem_filter.1 hj).2
      exact h.aux_eq_zero_lem_7 (hc ▸ h.aux_eq_lem_6781 j) fun hi' e =>
        aux_sym_8036 (e.trans (Subtype.ext (by simp [auxDef_7721, hc])))
  · rw [Finset.sum_eq_zero fun j hj => ?_, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ (And.intro ((h.top _).mem θ) hi))
        ((h.top _).max θ _ ((h.out i).mem θ).1)
    · have hc : j.aux_sym_8227 = i := (Finset.mem_filter.1 hj).2
      exact h.aux_eq_zero_lem_7 (hc ▸ h.aux_eq_lem_6781 j) fun hi' => absurd (hc ▸ hi') hi

theorem sum_eq_lem_738 [DecidableEq C] (i : C) :
    ∑ j : Pair node aux_sym_3239 aux_sym_1657 with j.aux_sym_8227 = i, j.aux_sym_257 pos k x =
    aux_sym_8658 (pos '' {a | node a = aux_sym_1657 i}) - aux_sym_8658 (pos '' aux_sym_9187 node aux_sym_3239 aux_sym_1657 i) := by
  have hI : ∀ K : Set AuxNs119, IsBounded K → IntervalIntegrable (aux_decl_429 K) volume 0 (2 * Real.pi) :=
    fun K hK => (continuous_lem_33 hK).intervalIntegrable _ _
  unfold Pair.aux_sym_257 aux_sym_8658
  rw [← Finset.sum_div, ← sub_div, ← intervalIntegral.integral_finsetSum
      fun j _ => h.measure_lem_5 j, ← intervalIntegral.integral_sub
      (hI _ ((Set.toFinite _).image _).isBounded) (hI _ ((Set.toFinite _).image _).isBounded)]
  exact congrArg (· / 2) (intervalIntegral.integral_congr fun θ _ => h.sum_eq_lem_626 i θ)

abbrev aux_sym_3301 (pos : A → AuxNs119) (t : Pair node aux_sym_3239 aux_sym_1657 → ℝ) (b : B) : Set AuxNs119 :=
  pos '' {a | node a = b ∧ aux_sym_3239 a = none} ∪
    (fun j => AffineMap.lineMap (pos j.aux_sym_4640) (pos j.aux_sym_1878) (t j)) ''
      {j : Pair node aux_sym_3239 aux_sym_1657 | node j.aux_sym_4640 = b}

omit h in
private theorem aux_lem_12210 (t : Pair node aux_sym_3239 aux_sym_1657 → ℝ) (b : B) :
    IsBounded (aux_sym_3301 pos t b) :=
  (((Set.toFinite _).image _).union ((Set.toFinite _).image _)).isBounded

private theorem sum_le_lem_447 [DecidableEq B] (t : Pair node aux_sym_3239 aux_sym_1657 → ℝ) (b : B) (θ : ℝ) :
    aux_decl_429 (pos '' {a | node a = b}) θ - ∑ j with node (Pair.aux_sym_4640 j) = b, t j * Pair.aux_decl_192 pos j k x θ ≤
      aux_decl_429 (aux_sym_3301 pos t b) θ := by
  rw [(h.top b).aux_eq_lem_159 (Set.toFinite _)]
  have aux_sym_8713 : node (k b θ) = b := (h.top b).mem θ
  rcases hc : aux_sym_3239 (k b θ) with _ | i
  · rw [Finset.sum_eq_zero fun j hj => ?_, sub_zero]
    · exact AuxNs5795.aux_le_lem_192 (aux_lem_12210 t b)
        (Set.mem_union_left _ ⟨k b θ, ⟨aux_sym_8713, hc⟩, rfl⟩) θ
    · rw [h.aux_eq_zero_lem_7 (Finset.mem_filter.1 hj).2 fun hi => absurd (hc.symm.trans hi) (by simp),
        mul_zero]
  · rw [Finset.sum_eq_single_of_mem
      (s := univ.filter fun j : Pair node aux_sym_3239 aux_sym_1657 => node j.aux_sym_4640 = b) (h.auxDef_7721 hc)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, aux_sym_8713⟩) fun j hj aux_sym_8036 => ?_]
    · have hy := AuxNs5795.aux_le_lem_192 (aux_lem_12210 (pos := pos) t b)
        (Set.mem_union_right _ ⟨h.auxDef_7721 hc, aux_sym_8713, rfl⟩) θ
      rw [h.aux_eq_lem_14305 hc]
      simp only [Pair.aux_sym_4640, Pair.aux_sym_1878, auxDef_7721, AffineMap.lineMap_apply_module,
        AuxNs5795.aux_eq_lem_13105, AuxNs5795.aux_eq_lem_8158] at hy ⊢
      linarith
    · rw [h.aux_eq_zero_lem_7 (Finset.mem_filter.1 hj).2 fun hi' e => aux_sym_8036 (e.trans
        (Subtype.ext (by simp [auxDef_7721, Option.some.inj (hi'.symm.trans hc)]))), mul_zero]

theorem aux_sym_378 [DecidableEq B] (t : Pair node aux_sym_3239 aux_sym_1657 → ℝ) (b : B) :
    aux_sym_8658 (pos '' {a | node a = b}) - ∑ j with node (Pair.aux_sym_4640 j) = b, t j * Pair.aux_sym_257 pos j k x ≤
      aux_sym_8658 (aux_sym_3301 pos t b) := by
  set s := univ.filter fun j : Pair node aux_sym_3239 aux_sym_1657 => node j.aux_sym_4640 = b
  have hI : ∀ j ∈ s, IntervalIntegrable (fun θ => t j * Pair.aux_decl_192 pos j k x θ) volume 0
      (2 * Real.pi) := fun j _ => (h.measure_lem_5 j).const_mul (t j)
  have hS := IntervalIntegrable.sum s hI
  rw [Finset.sum_fn] at hS
  have hK := (continuous_lem_33 ((Set.toFinite {a | node a = b}).image pos).isBounded
    ).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have key := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hK.sub hS)
    ((continuous_lem_33 (aux_lem_12210 t b)).intervalIntegrable _ _)
    fun θ _ => h.sum_le_lem_447 t b θ
  rw [intervalIntegral.integral_sub hK hS, intervalIntegral.integral_finsetSum hI] at key
  simp only [intervalIntegral.integral_const_mul] at key
  unfold aux_sym_8658 Pair.aux_sym_257
  simp only [← mul_div_assoc, ← Finset.sum_div]
  linarith

end AuxNs5590

end aux_sym_4249.AuxNs65.AuxNs754
