module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} {s : Finset σ} {u v : σ → X}

private theorem artin_galois_eq_lem_7372 (c : ℝ≥0) (l : List X) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [CoreArithmeticNs3666.convex_measure_eq_lem_5054, ih]

@[simp] theorem convex_measure_eq_zero_lem_830 (u : σ → X) : core_arithmetic_prop_lem_1546 ∅ u = 0 := by simp [core_arithmetic_prop_lem_1546]
@[simp] theorem convex_measure_mem_lem_64 (a : σ) (u : σ → X) : core_arithmetic_prop_lem_1546 {a} u = u a := by simp [core_arithmetic_prop_lem_1546]
theorem convex_measure_eq_lem_5068 (h : ∀ i ∈ s, u i = v i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v := by
  unfold core_arithmetic_prop_lem_1546
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem convex_measure_eq_lem_336 (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => c • u i := by
  simp only [core_arithmetic_prop_lem_1546, artin_galois_eq_lem_7372, List.map_map]
  rfl
theorem convex_measure_eq_zero_lem_840 (h : ∀ i ∈ s, u i = 0) : core_arithmetic_prop_lem_1546 s u = 0 := by
  rw [convex_measure_eq_lem_5068 (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by simp [h i hi], ← convex_measure_eq_lem_336,
    CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

end PlacedTensorLiouville.MatrixLinearNs370

namespace PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs488
open MatrixLinearNs370
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} {s : Finset σ} {u v : σ → X}
  {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦)
include h

theorem abs_mem_lem_326 : ConvexMeasureConeNs22 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem core_arithmetic_mem_lem_430 (hu : ∀ i ∈ s, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 s u ∈ 𝒦 := h.abs_mem_lem_326.core_arithmetic_prop_lem_1546 hu
theorem complexAnalyticDef_118 {h_step_hyp_57072 : Set X} (h' : ConvexMeasureConeNs22 h_step_hyp_57072) (sub : h_step_hyp_57072 ⊆ 𝒦) : CoreArithmeticNs488 h_step_hyp_57072 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, tensorLiouvilleDef_126 z x = tensorLiouvilleDef_126 z y) : x = y := by
  have hxy : dist x y ^ 2 = 0 := by
    linarith [e x hx, e y hy, abs_le_lem_16 x y, convex_measure_eq_zero_lem_266 x, convex_measure_eq_zero_lem_266 y, convex_measure_eq_lem_500 y x]
  simpa using hxy
theorem abs_sum_le_lem_160 {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 s u) = ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [convex_measure_eq_lem_5106 h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.core_arithmetic_mem_lem_430 hs) z hz,
      ih hs, Finset.sum_insert ha]
theorem convex_measure_eq_lem_5844 (hu : ∀ i ∈ s, u i ∈ 𝒦) (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, v i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 s (fun i => u i ⊞₂ v i) = core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 s v := by
  have hw : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (core_arithmetic_eq_lem_15176 i hi)
  refine h.ext (h.core_arithmetic_mem_lem_430 hw) (h.box _ (h.core_arithmetic_mem_lem_430 hu) _ (h.core_arithmetic_mem_lem_430 core_arithmetic_eq_lem_15176)) fun z hz => ?_
  rw [h.abs_sum_le_lem_160 hz hw, h.add _ (h.core_arithmetic_mem_lem_430 hu) _ (h.core_arithmetic_mem_lem_430 core_arithmetic_eq_lem_15176) z hz, h.abs_sum_le_lem_160 hz hu,
    h.abs_sum_le_lem_160 hz core_arithmetic_eq_lem_15176, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (core_arithmetic_eq_lem_15176 i hi) z hz
theorem convex_measure_eq_lem_1656 {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) :
    core_arithmetic_prop_lem_1546 s u = u a := by
  have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => by
    by_cases hia : i = a
    · rw [hia]; exact hu
    · rw [h0 i hi hia]; exact h.zero
  refine h.ext (h.core_arithmetic_mem_lem_430 hu') hu fun z hz => ?_
  rw [h.abs_sum_le_lem_160 hz hu']
  exact Finset.sum_eq_single_of_mem a ha fun i hi coeff_ne_zero_of_val_lem => by rw [h0 i hi coeff_ne_zero_of_val_lem, convex_measure_eq_zero_lem_128]
theorem core_arithmetic_eq_lem_576 {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 Finset.univ w = core_arithmetic_prop_lem_1546 Finset.univ fun a => core_arithmetic_prop_lem_1546 Finset.univ fun b => w (a, b) := by
  have core_arithmetic_prop_lem_2620 : ∀ a ∈ (Finset.univ : Finset σ), core_arithmetic_prop_lem_1546 Finset.univ (fun b : τ => w (a, b)) ∈ 𝒦 :=
    fun a _ => h.core_arithmetic_mem_lem_430 fun b _ => hw (a, b)
  refine h.ext (h.core_arithmetic_mem_lem_430 fun q _ => hw q) (h.core_arithmetic_mem_lem_430 core_arithmetic_prop_lem_2620) fun z hz => ?_
  rw [h.abs_sum_le_lem_160 hz fun q _ => hw q, h.abs_sum_le_lem_160 hz core_arithmetic_prop_lem_2620, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.abs_sum_le_lem_160 hz fun b _ => hw (a, b)).symm
theorem core_arithmetic_eq_lem_24696 {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (Finset.range n) w = core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin n => w i := by
  have h1 : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), w i ∈ 𝒦 := fun i _ => hw i i.2
  refine h.ext (h.core_arithmetic_mem_lem_430 h1) (h.core_arithmetic_mem_lem_430 h2) fun z hz => ?_
  rw [h.abs_sum_le_lem_160 hz h1, h.abs_sum_le_lem_160 hz h2, Fin.sum_univ_eq_sum_range (fun i => tensorLiouvilleDef_126 z (w i))]
theorem core_arithmetic_eq_lem_23568 {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : core_arithmetic_prop_lem_1546 Finset.univ u = core_arithmetic_prop_lem_1546 Finset.univ (u ∘ i) := by
  refine h.ext (h.core_arithmetic_mem_lem_430 fun a _ => hu a) (h.core_arithmetic_mem_lem_430 fun b _ => hu (i b)) fun z hz => ?_
  rw [h.abs_sum_le_lem_160 hz fun a _ => hu a, h.abs_sum_le_lem_160 (u := u ∘ i) hz fun b _ => hu (i b)]
  have hs : ∑ a ∈ Finset.univ.map i, tensorLiouvilleDef_126 z (u a) = ∑ a, tensorLiouvilleDef_126 z (u a) :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [h0 a (by simpa using ha), convex_measure_eq_zero_lem_128]
  rw [← hs]
  exact Finset.sum_map _ _ _
theorem convex_measure_eq_lem_4540 {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have m := h.box
  refine h.ext (m _ (m _ ha _ hb) _ (m _ hc _ hd)) (m _ (m _ ha _ hc) _ (m _ hb _ hd))
    fun z hz => ?_
  rw [h.add _ (m _ ha _ hb) _ (m _ hc _ hd) z hz, h.add _ (m _ ha _ hc) _ (m _ hb _ hd) z hz,
    h.add _ ha _ hb z hz, h.add _ hc _ hd z hz, h.add _ ha _ hc z hz, h.add _ hb _ hd z hz]
  ring
theorem convex_measure_eq_lem_4176 [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 Finset.univ u = (u a ⊞₂ u b) ⊞₂ core_arithmetic_prop_lem_1546 ((Finset.univ.erase a).erase b) u := by
  have hm : ∀ i ∈ (Finset.univ : Finset σ), u i ∈ 𝒦 := fun i _ => hu i
  have hr : ∀ i ∈ (Finset.univ.erase a).erase b, u i ∈ 𝒦 := fun i _ => hu i
  have hab' := h.box _ (hu a) _ (hu b)
  refine h.ext (h.core_arithmetic_mem_lem_430 hm) (h.box _ hab' _ (h.core_arithmetic_mem_lem_430 hr)) fun z hz => ?_
  rw [h.abs_sum_le_lem_160 hz hm, h.add _ hab' _ (h.core_arithmetic_mem_lem_430 hr) z hz, h.add _ (hu a) _ (hu b) z hz,
    h.abs_sum_le_lem_160 hz hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  ring

end PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs488
