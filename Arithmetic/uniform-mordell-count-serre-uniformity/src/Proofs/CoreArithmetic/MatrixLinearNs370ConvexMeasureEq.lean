module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureCone

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} {s : Finset σ} {u v : σ → X}

@[simp] theorem convex_measure_eq_zero_lem_830 (u : σ → X) : core_arithmetic_prop_lem_1546 ∅ u = 0 := by simp [core_arithmetic_prop_lem_1546]
@[simp] theorem convex_measure_mem_lem_64 (a : σ) (u : σ → X) : core_arithmetic_prop_lem_1546 {a} u = u a := by simp [core_arithmetic_prop_lem_1546]
theorem convex_measure_eq_lem_5068 (h : ∀ i ∈ s, u i = v i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v := by
  rw [core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem convex_measure_eq_lem_336 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => c • u i := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => exact CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c
  | cons a l ih => rw [List.map_cons, List.foldr_cons, convex_measure_eq_lem_5054, ih, List.map_cons, List.foldr_cons]
theorem convex_measure_eq_zero_lem_840 (h : ∀ i ∈ s, u i = 0) : core_arithmetic_prop_lem_1546 s u = 0 := by
  rw [convex_measure_eq_lem_5068 (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by rw [h i hi, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2], ← convex_measure_eq_lem_336,
    CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

end PlacedTensorLiouville.MatrixLinearNs370

namespace PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs488
open MatrixLinearNs370
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} {s : Finset σ} {u v : σ → X} {𝒦 : Set X}
  (h : CoreArithmeticNs488 𝒦)
include h

theorem abs_mem_lem_326 : ConvexMeasureConeNs22 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem core_arithmetic_mem_lem_430 (hu : ∀ i ∈ s, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 s u ∈ 𝒦 := h.abs_mem_lem_326.core_arithmetic_prop_lem_1546 hu
theorem complexAnalyticDef_118 {h_step_hyp_57072 : Set X} (h' : ConvexMeasureConeNs22 h_step_hyp_57072) (sub : h_step_hyp_57072 ⊆ 𝒦) : CoreArithmeticNs488 h_step_hyp_57072 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
set_option linter.unusedSectionVars false in
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, tensorLiouvilleDef_126 z x = tensorLiouvilleDef_126 z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ← e y hy, e x hx, convex_measure_eq_lem_500 y x]
  ring
theorem abs_sum_le_lem_160 {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) : tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 s u) = ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [convex_measure_eq_lem_5106 h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.core_arithmetic_mem_lem_430 hs) z hz, ih hs,
      Finset.sum_insert ha]
theorem convex_measure_eq_lem_5844 (hu : ∀ i ∈ s, u i ∈ 𝒦) (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, v i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 s (fun i => u i ⊞₂ v i) = core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 s v := by
  have huv : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (core_arithmetic_eq_lem_15176 i hi)
  refine h.ext (h.core_arithmetic_mem_lem_430 huv) (h.box _ (h.core_arithmetic_mem_lem_430 hu) _ (h.core_arithmetic_mem_lem_430 core_arithmetic_eq_lem_15176)) fun z hz => ?_
  rw [h.add _ (h.core_arithmetic_mem_lem_430 hu) _ (h.core_arithmetic_mem_lem_430 core_arithmetic_eq_lem_15176) z hz, h.abs_sum_le_lem_160 hz huv, h.abs_sum_le_lem_160 hz hu, h.abs_sum_le_lem_160 hz core_arithmetic_eq_lem_15176,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (core_arithmetic_eq_lem_15176 i hi) z hz
theorem convex_measure_eq_lem_1656 {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) : core_arithmetic_prop_lem_1546 s u = u a := by
  have mem : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => (eq_or_ne i a).elim (· ▸ hu) fun e => h0 i hi e ▸ h.zero
  refine h.ext (h.core_arithmetic_mem_lem_430 mem) hu fun z hz => ?_
  rw [h.abs_sum_le_lem_160 hz mem, Finset.sum_eq_single_of_mem a ha fun i hi e => by rw [h0 i hi e, convex_measure_eq_zero_lem_128]]
theorem core_arithmetic_eq_lem_576 {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 Finset.univ w = core_arithmetic_prop_lem_1546 Finset.univ fun a => core_arithmetic_prop_lem_1546 Finset.univ fun b => w (a, b) := by
  have inner : ∀ a, (core_arithmetic_prop_lem_1546 Finset.univ fun b => w (a, b)) ∈ 𝒦 := fun a => h.core_arithmetic_mem_lem_430 fun b _ => hw _
  refine h.ext (h.core_arithmetic_mem_lem_430 fun q _ => hw q) (h.core_arithmetic_mem_lem_430 fun a _ => inner a) fun z hz => ?_
  rw [h.abs_sum_le_lem_160 hz fun q _ => hw q, h.abs_sum_le_lem_160 hz fun a _ => inner a, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.abs_sum_le_lem_160 hz fun b _ => hw _).symm
theorem core_arithmetic_eq_lem_24696 {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (Finset.range n) w = core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin n => w i := by
  have hr : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  refine h.ext (h.core_arithmetic_mem_lem_430 hr) (h.core_arithmetic_mem_lem_430 fun i _ => hw i i.2) fun z hz => ?_
  rw [h.abs_sum_le_lem_160 hz hr, h.abs_sum_le_lem_160 hz fun (i : Fin n) _ => hw i i.2, Finset.sum_range]
theorem core_arithmetic_eq_lem_23568 {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : core_arithmetic_prop_lem_1546 Finset.univ u = core_arithmetic_prop_lem_1546 Finset.univ (u ∘ i) := by
  refine h.ext (h.core_arithmetic_mem_lem_430 fun a _ => hu a) (h.core_arithmetic_mem_lem_430 fun b _ => hu _) fun z hz => ?_
  rw [h.abs_sum_le_lem_160 hz fun a _ => hu a, h.abs_sum_le_lem_160 (u := u ∘ i) hz fun b _ => hu _]
  exact (Fintype.sum_of_injective i i.injective _ _ (fun a ha => by rw [h0 a ha, convex_measure_eq_zero_lem_128]) fun _ => rfl).symm
theorem convex_measure_eq_lem_4540 {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have hab := h.box a ha b hb
  have hcd := h.box c hc d hd
  have hac := h.box a ha c hc
  have supp_coeff_le_of_mvpoly_poly_lem_80 := h.box b hb d hd
  refine h.ext (h.box _ hab _ hcd) (h.box _ hac _ supp_coeff_le_of_mvpoly_poly_lem_80) fun z hz => ?_
  rw [h.add _ hab _ hcd z hz, h.add _ hac _ supp_coeff_le_of_mvpoly_poly_lem_80 z hz, h.add a ha b hb z hz, h.add c hc d hd z hz,
    h.add a ha c hc z hz, h.add b hb d hd z hz]
  ring
theorem convex_measure_eq_lem_4176 [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 Finset.univ u = (u a ⊞₂ u b) ⊞₂ core_arithmetic_prop_lem_1546 ((Finset.univ.erase a).erase b) u := by
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [h.convex_measure_eq_lem_18 (hu a) (hu b) (h.core_arithmetic_mem_lem_430 fun i _ => hu i),
    ← convex_measure_eq_lem_5106 h (Finset.notMem_erase b _) fun i _ => hu i, Finset.insert_erase hb,
    ← convex_measure_eq_lem_5106 h (Finset.notMem_erase a _) fun i _ => hu i, Finset.insert_erase (Finset.mem_univ a)]

end PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs488
