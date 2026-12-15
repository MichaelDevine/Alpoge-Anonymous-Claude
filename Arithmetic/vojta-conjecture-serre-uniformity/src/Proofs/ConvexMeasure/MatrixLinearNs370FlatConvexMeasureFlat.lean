module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace MatrixLinearNs2036

section Flat
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ τ : Type} {s t : Finset σ} {u v : σ → X}

def ConvexMeasureFlatNs2 (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, CoreArithmeticNs488 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem convex_measure_eq_zero_lem_830 (u : σ → X) : core_arithmetic_prop_lem_1546 ∅ u = 0 := by simp [core_arithmetic_prop_lem_1546]
theorem convex_measure_mem_lem_64 (a : σ) (u : σ → X) : core_arithmetic_prop_lem_1546 {a} u = u a := by simp [core_arithmetic_prop_lem_1546]
theorem convex_measure_eq_lem_5068 (h : ∀ i ∈ s, u i = v i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v := by
  rw [core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem ConvexMeasureFlatNs2.mono (h : ConvexMeasureFlatNs2 s u) (ht : t ⊆ s) : ConvexMeasureFlatNs2 t u := h.imp fun _ h => ⟨h.1, fun i hi => h.2 i (ht hi)⟩
theorem ConvexMeasureFlatNs2.matrix_linear_prop_lem_14 [DecidableEq σ] {a : σ} (h : ConvexMeasureFlatNs2 (insert a s) u) (ha : a ∉ s) :
    core_arithmetic_prop_lem_1546 (insert a s) u = u a ⊞₂ core_arithmetic_prop_lem_1546 s u := h.elim fun _ h => convex_measure_eq_lem_5106 h.1 ha h.2
theorem ConvexMeasureFlatNs2.erase [DecidableEq σ] {a : σ} (h : ConvexMeasureFlatNs2 s u) (ha : a ∈ s) :
    core_arithmetic_prop_lem_1546 s u = u a ⊞₂ core_arithmetic_prop_lem_1546 (s.erase a) u := by
  rw [← ConvexMeasureFlatNs2.matrix_linear_prop_lem_14 (by rwa [Finset.insert_erase ha]) (Finset.notMem_erase a s), Finset.insert_erase ha]
theorem ConvexMeasureFlatNs2.convex_measure_eq_lem_3348 [DecidableEq σ] {a b : σ} (h : ConvexMeasureFlatNs2 s u) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    core_arithmetic_prop_lem_1546 s u = (u a ⊞₂ u b) ⊞₂ core_arithmetic_prop_lem_1546 ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (Finset.erase_subset a s)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨𝒦, flat, mem⟩ := h
  exact (flat.convex_measure_eq_lem_18 (mem a ha) (mem b hb) (ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 ⟨flat.zero, flat.smul, flat.box⟩ fun i hi =>
    mem i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm
theorem ConvexMeasureFlatNs2.map {s : Finset τ} (e : τ ↪ σ) (h : ConvexMeasureFlatNs2 (s.map e) u) : core_arithmetic_prop_lem_1546 (s.map e) u = core_arithmetic_prop_lem_1546 s (u ∘ e) := by
  classical
  obtain ⟨𝒦, flat, mem⟩ := h
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, convex_measure_eq_zero_lem_830, convex_measure_eq_zero_lem_830]
  | insert a s ha ih =>
    rw [Finset.map_insert] at mem ⊢
    rw [convex_measure_eq_lem_5106 flat (by simpa using ha) mem, ih fun i hi => mem i (Finset.mem_insert_of_mem hi),
      convex_measure_eq_lem_5106 (u := u ∘ e) flat ha fun i hi => mem (e i) (by simpa using hi), Function.comp_apply]
theorem ConvexMeasureFlatNs2.coe (h : ConvexMeasureFlatNs2 s u) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (Function.Embedding.subtype _) = s := Finset.attach_map_val
  conv_lhs => rw [← e]
  exact ConvexMeasureFlatNs2.map _ (e.symm ▸ h)
theorem convex_measure_eq_lem_1656 [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) : core_arithmetic_prop_lem_1546 s (fun i => if i = a then y else 0) = y := by
  have zero : ∀ l : List σ, a ∉ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons, ite_eq_right fun e : b = a => hl (e ▸ List.mem_cons_self), convex_measure_eq_lem_2438,
        ih fun h => hl (List.mem_cons_of_mem b h)]
  have one : ∀ l : List σ, l.Nodup → a ∈ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = y := by
    intro l hl ha
    induction l with
    | nil => simp at ha
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      rcases eq_or_ne b a with rfl | coeff_ne_zero_of_val_lem
      · rw [List.map_cons, List.foldr_cons, zero l hb, convex_measure_eq_lem_2852, ite_eq_left rfl]
      · rw [List.map_cons, List.foldr_cons, ite_eq_right coeff_ne_zero_of_val_lem, convex_measure_eq_lem_2438, ih hl (by simpa [coeff_ne_zero_of_val_lem.symm] using ha)]
  exact one _ s.nodup_toList (Finset.mem_toList.2 ha)
end Flat

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {σ Γ : Type} {Z : σ → towerBound → Γ} {s : Finset σ} {x x' : σ → W.M.F}

theorem combinatorics_graph_eq_lem_170 : ConvexMeasureConeNs14 (0 : W.M.F) := fun p _ => (convex_measure_eq_zero_lem_578 p).le
structure ConvexMeasureFlatNs (E : towerBound → Γ) (x x' : W.M.F) : Prop where
  coreArithmeticDef_824 : ConvexMeasureConeNs14 x
  val_fld_2454 : ConvexMeasureConeNs14 x'
  box : ConvexMeasureConeNs14 (x ⊞₂ x')
  fix : ConvexMeasureConeNs2 E x
  fix' : ConvexMeasureConeNs2 E x'
theorem ConvexMeasureFlatNs.symm {E : towerBound → Γ} {x x' : W.M.F} (h : ConvexMeasureFlatNs E x x') : ConvexMeasureFlatNs E x' x :=
  ⟨h.val_fld_2454, h.coreArithmeticDef_824, convex_measure_eq_lem_5090 x x' ▸ h.box, h.fix', h.fix⟩
theorem convex_measure_eq_lem_7538 {E : towerBound → Γ} {x : W.M.F} (h : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 E x) : ConvexMeasureFlatNs E x 0 :=
  ⟨h, combinatorics_graph_eq_lem_170, by rwa [convex_measure_eq_lem_2852], hx, (closed_abs_eq_lem_2 E).1.zero⟩
theorem convex_measure_mem_lem_460 {E : towerBound → Γ} {x : W.M.F} (h : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 E x) : ConvexMeasureFlatNs E x x :=
  ⟨h, h, by simpa [← convex_measure_mem_lem_142] using h.smul (1 + 1), hx, hx⟩

variable [W.IsDense]
theorem convex_measure_eq_lem_4064 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 fun i : s => Z i) (hx : ∀ i ∈ s, ConvexMeasureConeNs14 (x i) ∧ ConvexMeasureConeNs2 (Z i) (x i)) : ConvexMeasureFlatNs2 s x :=
  let ⟨𝒦, flat, mem, _⟩ := convex_measure_mem_lem_294 IsConvexMeasureExistsPred82 (x := fun i : s => x i) fun i => hx i i.2
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩

theorem sum_mem_lem_718 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 fun i : s => Z i) (hx : ∀ i ∈ s, ConvexMeasureFlatNs (Z i) (x i) (x' i)) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s x) ∧ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s x) (core_arithmetic_prop_lem_1546 s x') = ∑ i ∈ s, tensorLiouvilleDef_126 (x i) (x' i) ∧
      core_arithmetic_prop_lem_1546 s x ⊞₂ core_arithmetic_prop_lem_1546 s x' = core_arithmetic_prop_lem_1546 s fun i => x i ⊞₂ x' i := by
  have loc : Loc fun ω (i : s) => Z i ω := Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82.1
  obtain ⟨E, -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit loc
  have flat := fun i : s => abs_exists_lem_396 (x i) (x' i)
  have mem : ∀ i : s, ∀ y ∈ {y | ∃ a b : ℝ≥0, y = a • x i ⊞₂ b • x' i}, ConvexMeasureConeNs14 y ∧ ConvexMeasureConeNs2 (Z i) y := by
    rintro i _ ⟨a, b, rfl⟩
    obtain ⟨n, n', n'', f, f'⟩ := hx i i.2
    exact ⟨convex_measure_prop_lem_88 n n' n'' (fun p hp => ⟨n.convex_measure_eq_zero_lem_634 (f.convex_measure_eq_lem_4508 (IsConvexMeasureExistsPred82.1 i)) hp, n'.convex_measure_eq_zero_lem_634 (f'.convex_measure_eq_lem_4508 (IsConvexMeasureExistsPred82.1 i)) hp⟩) a b,
      (closed_abs_eq_lem_2 _).1.box _ ((closed_abs_eq_lem_2 _).1.smul a _ f) _ ((closed_abs_eq_lem_2 _).1.smul b _ f')⟩
  obtain ⟨h₁, -, h₂, h₃⟩ := sum_eq_lem_2354 IsConvexMeasureExistsPred82 ind.symm (fun i => ⟨(flat i).zero, (flat i).smul, (flat i).box⟩) mem
    (x := fun i => x i) (x' := fun i => x' i) (fun i => ⟨1, 0, by simp⟩) (fun i => ⟨0, 1, by simp⟩)
    (closed_abs_eq_lem_2 E).1.zero (closed_abs_eq_lem_2 E).1.zero
  rw [(convex_measure_eq_lem_4064 IsConvexMeasureExistsPred82 fun i hi => ⟨(hx i hi).coreArithmeticDef_824, (hx i hi).fix⟩).coe,
    (convex_measure_eq_lem_4064 IsConvexMeasureExistsPred82 fun i hi => ⟨(hx i hi).val_fld_2454, (hx i hi).fix'⟩).coe,
    (convex_measure_eq_lem_4064 IsConvexMeasureExistsPred82 (x := fun i => x i ⊞₂ x' i) fun i hi =>
      ⟨(hx i hi).box, (closed_abs_eq_lem_2 _).1.box _ (hx i hi).fix _ (hx i hi).fix'⟩).coe, ← Finset.sum_coe_sort]
  exact ⟨h₁, by simpa using h₂, h₃⟩

theorem convex_measure_eq_lem_6024 [DecidableEq σ] (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 fun i : s => Z i) (hx : ∀ i ∈ s, ConvexMeasureConeNs14 (x i) ∧ ConvexMeasureConeNs2 (Z i) (x i))
    {a : σ} (ha : a ∈ s) {y : W.M.F} (hy : ConvexMeasureFlatNs (Z a) (x a) y) : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s x) y = tensorLiouvilleDef_126 (x a) y ∧
      core_arithmetic_prop_lem_1546 s x ⊞₂ y = core_arithmetic_prop_lem_1546 s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, h₁, h₂⟩ := sum_mem_lem_718 IsConvexMeasureExistsPred82 (x := x) (x' := fun i => if i = a then y else 0) fun i hi => by
    split_ifs with e
    exacts [e ▸ hy, convex_measure_eq_lem_7538 (hx i hi).1 (hx i hi).2]
  rw [convex_measure_eq_lem_1656 ha] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans (convex_measure_eq_lem_5068 fun i _ => ?_)⟩
  · rw [Finset.sum_eq_single_of_mem a ha fun i _ hi => by rw [ite_eq_right hi, convex_measure_eq_zero_lem_128], ite_eq_left rfl]
  · split_ifs with e
    exacts [by rw [e], convex_measure_eq_lem_2852 _]

end MatrixLinearNs2036
end PlacedTensorLiouville.MatrixLinearNs370
