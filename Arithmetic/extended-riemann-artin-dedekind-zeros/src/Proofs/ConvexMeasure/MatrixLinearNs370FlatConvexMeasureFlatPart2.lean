module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

namespace MatrixLinearNs2036

section Flat

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ τ : Type} {s t : Finset σ}
  {u v : σ → X}

def ConvexMeasureFlatNs2 (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, CoreArithmeticNs488 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem convex_measure_eq_zero_lem_830 (u : σ → X) : core_arithmetic_prop_lem_1546 ∅ u = 0 := by
  simp [core_arithmetic_prop_lem_1546]

theorem convex_measure_mem_lem_64 (a : σ) (u : σ → X) : core_arithmetic_prop_lem_1546 {a} u = u a := by
  simp [core_arithmetic_prop_lem_1546, convex_measure_eq_lem_2852]

theorem convex_measure_eq_lem_5068 (h : ∀ i ∈ s, u i = v i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v := by
  exact congrArg (List.foldr box 0) (List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi))

theorem ConvexMeasureFlatNs2.mono (h : ConvexMeasureFlatNs2 s u) (ht : t ⊆ s) : ConvexMeasureFlatNs2 t u := by
  obtain ⟨K, hK, hu⟩ := h; exact ⟨K, hK, fun i hi => hu i (ht hi)⟩

theorem ConvexMeasureFlatNs2.matrix_linear_prop_lem_14 [DecidableEq σ] {a : σ} (h : ConvexMeasureFlatNs2 (insert a s) u) (ha : a ∉ s) :
    core_arithmetic_prop_lem_1546 (insert a s) u = u a ⊞₂ core_arithmetic_prop_lem_1546 s u := by
  obtain ⟨_, hK, hu⟩ := h; exact convex_measure_eq_lem_5106 hK ha hu

theorem ConvexMeasureFlatNs2.erase [DecidableEq σ] {a : σ} (h : ConvexMeasureFlatNs2 s u) (ha : a ∈ s) :
    core_arithmetic_prop_lem_1546 s u = u a ⊞₂ core_arithmetic_prop_lem_1546 (s.erase a) u := by
  have hs := Finset.insert_erase ha
  rw [← ConvexMeasureFlatNs2.matrix_linear_prop_lem_14 (hs.symm ▸ h) (Finset.notMem_erase a s), hs]

theorem ConvexMeasureFlatNs2.convex_measure_eq_lem_3348 [DecidableEq σ] {a b : σ} (h : ConvexMeasureFlatNs2 s u) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : core_arithmetic_prop_lem_1546 s u = (u a ⊞₂ u b) ⊞₂ core_arithmetic_prop_lem_1546 ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (s.erase_subset a)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨K, hK, hu⟩ := h
  exact (hK.convex_measure_eq_lem_18 (hu a ha) (hu b hb) (ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 ⟨hK.zero, hK.smul, hK.box⟩ fun i hi =>
    hu i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm

theorem ConvexMeasureFlatNs2.map {s : Finset τ} (e : τ ↪ σ) (h : ConvexMeasureFlatNs2 (s.map e) u) :
    core_arithmetic_prop_lem_1546 (s.map e) u = core_arithmetic_prop_lem_1546 s (u ∘ e) := by
  classical
  obtain ⟨K, hK, hu⟩ := h
  induction s using Finset.induction_on with
  | empty => simp [core_arithmetic_prop_lem_1546]
  | insert a s ha ih =>
    simp only [Finset.map_insert, Finset.mem_insert, forall_eq_or_imp] at hu ⊢
    rw [convex_measure_eq_lem_5106 hK (by simpa using ha) (by simpa using hu), ih hu.2,
      convex_measure_eq_lem_5106 hK ha (by simpa using hu)]; rfl

theorem ConvexMeasureFlatNs2.coe (h : ConvexMeasureFlatNs2 s u) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (.subtype (· ∈ s)) = s := by ext; simp
  have := ConvexMeasureFlatNs2.map (.subtype (· ∈ s)) (s := Finset.univ) (u := u) (by rwa [e])
  rwa [e] at this

theorem convex_measure_eq_lem_1656 [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) :
    core_arithmetic_prop_lem_1546 s (fun i => if i = a then y else 0) = y := by
  suffices ∀ l : List σ, l.Nodup →
      (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = if a ∈ l then y else 0 by
    simp [core_arithmetic_prop_lem_1546, this _ s.nodup_toList, ha]
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.mp hl).2]
    by_cases hi : i = a <;> simp_all [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438, eq_comm]

end Flat

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {σ Γ : Type} {Z : σ → towerBound → Γ} {s : Finset σ}
  {x x' : σ → W.M.F}

theorem combinatorics_graph_eq_lem_170 : ConvexMeasureConeNs14 (0 : W.M.F) := fun p _ => by rw [convex_measure_eq_zero_lem_578]

structure ConvexMeasureFlatNs (E : towerBound → Γ) (x x' : W.M.F) : Prop where
  coreArithmeticDef_824 : ConvexMeasureConeNs14 x
  val_fld_2454 : ConvexMeasureConeNs14 x'
  box : ConvexMeasureConeNs14 (x ⊞₂ x')
  fix : ConvexMeasureConeNs2 E x
  fix' : ConvexMeasureConeNs2 E x'

theorem ConvexMeasureFlatNs.symm {E : towerBound → Γ} {x x' : W.M.F} (h : ConvexMeasureFlatNs E x x') : ConvexMeasureFlatNs E x' x :=
  ⟨h.val_fld_2454, h.coreArithmeticDef_824, convex_measure_eq_lem_5090 x x' ▸ h.box, h.fix', h.fix⟩

theorem convex_measure_eq_lem_7538 {E : towerBound → Γ} {x : W.M.F} (h : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 E x) : ConvexMeasureFlatNs E x 0 :=
  ⟨h, combinatorics_graph_eq_lem_170, by rwa [convex_measure_eq_lem_2852], hx, fun g _ => convex_measure_eq_zero_lem_972 g⟩

theorem convex_measure_mem_lem_460 {E : towerBound → Γ} {x : W.M.F} (h : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 E x) : ConvexMeasureFlatNs E x x := by
  refine ⟨h, h, fun p hp => ?_, hx, hx⟩
  rw [← one_smul NNReal x, convex_measure_mem_lem_142, one_add_one_eq_two, convex_measure_eq_lem_1146]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h p hp)

variable [W.IsDense]

theorem convex_measure_eq_lem_4064 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 fun i : s => Z i)
    (hx : ∀ i ∈ s, ConvexMeasureConeNs14 (x i) ∧ ConvexMeasureConeNs2 (Z i) (x i)) : ConvexMeasureFlatNs2 s x := by
  obtain ⟨C, hC, hmem, -⟩ := convex_measure_mem_lem_294 IsConvexMeasureExistsPred82 (x := fun i : s => x i) fun i => hx i i.2
  exact ⟨C, hC, fun i hi => hmem ⟨i, hi⟩⟩

private theorem convex_measure_eq_lem_1208 [DecidableEq σ] {Z : σ → towerBound → Γ} {s t : Finset σ} {a : σ}
    (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 fun i : s => Z i) (primeSpectrumIdealPrimeDef : t ⊆ s) (ha : a ∈ s) (hat : a ∉ t) :
    Indep (Z a) (fun ω (i : t) => Z i ω) := by
  obtain ⟨g, I, hI, h_lin_indep_not_hyp⟩ := IsConvexMeasureExistsPred82.disjoint_exists_lem_48
  have e : ∀ {Δ : Type} (Y : towerBound → Δ), convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Y) = Y := fun Y => by
    simpa using CombinatoricsGraphNs104.convex_measure_eq_lem_930 g⁻¹ Y
  have h := (convex_measure_prop_of_disjoint_lem_2 (h_lin_indep_not_hyp ⟨a, ha⟩) (Z' := convex_measure_eq_lem_1760 g fun ω (i : t) => Z i ω)
    (I' := t.attach.biUnion fun i => I ⟨i, primeSpectrumIdealPrimeDef i.2⟩) (fun x y hxy => funext fun i =>
      h_lin_indep_not_hyp ⟨i, primeSpectrumIdealPrimeDef i.2⟩ fun n hn => hxy n (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨i, by simp, hn⟩))
    ((Finset.disjoint_biUnion_right _ _ _).2 fun i _ => hI fun h => hat (by
      have := congrArg Subtype.val h; simp only at this; exact this ▸ i.2))).convex_measure_eq_lem_1760 g⁻¹
  rwa [e, e] at h

omit [W.IsDense] in
private theorem artin_galois_eq_lem_2052 {t : Finset σ} {x : σ → W.M.F} (hx : ∀ i ∈ t, ConvexMeasureConeNs2 (Z i) (x i)) :
    ConvexMeasureConeNs2 (fun ω (i : t) => Z i ω) (core_arithmetic_prop_lem_1546 t x) := fun g hg => by
  rw [abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun i hi => hx i hi g (funext fun ω => congrFun (congrFun hg ω) ⟨i, hi⟩)

theorem sum_mem_lem_718 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 fun i : s => Z i) (hx : ∀ i ∈ s, ConvexMeasureFlatNs (Z i) (x i) (x' i)) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s x) ∧ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s x) (core_arithmetic_prop_lem_1546 s x') = ∑ i ∈ s, tensorLiouvilleDef_126 (x i) (x' i) ∧
      core_arithmetic_prop_lem_1546 s x ⊞₂ core_arithmetic_prop_lem_1546 s x' = core_arithmetic_prop_lem_1546 s fun i => x i ⊞₂ x' i := by
  classical
  have F := fun (y : σ → W.M.F) (hy : ∀ i ∈ s, ConvexMeasureConeNs14 (y i) ∧ ConvexMeasureConeNs2 (Z i) (y i)) =>
    convex_measure_eq_lem_4064 IsConvexMeasureExistsPred82 hy
  have F₁ := F x fun i hi => ⟨(hx i hi).coreArithmeticDef_824, (hx i hi).fix⟩
  have F₂ := F x' fun i hi => ⟨(hx i hi).val_fld_2454, (hx i hi).fix'⟩
  have F₃ := F (fun i => x i ⊞₂ x' i) fun i hi => ⟨(hx i hi).box, fun g hg => by
    rw [convex_measure_eq_lem_3814, (hx i hi).fix g hg, (hx i hi).fix' g hg]⟩
  suffices h : ∀ t ⊆ s, ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 t x) ∧ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 t x) (core_arithmetic_prop_lem_1546 t x') = ∑ i ∈ t, tensorLiouvilleDef_126 (x i) (x' i) ∧
      core_arithmetic_prop_lem_1546 t x ⊞₂ core_arithmetic_prop_lem_1546 t x' = core_arithmetic_prop_lem_1546 t fun i => x i ⊞₂ x' i from h s subset_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => simpa [convex_measure_eq_zero_lem_830, convex_measure_eq_zero_lem_128, convex_measure_eq_lem_2852] using combinatorics_graph_eq_lem_170 (W := W)
  | insert a t hat ih =>
    intro hsub
    have primeSpectrumIdealPrimeDef := (Finset.subset_insert a t).trans hsub
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx a (hsub (Finset.mem_insert_self a t))
    obtain ⟨core_arithmetic_prop_lem_2620, hip, prod_prop_lem⟩ := ih primeSpectrumIdealPrimeDef
    have hind := convex_measure_eq_lem_1208 IsConvexMeasureExistsPred82 primeSpectrumIdealPrimeDef (hsub (Finset.mem_insert_self a t)) hat
    have hfix := artin_galois_eq_lem_2052 (Z := Z) fun i hi => (hx i (primeSpectrumIdealPrimeDef hi)).fix
    obtain ⟨-, h_eq_hyp_8524, h_step_hyp_8178⟩ := convex_measure_eq_lem_7626 hind h₁ h₂ h₃ h₄ h₅ hfix
      (artin_galois_eq_lem_2052 (Z := Z) fun i hi => (hx i (primeSpectrumIdealPrimeDef hi)).fix')
    rw [(F₁.mono hsub).matrix_linear_prop_lem_14 hat, (F₂.mono hsub).matrix_linear_prop_lem_14 hat, (F₃.mono hsub).matrix_linear_prop_lem_14 hat,
      Finset.sum_insert hat, h_eq_hyp_8524, h_step_hyp_8178, hip, prod_prop_lem]
    exact ⟨(convex_measure_eq_lem_350 hind h₁ h₄ hfix).2 core_arithmetic_prop_lem_2620, rfl, rfl⟩

theorem convex_measure_eq_lem_6024 [DecidableEq σ] (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 fun i : s => Z i)
    (hx : ∀ i ∈ s, ConvexMeasureConeNs14 (x i) ∧ ConvexMeasureConeNs2 (Z i) (x i)) {a : σ} (ha : a ∈ s) {y : W.M.F}
    (hy : ConvexMeasureFlatNs (Z a) (x a) y) : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s x) y = tensorLiouvilleDef_126 (x a) y ∧
      core_arithmetic_prop_lem_1546 s x ⊞₂ y = core_arithmetic_prop_lem_1546 s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, hip, prod_prop_lem⟩ := sum_mem_lem_718 IsConvexMeasureExistsPred82 (x' := fun i => if i = a then y else 0) fun i hi => by
    by_cases h : i = a
    · subst h; simpa using hy
    · simpa [h] using convex_measure_eq_lem_7538 (E := Z i) (hx i hi).1 (hx i hi).2
  rw [convex_measure_eq_lem_1656 ha y] at hip prod_prop_lem
  refine ⟨hip.trans ?_, prod_prop_lem.trans ?_⟩
  · simp [apply_ite, convex_measure_eq_zero_lem_128, ha]
  · congr 1
    funext i
    by_cases h : i = a <;> simp [h, convex_measure_eq_lem_2852]

end MatrixLinearNs2036

end PlacedTensorLiouville.MatrixLinearNs370
