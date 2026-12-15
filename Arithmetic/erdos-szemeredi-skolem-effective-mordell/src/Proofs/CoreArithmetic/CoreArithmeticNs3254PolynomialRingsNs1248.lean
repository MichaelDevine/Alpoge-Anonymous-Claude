module

public import Proofs.CombinatoricsGraph.PlaquetteModelsCombinatoricsGraph322

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev PolynomialRingsNs1248 (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev combinatoricsGraphDef_198 (x : ℕ) := Bool × Fin (x + 2)
abbrev MatrixLinearNs2044 (x : ℕ) := PolynomialRingsNs1248 x ⊕ combinatoricsGraphDef_198 x
abbrev MatrixLinearNs192 (x w : ℕ) := MatrixLinearNs2044 x ⊕ PolynomialRingsNs1248 x × Fin w
abbrev CoreArithmeticNs2606 (x w : ℕ) := Bool → (MatrixLinearNs192 x w ⊕ (CoreArithmeticNs1946 x w ⊕ PolynomialRingsNs1658 x w) ⊕ Bool × CoreArithmeticNs1946 x w → F) → ConvexMeasureNs1494
abbrev ConvexMeasureNs1100 (J T : Type) (x w : ℕ) := (J × combinatoricsGraphDef_322 (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev coreArithmeticDef_1692 (J WittSubspaceNs754 T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ WittSubspaceNs754) ⊕ J × CoreArithmeticNs1946 c w) ⊕ ConvexMeasureNs1100 J T x w → F) → ConvexMeasureNs1494

variable {x w : ℕ} {J WittSubspaceNs754 T L : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype T] [Fintype L]
  (A : CoreArithmeticNs2606 x w) (PolynomialRingsNs2010 : coreArithmeticDef_1692 J WittSubspaceNs754 T x w) (measurableDef_2 : WittSubspaceNs754 ↪ T) (em : MatrixLinearNs2044 x ↪ Fin w) (c : J → Bool ⊕ WittSubspaceNs754 → F)

def IsCoreArithmeticEqPred2136 (t : Bool × L → F) : ConvexMeasureNs1494 := propIndicator (∀ k, t (false, k) = t (true, k))
def coreArithmeticDef_926 (b : J → F) (p : J × (Bool ⊕ WittSubspaceNs754)) : F := p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def coreArithmeticDef_72 (u : J → MatrixLinearNs192 x w → F) (o : Option (PolynomialRingsNs1248 x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r))) (c p.1 (.inl false)))
    (Function.extend measurableDef_2 (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def val_exists_lem (c : Bool ⊕ WittSubspaceNs754 → F) (u : MatrixLinearNs192 x w → F) (σ : PolynomialRingsNs1658 x w → F) (y : CoreArithmeticNs1946 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F) : ConvexMeasureNs1494 :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * IsCoreArithmeticEqPred2136 t
  else propIndicator (u = 0 ∧ σ = 0) * IsCoreArithmeticEqPred2136 t
def mvpoly_poly_eq_lem_4 (m : J → MatrixLinearNs2044 x → F) (σ : J → PolynomialRingsNs1658 x w → F) (κ : combinatoricsGraphDef_198 x) (y : ConvexMeasureNs1100 J T x w → F) : ConvexMeasureNs1494 :=
  PolynomialRingsNs2010 κ.2 (Sum.elim (Sum.elim (coreArithmeticDef_926 c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def coreArithmeticDef_2282 : J → J := (core_arithmetic_eq_lem_90 c).choose
def CoreArithmeticNs42 (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def CombinatoricsGraphNs422 : Prop := ∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ core_arithmetic_eq_lem_15176 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * core_arithmetic_eq_lem_15176 a
def CombinatoricsGraphNs858 : Prop := ∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def IsCoreArithmeticIffPred36 (act : F) (m : MatrixLinearNs2044 x → F) : Prop := (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  core_arithmetic_eq_lem_15176 (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * core_arithmetic_eq_lem_15176 fun r => m (.inl r)

lemma core_arithmetic_iff_lem_12 {a : F} : a ≠ 1 ↔ a = 0 := by revert a; decide
lemma core_arithmetic_iff_lem_406 (h : convexMeasureDef_100 c) : MatrixLinearNs92 c (coreArithmeticDef_2282 c) := (core_arithmetic_eq_lem_90 c).choose_spec h

variable {A c} {π : J → J}
lemma core_arithmetic_iff_lem_964 (h : MatrixLinearNs92 c π) (j) : π (π j) = j ∧ (π j = j → CoreArithmeticNs42 c j) ∧ (π j ≠ j → (CoreArithmeticNs42 c (π j) ↔ ¬ CoreArithmeticNs42 c j)) := by
  have := h j; have := h (π j); have := @core_arithmetic_iff_lem_12 _ (c j (.inl false)); have := @core_arithmetic_iff_lem_12 _ (c (π j) (.inl false))
  grind [CoreArithmeticNs42]
lemma core_arithmetic_ne_lem_134 (h : MatrixLinearNs92 c π) {j} (n : π j ≠ j) (a : CoreArithmeticNs42 c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have := h j; have := h (π j); grind [CoreArithmeticNs42]
lemma core_arithmetic_ne_lem_114 (h : MatrixLinearNs92 c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := fun o => ((h j).2.2 o).1 (by rw [n])
lemma core_arithmetic_iff_lem_162 (h : MatrixLinearNs92 c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 :=
  ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma core_arithmetic_iff_lem_512 (h : MatrixLinearNs92 c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    convexMeasureDef_100 (fun j k => coreArithmeticDef_926 c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, IsCoreArithmeticEqPred4 (fun j k => coreArithmeticDef_926 c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k :=
  h.core_arithmetic_prop_lem_12 _ (fun i m => ⟨not_not.1 fun o => core_arithmetic_iff_lem_12.2 ((a i).1 o) m, (a i).2.symm.trans m⟩) (fun _ => rfl)
    fun _ _ => .rfl
lemma core_arithmetic_iff_lem_698 (h : MatrixLinearNs92 c π) (y : J → L → F) :
    (∀ i j, IsCoreArithmeticEqPred4 c i j → ∀ k, y i k = y j k) ↔ ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k :=
  (h.core_arithmetic_prop_lem_12 c (fun _ a => ⟨a, core_arithmetic_iff_lem_162 h a⟩) (fun _ => rfl) fun _ _ => .rfl).2 y

lemma coreArithmeticDef_100 (h1 : CombinatoricsGraphNs422 A) {c : Bool ⊕ WittSubspaceNs754 → F} {u σ y t} (h : val_exists_lem A c u σ y t ≠ 0) :
    IsCoreArithmeticIffPred36 (c (.inl true)) (fun k => u (.inl k)) ∧ (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  have k := fun b => h1 b ((u ∘ .inl) ∘ .inl) ((u ∘ .inl) ∘ .inr) (u ∘ .inr) y σ t
  simp only [Sum.elim_comp_inl_inr] at k
  unfold val_exists_lem at h
  split_ifs at h with a
  · exact ⟨⟨(absurd a ·), (k _ h).2.2⟩, (k _ h).1, (k _ h).2.1⟩
  · have k := k _ (left_ne_zero_of_mul h)
    exact ⟨⟨(absurd a ·), k.2.2⟩, k.1, k.2.1⟩
  · obtain ⟨rfl, rfl⟩ := prod_eq_lem_388 (left_ne_zero_of_mul h)
    simp [IsCoreArithmeticIffPred36, wt, core_arithmetic_eq_lem_15176, funext_iff]

lemma prod_eq_lem_330 {u : J → MatrixLinearNs192 x w → F} (z : ∀ j, IsCoreArithmeticIffPred36 (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, CoreArithmeticInjNs2 (coreArithmeticDef_72 measurableDef_2 em c u o) = propIndicator (convexMeasureDef_100 c ∧ ∀ j, u j = u (coreArithmeticDef_2282 c j)) := by
  simp only [CoreArithmeticInjNs2, prod_eq_lem_438, Option.forall]
  refine core_arithmetic_eq_lem_7614 (and_assoc.trans (and_congr (by simp only [convexMeasureDef_100, IsCoreArithmeticEqPred4, coreArithmeticDef_72, Sum.elim_inl, Sum.elim_inr, cont_le_lem_6]; rfl)
    .rfl) |>.trans (and_congr_right fun v => ?_))
  have h := core_arithmetic_iff_lem_406 c v
  generalize coreArithmeticDef_2282 c = π at h
  have k := fun o a => h.core_arithmetic_prop_lem_12 (V := Fin w) (fun j k => coreArithmeticDef_72 measurableDef_2 em c u o (j, .inl k)) a
    (fun _ => rfl) fun i j => cont_le_lem_6 measurableDef_2 (fun k => c i (.inr k)) fun k => c j (.inr k)
  have linear_recurrence_eq_lem_476 : (∀ i j, IsCoreArithmeticEqPred4 (fun j k => coreArithmeticDef_72 measurableDef_2 em c u none (j, .inl k)) i j →
      ∀ k, coreArithmeticDef_72 measurableDef_2 em c u none (i, .inr k) = coreArithmeticDef_72 measurableDef_2 em c u none (j, .inr k)) ↔
      ∀ i k, u i (.inl k) = u (π i) (.inl k) := by
    refine ((k none fun i a => ⟨a, core_arithmetic_iff_lem_162 h a⟩).2 _).trans (forall_congr' fun i => ⟨fun e => ?_, fun e _ => ?_⟩)
    · by_cases a : c i (.inl true) = 1
      exacts [(cont_le_lem_6 em _ _).1 (e a), by rw [(h i).2.1 a]; exact fun _ => rfl]
    · exact (cont_le_lem_6 em _ _).2 e
  rw [linear_recurrence_eq_lem_476]
  have linear_recurrence_eq_lem_486 := fun (e : ∀ i k, u i (.inl k) = u (π i) (.inl k)) r => k (some r) fun i a =>
    ⟨not_not.1 fun o => core_arithmetic_iff_lem_12.2 (congrFun ((z i).1.1 o) (.inl r)) a, (e i (.inl r)).symm.trans a⟩
  refine ⟨fun ⟨e, H⟩ i => funext ?_, fun H => ?_⟩
  · rintro (q | ⟨r, q⟩)
    · exact e i q
    by_cases a : u i (.inl (.inl r)) = 1
    · exact ((linear_recurrence_eq_lem_486 e r).2 _).1 (H _).2 i a _
    · exact ((z i).2 _ _ (core_arithmetic_iff_lem_12.1 a)).trans ((z _).2 _ _ ((e i _).symm.trans (core_arithmetic_iff_lem_12.1 a))).symm
  · have e : ∀ i k, u i (.inl k) = u (π i) (.inl k) := fun i k => congrFun (H i) _
    exact ⟨e, fun r => ⟨(linear_recurrence_eq_lem_486 e r).1, ((linear_recurrence_eq_lem_486 e r).2 _).2 fun i _ _ => congrFun (H i) _⟩⟩

lemma core_arithmetic_iff_lem_268 (h : MatrixLinearNs92 c π) {m : J → MatrixLinearNs2044 x → F} (z : ∀ j, IsCoreArithmeticIffPred36 (c j (.inl true)) (m j)) (e : ∀ j, m j = m (π j))
    (κ : combinatoricsGraphDef_198 x) : convexMeasureDef_100 (fun j k => coreArithmeticDef_926 c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, IsCoreArithmeticEqPred4 (fun j k => coreArithmeticDef_926 c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k :=
  core_arithmetic_iff_lem_512 h fun j => ⟨fun o => congrFun ((z j).1 o) _, congrFun (e j) _⟩

lemma core_arithmetic_eq_lem_24104 (h : MatrixLinearNs92 c π) {m : J → MatrixLinearNs2044 x → F} {σ : J → PolynomialRingsNs1658 x w → F} (z : ∀ j, IsCoreArithmeticIffPred36 (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔ ∀ κ : combinatoricsGraphDef_198 x, ∀ i j, IsCoreArithmeticEqPred4 (fun j k => coreArithmeticDef_926 c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  have k := fun κ : combinatoricsGraphDef_198 x => (core_arithmetic_iff_lem_268 (L := CoreArithmeticNs1946 κ.2 w) h z e κ).2 fun j k => σ j (κ.1, ⟨κ.2, k⟩)
  refine ⟨fun H κ => (k κ).2 fun i _ _ => congrFun (H i) _, fun H i => funext fun p => ?_⟩
  by_cases a : m i (.inr (p.1, p.2.1)) = 1
  · exact (k _).1 (H _) i a _
  · exact (z' _ _ _ _ (core_arithmetic_iff_lem_12.1 a)).trans (z' _ _ _ _ ((congrFun (e i) _).symm.trans (core_arithmetic_iff_lem_12.1 a))).symm

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
