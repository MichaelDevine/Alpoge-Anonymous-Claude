module

public import Proofs.CombinatoricsGraph.PlaquetteModelsCombinatoricsGraph322Part2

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
def coreArithmeticDef_926 (b : J → F) (p : J × (Bool ⊕ WittSubspaceNs754)) : F :=
  p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def coreArithmeticDef_72 (u : J → MatrixLinearNs192 x w → F) (o : Option (PolynomialRingsNs1248 x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r)))
      (c p.1 (.inl false)))
    (Function.extend measurableDef_2 (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def val_exists_lem (c : Bool ⊕ WittSubspaceNs754 → F) (u : MatrixLinearNs192 x w → F) (σ : PolynomialRingsNs1658 x w → F)
    (y : CoreArithmeticNs1946 x w → F) (t : Bool × CoreArithmeticNs1946 x w → F) : ConvexMeasureNs1494 :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * IsCoreArithmeticEqPred2136 t
  else propIndicator (u = 0 ∧ σ = 0) * IsCoreArithmeticEqPred2136 t
def mvpoly_poly_eq_lem_4 (m : J → MatrixLinearNs2044 x → F) (σ : J → PolynomialRingsNs1658 x w → F) (κ : combinatoricsGraphDef_198 x) (y : ConvexMeasureNs1100 J T x w → F) : ConvexMeasureNs1494 :=
  PolynomialRingsNs2010 κ.2 (Sum.elim (Sum.elim (coreArithmeticDef_926 c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def coreArithmeticDef_2282 : J → J := (core_arithmetic_eq_lem_90 c).choose
def CoreArithmeticNs42 (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def CombinatoricsGraphNs422 : Prop := ∀ b a m θ y σ t,
    A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ core_arithmetic_eq_lem_15176 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * core_arithmetic_eq_lem_15176 a
def CombinatoricsGraphNs858 : Prop := ∀ u y t t',
  A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def IsCoreArithmeticIffPred36 (act : F) (m : MatrixLinearNs2044 x → F) : Prop :=
  (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  core_arithmetic_eq_lem_15176 (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * core_arithmetic_eq_lem_15176 fun r => m (.inl r)

lemma core_arithmetic_iff_lem_12 {a : F} : a ≠ 1 ↔ a = 0 := by
  revert a; decide
lemma core_arithmetic_iff_lem_406 (h : convexMeasureDef_100 c) : MatrixLinearNs92 c (coreArithmeticDef_2282 c) := by
  exact (core_arithmetic_eq_lem_90 c).choose_spec h

variable {A c} {π : J → J}
lemma core_arithmetic_iff_lem_964 (h : MatrixLinearNs92 c π) (j) :
    π (π j) = j ∧ (π j = j → CoreArithmeticNs42 c j) ∧ (π j ≠ j → (CoreArithmeticNs42 c (π j) ↔ ¬ CoreArithmeticNs42 c j)) := by
  refine ⟨(h j).1, fun e a => (((h j).2.2 a).1 (by rw [e])).elim, fun n => ?_⟩
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  simp only [CoreArithmeticNs42, a1, ((m _).2 (.inr rfl)).2.1, true_implies]
  revert d; generalize c j (.inl false) = p, c (π j) (.inl false) = q; revert p q; decide
lemma core_arithmetic_ne_lem_134 (h : MatrixLinearNs92 c π) {j} (n : π j ≠ j) (a : CoreArithmeticNs42 c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  exact ⟨a1, a a1, ((m _).2 (.inr rfl)).2.1, fun e => d (by rw [a a1, e])⟩
lemma core_arithmetic_ne_lem_114 (h : MatrixLinearNs92 c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := by
  exact fun a => ((h j).2.2 a).1 (by rw [n])
lemma core_arithmetic_iff_lem_162 (h : MatrixLinearNs92 c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 := by
  exact ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma core_arithmetic_iff_lem_512 (h : MatrixLinearNs92 c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    convexMeasureDef_100 (fun j k => coreArithmeticDef_926 c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, IsCoreArithmeticEqPred4 (fun j k => coreArithmeticDef_926 c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k := by
  refine h.core_arithmetic_prop_lem_12 _ (fun i e => ?_) (fun _ => rfl) fun _ _ => Iff.rfl
  change b i = 1 at e
  exact ⟨by_contra fun n => by simp [(a i).1 n] at e, (a i).2.symm.trans e⟩
lemma core_arithmetic_iff_lem_698 (h : MatrixLinearNs92 c π) (y : J → L → F) :
    (∀ i j, IsCoreArithmeticEqPred4 c i j → ∀ k, y i k = y j k) ↔
      ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k := by
  exact (h.core_arithmetic_prop_lem_12 c (fun _ e => ⟨e, core_arithmetic_iff_lem_162 h e⟩) (fun _ => rfl) fun _ _ => Iff.rfl).2 y

lemma coreArithmeticDef_100 (h1 : CombinatoricsGraphNs422 A) {c : Bool ⊕ WittSubspaceNs754 → F} {u σ y t} (h : val_exists_lem A c u σ y t ≠ 0) :
    IsCoreArithmeticIffPred36 (c (.inl true)) (fun k => u (.inl k)) ∧
    (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  unfold val_exists_lem at h
  split_ifs at h with h₁ h₂
  on_goal 3 =>
    obtain ⟨rfl, rfl⟩ := PlaquetteModels.prod_eq_lem_388 (left_ne_zero_of_mul h)
    simp [IsCoreArithmeticIffPred36, core_arithmetic_eq_lem_15176, wt, funext_iff]
  on_goal 2 => replace h := left_ne_zero_of_mul h
  all_goals
    rw [← Sum.elim_comp_inl_inr u, ← Sum.elim_comp_inl_inr (u ∘ _)] at h
    have S := h1 _ _ _ _ y σ t h
    exact ⟨⟨(absurd h₁ ·), S.2.2.1, S.2.2.2⟩, S.1, S.2.1⟩

lemma prod_eq_lem_330 {u : J → MatrixLinearNs192 x w → F} (z : ∀ j, IsCoreArithmeticIffPred36 (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, CoreArithmeticInjNs2 (coreArithmeticDef_72 measurableDef_2 em c u o) = propIndicator (convexMeasureDef_100 c ∧ ∀ j, u j = u (coreArithmeticDef_2282 c j)) := by
  have S := fun π (hI : MatrixLinearNs92 c π) o
      (hm : ∀ r, o = some r → ∀ i, u i (.inl (.inl r)) = u (π i) (.inl (.inl r))) =>
    hI.core_arithmetic_prop_lem_12 (V := Fin w) (fun j k => coreArithmeticDef_72 measurableDef_2 em c u o (j, .inl k)) (fun i a => by
      rcases o with _ | r
      exacts [⟨a, core_arithmetic_iff_lem_162 hI a⟩, ⟨by_contra fun n => core_arithmetic_iff_lem_12.2 (congrFun ((z i).1.1 n) (.inl r)) a,
        (hm r rfl i).symm.trans a⟩])
      (fun _ => rfl) fun i j => cont_le_lem_6 measurableDef_2 (c i ∘ Sum.inr) (c j ∘ Sum.inr)
  simp only [CoreArithmeticInjNs2, prod_eq_lem_438]
  refine core_arithmetic_eq_lem_7614 ⟨fun H => ?_, fun ⟨core_arithmetic_eq_lem_15176, hu⟩ o => ?_⟩
  · have core_arithmetic_eq_lem_15176 : convexMeasureDef_100 c := by simpa [convexMeasureDef_100, IsCoreArithmeticEqPred4, coreArithmeticDef_72, cont_le_lem_6] using (H none).1
    have hI := core_arithmetic_iff_lem_406 c            core_arithmetic_eq_lem_15176
    have hm : ∀ j k, u j (.inl k) = u (coreArithmeticDef_2282 c j) (.inl k) := fun j k => by
      by_cases a : c j (.inl true) = 1
      · exact (cont_le_lem_6 em (u j ∘ Sum.inl) (u (coreArithmeticDef_2282 c j) ∘ Sum.inl)).1
          (((S _ hI none fun _ => nofun).2 _).1 (H none).2 j a) k
      · rw [(hI j).2.1 a]
    refine ⟨core_arithmetic_eq_lem_15176, fun j => funext ?_⟩
    rintro (k | ⟨r, i⟩)
    · exact hm j k
    by_cases b : u j (.inl (.inl r)) = 1
    · exact ((S _ hI _ fun _ e i => by cases e; exact hm i _).2 _).1 (H (some r)).2 j b i
    · rw [(z j).2 r i (core_arithmetic_iff_lem_12.1 b), (z _).2 r i (core_arithmetic_iff_lem_12.1 (by rwa [hm] at b))]
  · have T := S _ (core_arithmetic_iff_lem_406 c core_arithmetic_eq_lem_15176) o fun _ _ i => congrFun (hu i) _
    exact ⟨T.1, (T.2 _).2 fun i _ k => by simp [coreArithmeticDef_72, hu i]⟩

lemma core_arithmetic_iff_lem_268 (h : MatrixLinearNs92 c π) {m : J → MatrixLinearNs2044 x → F} (z : ∀ j, IsCoreArithmeticIffPred36 (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (π j))
    (κ : combinatoricsGraphDef_198 x) : convexMeasureDef_100 (fun j k => coreArithmeticDef_926 c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, IsCoreArithmeticEqPred4 (fun j k => coreArithmeticDef_926 c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k := by
  exact core_arithmetic_iff_lem_512 h fun j => ⟨fun n => by simp [(z j).1 n], congrFun (e j) _⟩

lemma core_arithmetic_eq_lem_24104 (h : MatrixLinearNs92 c π) {m : J → MatrixLinearNs2044 x → F} {σ : J → PolynomialRingsNs1658 x w → F}
    (z : ∀ j, IsCoreArithmeticIffPred36 (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔
    ∀ κ : combinatoricsGraphDef_198 x, ∀ i j, IsCoreArithmeticEqPred4 (fun j k => coreArithmeticDef_926 c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  refine ⟨fun H κ => ((core_arithmetic_iff_lem_268 h z e κ).2 _).2 fun i _ k => congrFun (H i) _,
    fun H j => funext fun ⟨b, c, k⟩ => ?_⟩
  by_cases a : m j (.inr (b, c)) = 1
  · exact ((core_arithmetic_iff_lem_268 h z e (b, c)).2 _).1 (H (b, c)) j a k
  · rw [z' j b c k (core_arithmetic_iff_lem_12.1 a), z' _ b c k (core_arithmetic_iff_lem_12.1 (by rwa [e j] at a))]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
