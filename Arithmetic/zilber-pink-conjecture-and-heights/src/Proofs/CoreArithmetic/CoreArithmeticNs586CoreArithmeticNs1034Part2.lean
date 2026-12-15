module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs586CoreArithmetic924

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

structure CoreArithmeticNs1034 (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma core_arithmetic_le_lem_4288 {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (CoreArithmeticNs1034 T η) :=
  ⟨{ H := fun t => decide (T / 2 ≤ t.1)
     φ := fun t => ⟨if T / 2 ≤ t.1 then t.1 - T / 2 else t.1, by have := t.2; split_ifs <;> omega⟩
     inj := fun t t' h1 h2 => by
       have := t.2; have := t'.2
       ext
       (by_cases a : T / 2 ≤ t.1 <;> by_cases b : T / 2 ≤ t'.1 <;> simp_all [Fin.ext_iff]); omega }⟩

abbrev coreArithmeticDef_1572 (T η : ℕ) := BitHypercube T × BitHypercube η
abbrev PureShimura (T η : ℕ) := BitHypercube T × F × BitHypercube η
def tensorLiouvilleDef_16 {η : ℕ} (n : F × BitHypercube η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma abs_lt_lem_328 {η : ℕ} : Function.Injective (tensorLiouvilleDef_16 (η := η)) := fun _ _ h =>
  Prod.ext (congrFun h none) (funext fun t => congrFun h (some t))
lemma core_arithmetic_eq_lem_1580 {T : ℕ} (a b : BitHypercube T) : a + b + b = a :=
  funext fun t => CharTwo.add_cancel_right (a t) (b t)

namespace CoreArithmeticNs1034
variable {T η : ℕ} {WittSubspaceNs754 : Type} (G : CoreArithmeticNs1034 T η)

def mvpolyPolyDef_12 (s : Bool) (d : BitHypercube η) : BitHypercube T := fun t => if G.H t = s then d (G.φ t) else 0
def poly_tot_deg_mem_of_mvpoly_lem (s : Bool) (g : BitHypercube T) : BitHypercube η := matrix_linear_eq_lem_120 (G.H · = s) G.φ g
def IsCoreArithmeticIffPred60 (s : Bool) (m : coreArithmeticDef_1572 T η → BitHypercube η) (i : coreArithmeticDef_1572 T η) : BitHypercube η := m i + G.poly_tot_deg_mem_of_mvpoly_lem s i.1
def mid (m : coreArithmeticDef_1572 T η → BitHypercube η) (i : coreArithmeticDef_1572 T η) : BitHypercube T := i.1 + G.mvpolyPolyDef_12 false (G.IsCoreArithmeticIffPred60 false m i)
def core_arithmetic_mem_lem_2 (m : Bool → coreArithmeticDef_1572 T η → BitHypercube η) (s : Bool) (i : coreArithmeticDef_1572 T η) : BitHypercube T := cond s (G.mid (m false) i) i.1
def coreArithmeticDef_94 (m : Bool → coreArithmeticDef_1572 T η → BitHypercube η) (s : Bool) (i : coreArithmeticDef_1572 T η) : BitHypercube T := G.core_arithmetic_mem_lem_2 m s i + G.mvpolyPolyDef_12 s (G.IsCoreArithmeticIffPred60 s (m s) i)
def artinGaloisDef_450 (c : coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F) (m : Bool → coreArithmeticDef_1572 T η → BitHypercube η) (s : Bool) (i : coreArithmeticDef_1572 T η) : PureShimura T η :=
  (G.core_arithmetic_mem_lem_2 m s i, coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 s (m s) i)
def matrix_linear_prop_of_val_lem_8 (c : coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F) (m : Bool → coreArithmeticDef_1572 T η → BitHypercube η) (s : Bool) : PureShimura T η → Option (Bool × Fin η) → F :=
  matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (G.artinGaloisDef_450 c m s) fun i =>
    coreArithmeticDef_1540 (IsCoreArithmeticEqPred1324 (cond s (G.IsCoreArithmeticIffPred60 false (m false) i) i.2) (lead c (G.IsCoreArithmeticIffPred60 true (m true)) i))
def coreArithmeticDef_2076 {V : Type} (s : Bool) (u : PureShimura T η → V) (g : BitHypercube T) (n : F × BitHypercube η) : V := u (g + G.mvpolyPolyDef_12 s n.2, n)

variable {G} {c : coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F} {m : Bool → coreArithmeticDef_1572 T η → BitHypercube η}

lemma core_arithmetic_eq_lem_15478 {s : Bool} {t : Fin T} (h : G.H t = s) (g : BitHypercube T) : G.poly_tot_deg_mem_of_mvpoly_lem s g (G.φ t) = g t :=
  core_arithmetic_exists_lem_282 (fun _ _ hi hj e => G.inj _ _ (hi.trans hj.symm) e) h
lemma core_arithmetic_eq_lem_7062 {s : Bool} {g g' : BitHypercube T} (h : ∀ t, G.H t = s → g t = g' t) : G.poly_tot_deg_mem_of_mvpoly_lem s g = G.poly_tot_deg_mem_of_mvpoly_lem s g' := by
  funext d; unfold poly_tot_deg_mem_of_mvpoly_lem matrix_linear_eq_lem_120; split_ifs with hx
  · exact h _ hx.choose_spec.1
  · rfl
lemma core_arithmetic_eq_lem_7170 (m : coreArithmeticDef_1572 T η → BitHypercube η) (i : coreArithmeticDef_1572 T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, mvpolyPolyDef_12, IsCoreArithmeticIffPred60, Pi.add_apply]
  split_ifs with h
  · rw [core_arithmetic_eq_lem_15478 h]; generalize i.1 t = x; generalize m i (G.φ t) = y; revert x y; decide
  · exact add_zero _
lemma core_arithmetic_eq_lem_8762 (i : coreArithmeticDef_1572 T η) (t : Fin T) : G.coreArithmeticDef_94 m true i t = m (G.H t) i (G.φ t) := by
  change G.mid (m false) i t + G.mvpolyPolyDef_12 true (G.IsCoreArithmeticIffPred60 true (m true) i) t = _
  rw [core_arithmetic_eq_lem_7170]
  cases hH : G.H t
  · simp [mvpolyPolyDef_12, hH]
  · simp only [mvpolyPolyDef_12, hH, IsCoreArithmeticIffPred60, Pi.add_apply, core_arithmetic_eq_lem_15478 hH, Bool.true_eq_false, ite_false, ite_true]
    generalize i.1 t = x; generalize m true i (G.φ t) = y; revert x y; decide
lemma core_arithmetic_eq_lem_7122 {V : Type} (s : Bool) (u : PureShimura T η → V) (i : coreArithmeticDef_1572 T η) :
    G.coreArithmeticDef_2076 s u (G.coreArithmeticDef_94 m s i) (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 s (m s) i) = u (G.artinGaloisDef_450 c m s i) := by
  simp only [coreArithmeticDef_2076, coreArithmeticDef_94, artinGaloisDef_450, core_arithmetic_eq_lem_1580]
lemma core_arithmetic_iff_lem_460 (s : Bool) (i : coreArithmeticDef_1572 T η) (g : BitHypercube T) (n : F × BitHypercube η) : G.artinGaloisDef_450 c m s i = (g + G.mvpolyPolyDef_12 s n.2, n) ↔
    G.coreArithmeticDef_94 m s i = g ∧ (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 s (m s) i) = n := by
  constructor
  · intro h
    have h2 : (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 s (m s) i) = n := congrArg Prod.snd h
    have h1 : G.core_arithmetic_mem_lem_2 m s i = g + G.mvpolyPolyDef_12 s n.2 := congrArg Prod.fst h
    refine ⟨?_, h2⟩
    subst h2
    simp only [coreArithmeticDef_94, h1, core_arithmetic_eq_lem_1580]
  · rintro ⟨rfl, rfl⟩
    simp only [artinGaloisDef_450, coreArithmeticDef_94, core_arithmetic_eq_lem_1580]

lemma core_arithmetic_eq_lem_14602 {m : coreArithmeticDef_1572 T η → BitHypercube η} (h : WittSubspaceNs1054 c Prod.fst m) : WittSubspaceNs1054 c (G.mid m) (G.IsCoreArithmeticIffPred60 false m) := by
  intro i j a b e1 e2 matrix_linear_eq_lem_9940
  have h1 : i.1 = j.1 := by
    unfold mid at e1; rw [matrix_linear_eq_lem_9940] at e1; exact add_right_cancel e1
  refine h i j a b h1 e2 ?_
  unfold IsCoreArithmeticIffPred60 at matrix_linear_eq_lem_9940; rw [h1] at matrix_linear_eq_lem_9940; exact add_right_cancel matrix_linear_eq_lem_9940

structure ConvexMeasureSitesNs2 (G : CoreArithmeticNs1034 T η) (c : coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F) (m : Bool → coreArithmeticDef_1572 T η → BitHypercube η) : Prop where
  coreArithmeticDef_2282 : ∀ s i, ConvexMeasureNs1594 c i → m s (submoduleDef_14 c i) = m s i
  names : ∀ s, WittSubspaceNs1054 c (G.core_arithmetic_mem_lem_2 m s) (m s)

lemma ConvexMeasureSitesNs2.core_arithmetic_eq_lem_18408 (h : G.ConvexMeasureSitesNs2 c m) (s : Bool) (i j : coreArithmeticDef_1572 T η) (a : ConvexMeasureNs1594 c i) (b : ConvexMeasureNs1594 c j)
    (e : G.artinGaloisDef_450 c m s i = G.artinGaloisDef_450 c m s j) : i = j := by
  simp only [artinGaloisDef_450, Prod.mk.injEq] at e
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := e
  have hp : G.poly_tot_deg_mem_of_mvpoly_lem s i.1 = G.poly_tot_deg_mem_of_mvpoly_lem s j.1 := core_arithmetic_eq_lem_7062 fun t ht => by
    cases s
    · exact congrFun e1 t
    · have := congrFun e1 t
      simpa [core_arithmetic_mem_lem_2, core_arithmetic_eq_lem_7170, ht] using this
  refine h.names s i j a b e1 e2 ?_
  unfold IsCoreArithmeticIffPred60 at matrix_linear_eq_lem_9940; rw [hp] at matrix_linear_eq_lem_9940; exact add_right_cancel matrix_linear_eq_lem_9940

lemma core_arithmetic_eq_zero_lem_42 {V : Type} [Zero V] (h : convexMeasureDef_100 c) (ok : G.ConvexMeasureSitesNs2 c m) (v : coreArithmeticDef_1572 T η → V) (u : Bool → PureShimura T η → V) :
    ((∀ s p, G.matrix_linear_prop_of_val_lem_8 c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, IsCombinatoricsGraphExistsPred22 (fun n => Sum.elim (fun n : F × BitHypercube η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.matrix_linear_prop_of_val_lem_8 c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim tensorLiouvilleDef_16 fun n => tensorLiouvilleDef_16 (0, fun t => G.matrix_linear_prop_of_val_lem_8 c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, IsCombinatoricsGraphExistsPred22 (fun n => Sum.elim (fun n => G.coreArithmeticDef_2076 false (G.matrix_linear_prop_of_val_lem_8 c m false) g n none)
          (fun n => G.matrix_linear_prop_of_val_lem_8 c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim tensorLiouvilleDef_16 fun n => tensorLiouvilleDef_16 (n.1, fun t => G.matrix_linear_prop_of_val_lem_8 c m true (g, n) (some (false, t))))
        (Sum.elim (G.coreArithmeticDef_2076 false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, IsCombinatoricsGraphExistsPred22 (fun n : (F × BitHypercube η) ⊕ F × BitHypercube η =>
          Sum.elim (fun _ => 0) (fun n => G.coreArithmeticDef_2076 true (G.matrix_linear_prop_of_val_lem_8 c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim tensorLiouvilleDef_16 fun n => tensorLiouvilleDef_16 (0, fun t => G.coreArithmeticDef_2076 true (G.matrix_linear_prop_of_val_lem_8 c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.coreArithmeticDef_2076 true (u true) g))) ↔
    (∀ s, u s = matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (G.artinGaloisDef_450 c m s) v) ∧ ∀ i, ConvexMeasureNs1594 c i → v i = v (submoduleDef_14 c i) := by
  have fl : ∀ s p, G.matrix_linear_prop_of_val_lem_8 c m s p none = 1 ↔ ∃ i, ConvexMeasureNs1594 c i ∧ G.artinGaloisDef_450 c m s i = p := fun s p => by
    unfold CoreArithmeticNs1034.matrix_linear_prop_of_val_lem_8; exact core_arithmetic_iff_lem_66 (v := fun i => coreArithmeticDef_1540 (IsCoreArithmeticEqPred1324 (cond s (G.IsCoreArithmeticIffPred60 false (m false) i) i.2)
      (lead c (G.IsCoreArithmeticIffPred60 true (m true)) i))) (fun i => rfl) p
  have core_arithmetic_eq_lem_4396 : ∀ s i, ConvexMeasureNs1594 c i → G.matrix_linear_prop_of_val_lem_8 c m s (G.artinGaloisDef_450 c m s i) =
      coreArithmeticDef_1540 (IsCoreArithmeticEqPred1324 (cond s (G.IsCoreArithmeticIffPred60 false (m false) i) i.2) (lead c (G.IsCoreArithmeticIffPred60 true (m true)) i)) := fun s i a => by
    unfold CoreArithmeticNs1034.matrix_linear_prop_of_val_lem_8; exact core_arithmetic_exists_lem_282 (fun i j a b e => ok.core_arithmetic_eq_lem_18408 s i j a b e) a
  have fr : ∀ s g n, G.coreArithmeticDef_2076 s (G.matrix_linear_prop_of_val_lem_8 c m s) g n none = 1 ↔
      ∃ i, ConvexMeasureNs1594 c i ∧ G.coreArithmeticDef_94 m s i = g ∧ (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 s (m s) i) = n := fun s g n => by
    show G.matrix_linear_prop_of_val_lem_8 c m s (g + G.mvpolyPolyDef_12 s n.2, n) none = 1 ↔ _
    rw [fl]; simp only [core_arithmetic_iff_lem_460]
  have fs : ∀ s g n, G.matrix_linear_prop_of_val_lem_8 c m s (g, n) none = 1 ↔
      ∃ i, ConvexMeasureNs1594 c i ∧ G.core_arithmetic_mem_lem_2 m s i = g ∧ (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 s (m s) i) = n := fun s g n => by
    rw [fl]; simp only [artinGaloisDef_450, Prod.mk.injEq]
  have det : ∀ s i j, ConvexMeasureNs1594 c i → ConvexMeasureNs1594 c j → G.coreArithmeticDef_94 m s i = G.coreArithmeticDef_94 m s j → coreArithmeticDef_256 c i = coreArithmeticDef_256 c j →
      G.IsCoreArithmeticIffPred60 s (m s) i = G.IsCoreArithmeticIffPred60 s (m s) j → i = j := fun s i j a b e1 e2 matrix_linear_eq_lem_9940 => ok.core_arithmetic_eq_lem_18408 s i j a b <| by
    have hj : G.artinGaloisDef_450 c m s j = (G.coreArithmeticDef_94 m s j + G.mvpolyPolyDef_12 s (G.IsCoreArithmeticIffPred60 s (m s) j), (coreArithmeticDef_256 c j, G.IsCoreArithmeticIffPred60 s (m s) j)) :=
      (core_arithmetic_iff_lem_460 s j _ _).2 ⟨rfl, rfl⟩
    rw [hj]; exact (core_arithmetic_iff_lem_460 s i _ (coreArithmeticDef_256 c j, G.IsCoreArithmeticIffPred60 s (m s) j)).2 ⟨e1, by rw [e2, matrix_linear_eq_lem_9940]⟩
  have mvs : ∀ s, u s = matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (G.artinGaloisDef_450 c m s) v ↔ (∀ i, ConvexMeasureNs1594 c i → u s (G.artinGaloisDef_450 c m s i) = v i) ∧
      ∀ p, (¬ ∃ i, ConvexMeasureNs1594 c i ∧ G.artinGaloisDef_450 c m s i = p) → u s p = 0 := fun s =>
    core_arithmetic_iff_lem_804 (fun i j a b e => ok.core_arithmetic_eq_lem_18408 s i j a b e)
  have abelianHeightsDef_526 : ∀ i, G.coreArithmeticDef_2076 false (u false) (G.coreArithmeticDef_94 m false i) (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 false (m false) i) =
      u false (G.artinGaloisDef_450 c m false i) := fun i => core_arithmetic_eq_lem_7122 false (u false) i
  have r1 : ∀ i, G.coreArithmeticDef_2076 true (u true) (G.coreArithmeticDef_94 m true i) (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 true (m true) i) =
      u true (G.artinGaloisDef_450 c m true i) := fun i => core_arithmetic_eq_lem_7122 true (u true) i
  have hB := core_arithmetic_eq_lem_25244 (ac := ConvexMeasureNs1594 c) Prod.fst (fun i : coreArithmeticDef_1572 T η => ((0 : F), i.2))
    (fun i => (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 false (m false) i))
    (fa := fun g n => if n.1 = 0 then c (g, n.2) (.inl true) else 0) (fb := fun g n => G.matrix_linear_prop_of_val_lem_8 c m false (g, n) none)
    (ta := fun _ => tensorLiouvilleDef_16) (tb := fun g n => tensorLiouvilleDef_16 (0, fun t => G.matrix_linear_prop_of_val_lem_8 c m false (g, n) (some (false, t))))
    (va := fun g n => v (g, n.2)) (vb := fun g n => u false (g, n))
    (fun g n => by
      obtain ⟨r, k⟩ := n
      simp only [Prod.mk.injEq]
      split_ifs with hr
      · subst hr; exact ⟨fun e => ⟨(g, k), e, rfl, rfl, rfl⟩, by rintro ⟨i, a, rfl, -, rfl⟩; exact a⟩
      · exact ⟨fun e => absurd e (by decide), by rintro ⟨i, a, -, h0, -⟩; exact absurd h0.symm hr⟩)
    (fun g n => fs false g n)
    (fun i a => by
      show tensorLiouvilleDef_16 (0, fun t => G.matrix_linear_prop_of_val_lem_8 c m false (G.artinGaloisDef_450 c m false i) (some (false, t))) = tensorLiouvilleDef_16 (0, i.2)
      rw [core_arithmetic_eq_lem_4396 false i a]; rfl)
    (fun i j _ _ e1 e2 => Prod.ext e1 (Prod.ext_iff.1 (abs_lt_lem_328 e2)).2)
  have hC := core_arithmetic_eq_lem_25244 (ac := ConvexMeasureNs1594 c) (fun i => G.coreArithmeticDef_94 m false i) (fun i => (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 false (m false) i))
    (fun i => (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 true (m true) i))
    (fa := fun g n => G.coreArithmeticDef_2076 false (G.matrix_linear_prop_of_val_lem_8 c m false) g n none) (fb := fun g n => G.matrix_linear_prop_of_val_lem_8 c m true (g, n) none)
    (ta := fun _ => tensorLiouvilleDef_16) (tb := fun g n => tensorLiouvilleDef_16 (n.1, fun t => G.matrix_linear_prop_of_val_lem_8 c m true (g, n) (some (false, t))))
    (va := fun g => G.coreArithmeticDef_2076 false (u false) g) (vb := fun g n => u true (g, n))
    (fun g n => fr false g n) (fun g n => fs true g n)
    (fun i a => by
      show tensorLiouvilleDef_16 (coreArithmeticDef_256 c i, fun t => G.matrix_linear_prop_of_val_lem_8 c m true (G.artinGaloisDef_450 c m true i) (some (false, t))) = _
      rw [core_arithmetic_eq_lem_4396 true i a]; rfl)
    (fun i j a b e1 e2 => by
      have e := abs_lt_lem_328 e2
      exact core_arithmetic_eq_lem_14602 (ok.names false) i j a b e1 (congrArg Prod.fst e) (congrArg Prod.snd e))
  have hD := core_arithmetic_prop_lem_3090 h (fun i => G.coreArithmeticDef_94 m true i) (fun i => G.IsCoreArithmeticIffPred60 true (m true) i)
    (fun i => tensorLiouvilleDef_16 (0, G.IsCoreArithmeticIffPred60 true (m true) i))
    (fb := fun g n => G.coreArithmeticDef_2076 true (G.matrix_linear_prop_of_val_lem_8 c m true) g n none) (ta := fun _ => tensorLiouvilleDef_16)
    (tb := fun g n => tensorLiouvilleDef_16 (0, fun t => G.coreArithmeticDef_2076 true (G.matrix_linear_prop_of_val_lem_8 c m true) g n (some (true, t))))
    (va := fun _ _ => (0 : V)) (vb := fun g => G.coreArithmeticDef_2076 true (u true) g)
    (fun g n => fr true g n)
    (fun i a => funext fun t => by rw [core_arithmetic_eq_lem_8762, core_arithmetic_eq_lem_8762, ok.coreArithmeticDef_2282 _ i a])
    (fun i a => by
      show tensorLiouvilleDef_16 (0, fun t => G.coreArithmeticDef_2076 true (G.matrix_linear_prop_of_val_lem_8 c m true) (G.coreArithmeticDef_94 m true i) (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 true (m true) i)
        (some (true, t))) = _
      rw [core_arithmetic_eq_lem_7122, core_arithmetic_eq_lem_4396 true i a]
      simp only [lead, coreArithmeticDef_1540, IsCoreArithmeticEqPred1324, Option.elim, Bool.cond_true]
      split_ifs
      rfl)
    (fun i j a b e1 e2 matrix_linear_eq_lem_9940 => det true i j a b e1 e2 (congrArg Prod.snd (abs_lt_lem_328 matrix_linear_eq_lem_9940)))
  refine (and_congr_right' (and_congr hB (and_congr hC hD))).trans ?_
  constructor
  · rintro ⟨hA, hb, hc, hd⟩
    have linear_recurrence_eq_lem_96 : ∀ i, ConvexMeasureNs1594 c i → u false (G.artinGaloisDef_450 c m false i) = v i := fun i a => (hb i a).symm
    have f1 : ∀ i, ConvexMeasureNs1594 c i → u true (G.artinGaloisDef_450 c m true i) = v i := fun i a =>
      (hc i a).symm.trans ((abelianHeightsDef_526 i).trans (linear_recurrence_eq_lem_96 i a))
    refine ⟨fun s => (mvs s).2 ⟨?_, fun p hp => hA s p fun e => hp ((fl s p).1 e)⟩, fun i a => ?_⟩
    · cases s
      · exact linear_recurrence_eq_lem_96
      · exact f1
    · exact (f1 i a).symm.trans ((r1 i).symm.trans ((hd i a).trans ((r1 _).trans (f1 _ (core_arithmetic_ne_lem_54 h a)))))
  · rintro ⟨hu, core_arithmetic_eq_lem_15176⟩
    have E : ∀ s i, ConvexMeasureNs1594 c i → u s (G.artinGaloisDef_450 c m s i) = v i := fun s => ((mvs s).1 (hu s)).1
    refine ⟨fun s p hp => ((mvs s).1 (hu s)).2 p fun e => hp ((fl s p).2 e), fun i a => (E false i a).symm,
      fun i a => (abelianHeightsDef_526 i).trans ((E false i a).trans (E true i a).symm), fun i a => ?_⟩
    exact (r1 i).trans ((E true i a).trans ((core_arithmetic_eq_lem_15176 i a).trans ((E true _ (core_arithmetic_ne_lem_54 h a)).symm.trans (r1 _).symm)))

end CoreArithmeticNs1034

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
