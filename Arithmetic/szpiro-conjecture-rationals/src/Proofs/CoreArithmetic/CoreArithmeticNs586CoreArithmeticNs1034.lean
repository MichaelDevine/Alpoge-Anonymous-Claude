module

public import Proofs.CoreArithmetic.CoreArithmeticNs586CoreArithmetic924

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

lemma core_arithmetic_le_lem_4288 {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (CoreArithmeticNs1034 T η) := by
  refine ⟨⟨fun t => decide (T / 2 ≤ t), fun t => ⟨if T / 2 ≤ t then t - T / 2 else t, ?_⟩, fun t t' e e' => ?_⟩⟩
  · split_ifs <;> omega
  · simp only [decide_eq_decide, Fin.mk.injEq] at e e'
    apply Fin.ext
    split_ifs at e' <;> omega

abbrev coreArithmeticDef_1572 (T η : ℕ) := BitHypercube T × BitHypercube η
abbrev PureShimura (T η : ℕ) := BitHypercube T × F × BitHypercube η
def tensorLiouvilleDef_16 {η : ℕ} (n : F × BitHypercube η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma abs_lt_lem_328 {η : ℕ} : Function.Injective (tensorLiouvilleDef_16 (η := η)) := fun n n' e =>
  Prod.ext (congrFun e none) (funext fun t => congrFun e (some t))
lemma core_arithmetic_eq_lem_1580 {T : ℕ} (a b : BitHypercube T) : a + b + b = a := by
  ext t
  simp [add_assoc, CharTwo.add_self_eq_zero]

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
  core_arithmetic_exists_lem_282 (ac := (G.H · = s)) (fun a b ha hb => G.inj a b (ha.trans hb.symm)) h
lemma core_arithmetic_eq_lem_7062 {s : Bool} {g g' : BitHypercube T} (h : ∀ t, G.H t = s → g t = g' t) : G.poly_tot_deg_mem_of_mvpoly_lem s g = G.poly_tot_deg_mem_of_mvpoly_lem s g' := by
  funext r
  unfold poly_tot_deg_mem_of_mvpoly_lem matrix_linear_eq_lem_120
  split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]
lemma core_arithmetic_eq_lem_7170 (m : coreArithmeticDef_1572 T η → BitHypercube η) (i : coreArithmeticDef_1572 T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, mvpolyPolyDef_12, IsCoreArithmeticIffPred60, Pi.add_apply]
  split_ifs with h
  · rw [core_arithmetic_eq_lem_15478 h, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero _
lemma core_arithmetic_eq_lem_8762 (i : coreArithmeticDef_1572 T η) (t : Fin T) : G.coreArithmeticDef_94 m true i t = m (G.H t) i (G.φ t) := by
  simp only [coreArithmeticDef_94, core_arithmetic_mem_lem_2, Bool.cond_true, Pi.add_apply, core_arithmetic_eq_lem_7170, mvpolyPolyDef_12, IsCoreArithmeticIffPred60]
  cases h : G.H t
  · simp
  · simp [core_arithmetic_eq_lem_15478 h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero]
lemma core_arithmetic_eq_lem_7122 {V : Type} (s : Bool) (u : PureShimura T η → V) (i : coreArithmeticDef_1572 T η) :
    G.coreArithmeticDef_2076 s u (G.coreArithmeticDef_94 m s i) (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 s (m s) i) = u (G.artinGaloisDef_450 c m s i) := by
  rw [coreArithmeticDef_2076, coreArithmeticDef_94, core_arithmetic_eq_lem_1580, artinGaloisDef_450]
lemma core_arithmetic_iff_lem_460 (s : Bool) (i : coreArithmeticDef_1572 T η) (g : BitHypercube T) (n : F × BitHypercube η) : G.artinGaloisDef_450 c m s i = (g + G.mvpolyPolyDef_12 s n.2, n) ↔
    G.coreArithmeticDef_94 m s i = g ∧ (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 s (m s) i) = n := by
  rw [artinGaloisDef_450, Prod.mk.injEq]
  refine and_congr_left ?_
  rintro rfl
  exact ⟨fun e => by rw [coreArithmeticDef_94, e, core_arithmetic_eq_lem_1580], by rintro rfl; rw [coreArithmeticDef_94, core_arithmetic_eq_lem_1580]⟩

lemma core_arithmetic_eq_lem_14602 {m : coreArithmeticDef_1572 T η → BitHypercube η} (h : WittSubspaceNs1054 c Prod.fst m) : WittSubspaceNs1054 c (G.mid m) (G.IsCoreArithmeticIffPred60 false m) := by
  intro i j a b e r d
  rw [mid, mid, d, add_left_inj] at e
  rw [IsCoreArithmeticIffPred60, IsCoreArithmeticIffPred60, e, add_left_inj] at d
  exact h i j a b e r d

structure ConvexMeasureSitesNs2 (G : CoreArithmeticNs1034 T η) (c : coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F) (m : Bool → coreArithmeticDef_1572 T η → BitHypercube η) : Prop where
  coreArithmeticDef_2282 : ∀ s i, ConvexMeasureNs1594 c i → m s (submoduleDef_14 c i) = m s i
  names : ∀ s, WittSubspaceNs1054 c (G.core_arithmetic_mem_lem_2 m s) (m s)

lemma ConvexMeasureSitesNs2.core_arithmetic_eq_lem_18408 (h : G.ConvexMeasureSitesNs2 c m) (s : Bool) (i j : coreArithmeticDef_1572 T η) (a : ConvexMeasureNs1594 c i) (b : ConvexMeasureNs1594 c j)
    (e : G.artinGaloisDef_450 c m s i = G.artinGaloisDef_450 c m s j) : i = j := by
  simp only [artinGaloisDef_450, Prod.mk.injEq] at e
  refine h.names s i j a b e.1 e.2.1 ?_
  have : G.poly_tot_deg_mem_of_mvpoly_lem s i.1 = G.poly_tot_deg_mem_of_mvpoly_lem s j.1 := core_arithmetic_eq_lem_7062 fun t ht => by
    have := congrFun e.1 t
    cases s
    · exact this
    · simpa [core_arithmetic_mem_lem_2, core_arithmetic_eq_lem_7170, ht] using this
  simpa only [IsCoreArithmeticIffPred60, this, add_left_inj] using e.2.2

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
  have fl : ∀ s p, G.matrix_linear_prop_of_val_lem_8 c m s p none = 1 ↔ ∃ i, ConvexMeasureNs1594 c i ∧ G.artinGaloisDef_450 c m s i = p :=
    fun s => core_arithmetic_iff_lem_66 (r := none) fun _ => rfl
  have fr : ∀ s g n, G.coreArithmeticDef_2076 s (G.matrix_linear_prop_of_val_lem_8 c m s) g n none = 1 ↔
      ∃ i, ConvexMeasureNs1594 c i ∧ G.coreArithmeticDef_94 m s i = g ∧ (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [core_arithmetic_iff_lem_460])
  have fs : ∀ s g n, G.matrix_linear_prop_of_val_lem_8 c m s (g, n) none = 1 ↔ ∃ i, ConvexMeasureNs1594 c i ∧ G.core_arithmetic_mem_lem_2 m s i = g ∧ (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [artinGaloisDef_450, Prod.mk.injEq])
  have core_arithmetic_eq_lem_4396 : ∀ s i, ConvexMeasureNs1594 c i → G.matrix_linear_prop_of_val_lem_8 c m s (G.artinGaloisDef_450 c m s i) = _ := fun s i a => core_arithmetic_exists_lem_282 (ok.core_arithmetic_eq_lem_18408 s) a
  have nm : ∀ s i j, ConvexMeasureNs1594 c i → ConvexMeasureNs1594 c j → G.coreArithmeticDef_94 m s i = G.coreArithmeticDef_94 m s j →
      (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 s (m s) i) = (coreArithmeticDef_256 c j, G.IsCoreArithmeticIffPred60 s (m s) j) → i = j := fun s i j a b e e' =>
    ok.core_arithmetic_eq_lem_18408 s i j a b (((core_arithmetic_iff_lem_460 s i _ _).2 ⟨e, e'⟩).trans ((core_arithmetic_iff_lem_460 s j _ _).2 ⟨rfl, rfl⟩).symm)
  rw [core_arithmetic_prop_lem_3090 h (G.coreArithmeticDef_94 m true) (G.IsCoreArithmeticIffPred60 true (m true)) (fun i => tensorLiouvilleDef_16 (0, G.IsCoreArithmeticIffPred60 true (m true) i)) (fr true),
    core_arithmetic_eq_lem_25244 (ac := ConvexMeasureNs1594 c) (G.coreArithmeticDef_94 m false) (fun i => (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 false (m false) i))
      (fun i => (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 true (m true) i)) (fr false) (fs true),
    core_arithmetic_eq_lem_25244 (ac := ConvexMeasureNs1594 c) Prod.fst (fun i => (0, i.2)) (fun i => (coreArithmeticDef_256 c i, G.IsCoreArithmeticIffPred60 false (m false) i)) ?_ (fs false)]
  · simp only [ne_eq, fl, core_arithmetic_eq_lem_7122, core_arithmetic_iff_lem_804 (ok.core_arithmetic_eq_lem_18408 _), forall_and]
    constructor
    · rintro ⟨z, e1, e2, matrix_linear_eq_lem_9940⟩
      have k : ∀ i, ConvexMeasureNs1594 c i → u true (G.artinGaloisDef_450 c m true i) = v i := fun i a => ((e1 i a).trans (e2 i a)).symm
      refine ⟨⟨?_, z⟩, fun i a => (k i a).symm.trans ((matrix_linear_eq_lem_9940 i a).trans (k _ (core_arithmetic_ne_lem_54 h a)))⟩
      rintro (_ | _) i a
      exacts [(e1 i a).symm, k i a]
    · rintro ⟨⟨k, z⟩, e⟩
      exact ⟨z, fun i a => (k false i a).symm, fun i a => (k false i a).trans (k true i a).symm,
        fun i a => (k true i a).trans ((e i a).trans (k true _ (core_arithmetic_ne_lem_54 h a)).symm)⟩
  · exact fun i a => congrArg (fun w => tensorLiouvilleDef_16 (0, w)) (funext fun t => congrFun (core_arithmetic_eq_lem_4396 false i a) (some (false, t)))
  · exact fun i j _ _ e e' => Prod.ext e (Prod.mk.inj (abs_lt_lem_328 e')).2
  · rintro g ⟨ρ, n⟩
    refine ⟨fun a => ?_, by rintro ⟨i, a, rfl, ⟨⟩⟩; simpa using a⟩
    by_cases r : ρ = 0
    · exact ⟨(g, n), by simpa [r] using a, rfl, by rw [r]⟩
    · simp [r] at a
  · exact fun i a => congrArg (fun w => tensorLiouvilleDef_16 (coreArithmeticDef_256 c i, w)) (funext fun t => congrFun (core_arithmetic_eq_lem_4396 true i a) (some (false, t)))
  · exact fun i j a b e e' => nm false i j a b e (abs_lt_lem_328 e')
  · exact fun i a => funext fun t => by rw [core_arithmetic_eq_lem_8762, core_arithmetic_eq_lem_8762, ok.coreArithmeticDef_2282 _ i a]
  · intro i a
    rw [core_arithmetic_eq_lem_7122, core_arithmetic_eq_lem_4396 true i a]
    simp only [lead, ite_eq_left a]
    rfl
  · exact fun i j a b e r d => nm true i j a b e (Prod.ext r (Prod.mk.inj (abs_lt_lem_328 d)).2)

end CoreArithmeticNs1034

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
