module

public import Proofs.Finset.FinsetCardOption22

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs1120
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

structure AuxStruct92 (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma aux_nonempty_lem_71 {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (AuxStruct92 T η) := by
  refine ⟨⟨fun t => decide (T / 2 ≤ t), fun t => ⟨if T / 2 ≤ t then t - T / 2 else t, ?_⟩, fun t t' e e' => ?_⟩⟩
  · split_ifs <;> omega
  · simp only [decide_eq_decide, Fin.mk.injEq] at e e'
    apply Fin.ext
    split_ifs at e' <;> omega

abbrev aux_sym_5880 (T η : ℕ) := zmodDef T × zmodDef η
abbrev aux_sym_6671 (T η : ℕ) := zmodDef T × F × zmodDef η
def aux_sym_293 {η : ℕ} (n : F × zmodDef η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma aux_lem_21362 {η : ℕ} : Function.Injective (aux_sym_293 (η := η)) := fun n n' e =>
  Prod.ext (congrFun e none) (funext fun t => congrFun e (some t))
lemma aux_sym_932 {T : ℕ} (a b : zmodDef T) : a + b + b = a := by
  ext t
  simp [add_assoc, CharTwo.add_self_eq_zero]

namespace AuxStruct92
variable {T η : ℕ} {AuxStruct224 : Type} (G : AuxStruct92 T η)

def aux_sym_76 (s : Bool) (d : zmodDef η) : zmodDef T := fun t => if G.H t = s then d (G.φ t) else 0
def aux_decl_365 (s : Bool) (g : zmodDef T) : zmodDef η := aux_sym_192 (G.H · = s) G.φ g
def aux_sym_6593 (s : Bool) (m : aux_sym_5880 T η → zmodDef η) (i : aux_sym_5880 T η) : zmodDef η := m i + G.aux_decl_365 s i.1
def mid (m : aux_sym_5880 T η → zmodDef η) (i : aux_sym_5880 T η) : zmodDef T := i.1 + G.aux_sym_76 false (G.aux_sym_6593 false m i)
def aux_decl_34 (m : Bool → aux_sym_5880 T η → zmodDef η) (s : Bool) (i : aux_sym_5880 T η) : zmodDef T := cond s (G.mid (m false) i) i.1
def aux_sym_331 (m : Bool → aux_sym_5880 T η → zmodDef η) (s : Bool) (i : aux_sym_5880 T η) : zmodDef T := G.aux_decl_34 m s i + G.aux_sym_76 s (G.aux_sym_6593 s (m s) i)
def aux_sym_2944 (c : aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F) (m : Bool → aux_sym_5880 T η → zmodDef η) (s : Bool) (i : aux_sym_5880 T η) : aux_sym_6671 T η :=
  (G.aux_decl_34 m s i, aux_sym_957 c i, G.aux_sym_6593 s (m s) i)
def aux_sym_6388 (c : aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F) (m : Bool → aux_sym_5880 T η → zmodDef η) (s : Bool) : aux_sym_6671 T η → Option (Bool × Fin η) → F :=
  aux_sym_192 (AuxStruct247 c) (G.aux_sym_2944 c m s) fun i =>
    optionDef_79 (aux_decl_685 (cond s (G.aux_sym_6593 false (m false) i) i.2) (lead c (G.aux_sym_6593 true (m true)) i))
def auxDef_9951 {V : Type} (s : Bool) (u : aux_sym_6671 T η → V) (g : zmodDef T) (n : F × zmodDef η) : V := u (g + G.aux_sym_76 s n.2, n)

variable {G} {c : aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F} {m : Bool → aux_sym_5880 T η → zmodDef η}

lemma aux_eq_lem_9991 {s : Bool} {t : Fin T} (h : G.H t = s) (g : zmodDef T) : G.aux_decl_365 s g (G.φ t) = g t :=
  aux_lem_6367 (ac := (G.H · = s)) (fun a b ha hb => G.inj a b (ha.trans hb.symm)) h
lemma aux_eq_lem_4601 {s : Bool} {g g' : zmodDef T} (h : ∀ t, G.H t = s → g t = g' t) : G.aux_decl_365 s g = G.aux_decl_365 s g' := by
  funext r
  unfold aux_decl_365 aux_sym_192
  split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]
lemma aux_eq_lem_4664 (m : aux_sym_5880 T η → zmodDef η) (i : aux_sym_5880 T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, aux_sym_76, aux_sym_6593, Pi.add_apply]
  split_ifs with h
  · rw [aux_eq_lem_9991 h, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero _
lemma aux_eq_lem_5629 (i : aux_sym_5880 T η) (t : Fin T) : G.aux_sym_331 m true i t = m (G.H t) i (G.φ t) := by
  simp only [aux_sym_331, aux_decl_34, Bool.cond_true, Pi.add_apply, aux_eq_lem_4664, aux_sym_76, aux_sym_6593]
  cases h : G.H t
  · simp
  · simp [aux_eq_lem_9991 h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero]
lemma aux_eq_lem_4635 {V : Type} (s : Bool) (u : aux_sym_6671 T η → V) (i : aux_sym_5880 T η) :
    G.auxDef_9951 s u (G.aux_sym_331 m s i) (aux_sym_957 c i, G.aux_sym_6593 s (m s) i) = u (G.aux_sym_2944 c m s i) := by
  rw [auxDef_9951, aux_sym_331, aux_sym_932, aux_sym_2944]
lemma aux_iff_lem_865 (s : Bool) (i : aux_sym_5880 T η) (g : zmodDef T) (n : F × zmodDef η) : G.aux_sym_2944 c m s i = (g + G.aux_sym_76 s n.2, n) ↔
    G.aux_sym_331 m s i = g ∧ (aux_sym_957 c i, G.aux_sym_6593 s (m s) i) = n := by
  rw [aux_sym_2944, Prod.mk.injEq]
  refine and_congr_left ?_
  rintro rfl
  exact ⟨fun e => by rw [aux_sym_331, e, aux_sym_932], by rintro rfl; rw [aux_sym_331, aux_sym_932]⟩

lemma aux_lem_18904 {m : aux_sym_5880 T η → zmodDef η} (h : AuxNs5963 c Prod.fst m) : AuxNs5963 c (G.mid m) (G.aux_sym_6593 false m) := by
  intro i j a b e r d
  rw [mid, mid, d, add_left_inj] at e
  rw [aux_sym_6593, aux_sym_6593, e, add_left_inj] at d
  exact h i j a b e r d

structure AuxNs149 (G : AuxStruct92 T η) (c : aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F) (m : Bool → aux_sym_5880 T η → zmodDef η) : Prop where
  aux_sym_8561 : ∀ s i, AuxStruct247 c i → m s (aux_decl_364 c i) = m s i
  names : ∀ s, AuxNs5963 c (G.aux_decl_34 m s) (m s)

lemma AuxNs149.aux_lem_23902 (h : G.AuxNs149 c m) (s : Bool) (i j : aux_sym_5880 T η) (a : AuxStruct247 c i) (b : AuxStruct247 c j)
    (e : G.aux_sym_2944 c m s i = G.aux_sym_2944 c m s j) : i = j := by
  simp only [aux_sym_2944, Prod.mk.injEq] at e
  refine h.names s i j a b e.1 e.2.1 ?_
  have : G.aux_decl_365 s i.1 = G.aux_decl_365 s j.1 := aux_eq_lem_4601 fun t ht => by
    have := congrFun e.1 t
    cases s
    · exact this
    · simpa [aux_decl_34, aux_eq_lem_4664, ht] using this
  simpa only [aux_sym_6593, this, add_left_inj] using e.2.2

lemma aux_iff_lem_113 {V : Type} [Zero V] (h : aux_sym_1152 c) (ok : G.AuxNs149 c m) (v : aux_sym_5880 T η → V) (u : Bool → aux_sym_6671 T η → V) :
    ((∀ s p, G.aux_sym_6388 c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, auxDef_5885 (fun n => Sum.elim (fun n : F × zmodDef η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.aux_sym_6388 c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim aux_sym_293 fun n => aux_sym_293 (0, fun t => G.aux_sym_6388 c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, auxDef_5885 (fun n => Sum.elim (fun n => G.auxDef_9951 false (G.aux_sym_6388 c m false) g n none)
          (fun n => G.aux_sym_6388 c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim aux_sym_293 fun n => aux_sym_293 (n.1, fun t => G.aux_sym_6388 c m true (g, n) (some (false, t))))
        (Sum.elim (G.auxDef_9951 false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, auxDef_5885 (fun n : (F × zmodDef η) ⊕ F × zmodDef η =>
          Sum.elim (fun _ => 0) (fun n => G.auxDef_9951 true (G.aux_sym_6388 c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim aux_sym_293 fun n => aux_sym_293 (0, fun t => G.auxDef_9951 true (G.aux_sym_6388 c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.auxDef_9951 true (u true) g))) ↔
    (∀ s, u s = aux_sym_192 (AuxStruct247 c) (G.aux_sym_2944 c m s) v) ∧ ∀ i, AuxStruct247 c i → v i = v (aux_decl_364 c i) := by
  have fl : ∀ s p, G.aux_sym_6388 c m s p none = 1 ↔ ∃ i, AuxStruct247 c i ∧ G.aux_sym_2944 c m s i = p :=
    fun s => aux_iff_lem_124 (r := none) fun _ => rfl
  have fr : ∀ s g n, G.auxDef_9951 s (G.aux_sym_6388 c m s) g n none = 1 ↔
      ∃ i, AuxStruct247 c i ∧ G.aux_sym_331 m s i = g ∧ (aux_sym_957 c i, G.aux_sym_6593 s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [aux_iff_lem_865])
  have fs : ∀ s g n, G.aux_sym_6388 c m s (g, n) none = 1 ↔ ∃ i, AuxStruct247 c i ∧ G.aux_decl_34 m s i = g ∧ (aux_sym_957 c i, G.aux_sym_6593 s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [aux_sym_2944, Prod.mk.injEq])
  have aux_sym_2072 : ∀ s i, AuxStruct247 c i → G.aux_sym_6388 c m s (G.aux_sym_2944 c m s i) = _ := fun s i a => aux_lem_6367 (ok.aux_lem_23902 s) a
  have nm : ∀ s i j, AuxStruct247 c i → AuxStruct247 c j → G.aux_sym_331 m s i = G.aux_sym_331 m s j →
      (aux_sym_957 c i, G.aux_sym_6593 s (m s) i) = (aux_sym_957 c j, G.aux_sym_6593 s (m s) j) → i = j := fun s i j a b e e' =>
    ok.aux_lem_23902 s i j a b (((aux_iff_lem_865 s i _ _).2 ⟨e, e'⟩).trans ((aux_iff_lem_865 s j _ _).2 ⟨rfl, rfl⟩).symm)
  rw [aux_iff_lem_1658 h (G.aux_sym_331 m true) (G.aux_sym_6593 true (m true)) (fun i => aux_sym_293 (0, G.aux_sym_6593 true (m true) i)) (fr true),
    aux_iff_lem_2062 (ac := AuxStruct247 c) (G.aux_sym_331 m false) (fun i => (aux_sym_957 c i, G.aux_sym_6593 false (m false) i))
      (fun i => (aux_sym_957 c i, G.aux_sym_6593 true (m true) i)) (fr false) (fs true),
    aux_iff_lem_2062 (ac := AuxStruct247 c) Prod.fst (fun i => (0, i.2)) (fun i => (aux_sym_957 c i, G.aux_sym_6593 false (m false) i)) ?_ (fs false)]
  · simp only [ne_eq, fl, aux_eq_lem_4635, aux_lem_25298 (ok.aux_lem_23902 _), forall_and]
    constructor
    · rintro ⟨z, e1, e2, aux_sym_7858⟩
      have k : ∀ i, AuxStruct247 c i → u true (G.aux_sym_2944 c m true i) = v i := fun i a => ((e1 i a).trans (e2 i a)).symm
      refine ⟨⟨?_, z⟩, fun i a => (k i a).symm.trans ((aux_sym_7858 i a).trans (k _ (aux_lem_5897 h a)))⟩
      rintro (_ | _) i a
      exacts [(e1 i a).symm, k i a]
    · rintro ⟨⟨k, z⟩, e⟩
      exact ⟨z, fun i a => (k false i a).symm, fun i a => (k false i a).trans (k true i a).symm,
        fun i a => (k true i a).trans ((e i a).trans (k true _ (aux_lem_5897 h a)).symm)⟩
  · exact fun i a => congrArg (fun w => aux_sym_293 (0, w)) (funext fun t => congrFun (aux_sym_2072 false i a) (some (false, t)))
  · exact fun i j _ _ e e' => Prod.ext e (Prod.mk.inj (aux_lem_21362 e')).2
  · rintro g ⟨ρ, n⟩
    refine ⟨fun a => ?_, by rintro ⟨i, a, rfl, ⟨⟩⟩; simpa using a⟩
    by_cases r : ρ = 0
    · exact ⟨(g, n), by simpa [r] using a, rfl, by rw [r]⟩
    · simp [r] at a
  · exact fun i a => congrArg (fun w => aux_sym_293 (aux_sym_957 c i, w)) (funext fun t => congrFun (aux_sym_2072 true i a) (some (false, t)))
  · exact fun i j a b e e' => nm false i j a b e (aux_lem_21362 e')
  · exact fun i a => funext fun t => by rw [aux_eq_lem_5629, aux_eq_lem_5629, ok.aux_sym_8561 _ i a]
  · intro i a
    rw [aux_eq_lem_4635, aux_sym_2072 true i a]
    simp only [lead, ite_eq_left a]
    rfl
  · exact fun i j a b e r d => nm true i j a b e (Prod.ext r (Prod.mk.inj (aux_lem_21362 d)).2)

end AuxStruct92

end
end aux_sym_4249.AuxNs385.AuxNs1120
