module
public import Proofs.ZMod.ZmodFinsetCard21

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

lemma aux_nonempty_lem_71 {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (AuxStruct92 T η) :=
  ⟨{ H := fun t => decide (T / 2 ≤ t.1)
     φ := fun t => ⟨if T / 2 ≤ t.1 then t.1 - T / 2 else t.1, by have := t.2; split_ifs <;> omega⟩
     inj := fun t t' h1 h2 => by
       have := t.2; have := t'.2
       ext
       (by_cases a : T / 2 ≤ t.1 <;> by_cases b : T / 2 ≤ t'.1 <;> simp_all [Fin.ext_iff]); omega }⟩

abbrev aux_sym_5880 (T η : ℕ) := zmodDef T × zmodDef η
abbrev aux_sym_6671 (T η : ℕ) := zmodDef T × F × zmodDef η
def aux_sym_293 {η : ℕ} (n : F × zmodDef η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma aux_lem_21362 {η : ℕ} : Function.Injective (aux_sym_293 (η := η)) := fun _ _ h =>
  Prod.ext (congrFun h none) (funext fun t => congrFun h (some t))
lemma aux_sym_932 {T : ℕ} (a b : zmodDef T) : a + b + b = a :=
  funext fun t => CharTwo.add_cancel_right (a t) (b t)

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
  aux_lem_6367 (fun _ _ hi hj e => G.inj _ _ (hi.trans hj.symm) e) h
lemma aux_eq_lem_4601 {s : Bool} {g g' : zmodDef T} (h : ∀ t, G.H t = s → g t = g' t) : G.aux_decl_365 s g = G.aux_decl_365 s g' := by
  funext d; unfold aux_decl_365 aux_sym_192; split_ifs with hx
  · exact h _ hx.choose_spec.1
  · rfl
lemma aux_eq_lem_4664 (m : aux_sym_5880 T η → zmodDef η) (i : aux_sym_5880 T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, aux_sym_76, aux_sym_6593, Pi.add_apply]
  split_ifs with h
  · rw [aux_eq_lem_9991 h]; generalize i.1 t = x; generalize m i (G.φ t) = y; revert x y; decide
  · exact add_zero _
lemma aux_eq_lem_5629 (i : aux_sym_5880 T η) (t : Fin T) : G.aux_sym_331 m true i t = m (G.H t) i (G.φ t) := by
  change G.mid (m false) i t + G.aux_sym_76 true (G.aux_sym_6593 true (m true) i) t = _
  rw [aux_eq_lem_4664]
  cases hH : G.H t
  · simp [aux_sym_76, hH]
  · simp only [aux_sym_76, hH, aux_sym_6593, Pi.add_apply, aux_eq_lem_9991 hH, Bool.true_eq_false, ite_false, ite_true]
    generalize i.1 t = x; generalize m true i (G.φ t) = y; revert x y; decide
lemma aux_eq_lem_4635 {V : Type} (s : Bool) (u : aux_sym_6671 T η → V) (i : aux_sym_5880 T η) :
    G.auxDef_9951 s u (G.aux_sym_331 m s i) (aux_sym_957 c i, G.aux_sym_6593 s (m s) i) = u (G.aux_sym_2944 c m s i) := by
  simp only [auxDef_9951, aux_sym_331, aux_sym_2944, aux_sym_932]
lemma aux_iff_lem_865 (s : Bool) (i : aux_sym_5880 T η) (g : zmodDef T) (n : F × zmodDef η) : G.aux_sym_2944 c m s i = (g + G.aux_sym_76 s n.2, n) ↔
    G.aux_sym_331 m s i = g ∧ (aux_sym_957 c i, G.aux_sym_6593 s (m s) i) = n := by
  constructor
  · intro h
    have h2 : (aux_sym_957 c i, G.aux_sym_6593 s (m s) i) = n := congrArg Prod.snd h
    have h1 : G.aux_decl_34 m s i = g + G.aux_sym_76 s n.2 := congrArg Prod.fst h
    refine ⟨?_, h2⟩
    subst h2
    simp only [aux_sym_331, h1, aux_sym_932]
  · rintro ⟨rfl, rfl⟩
    simp only [aux_sym_2944, aux_sym_331, aux_sym_932]

lemma aux_lem_18904 {m : aux_sym_5880 T η → zmodDef η} (h : AuxNs5963 c Prod.fst m) : AuxNs5963 c (G.mid m) (G.aux_sym_6593 false m) := by
  intro i j a b e1 e2 aux_sym_7858
  have h1 : i.1 = j.1 := by
    unfold mid at e1; rw [aux_sym_7858] at e1; exact add_right_cancel e1
  refine h i j a b h1 e2 ?_
  unfold aux_sym_6593 at aux_sym_7858; rw [h1] at aux_sym_7858; exact add_right_cancel aux_sym_7858

structure AuxNs149 (G : AuxStruct92 T η) (c : aux_sym_5880 T η → Bool ⊕ AuxStruct224 → F) (m : Bool → aux_sym_5880 T η → zmodDef η) : Prop where
  aux_sym_8561 : ∀ s i, AuxStruct247 c i → m s (aux_decl_364 c i) = m s i
  names : ∀ s, AuxNs5963 c (G.aux_decl_34 m s) (m s)

lemma AuxNs149.aux_lem_23902 (h : G.AuxNs149 c m) (s : Bool) (i j : aux_sym_5880 T η) (a : AuxStruct247 c i) (b : AuxStruct247 c j)
    (e : G.aux_sym_2944 c m s i = G.aux_sym_2944 c m s j) : i = j := by
  simp only [aux_sym_2944, Prod.mk.injEq] at e
  obtain ⟨e1, e2, aux_sym_7858⟩ := e
  have hp : G.aux_decl_365 s i.1 = G.aux_decl_365 s j.1 := aux_eq_lem_4601 fun t ht => by
    cases s
    · exact congrFun e1 t
    · have := congrFun e1 t
      simpa [aux_decl_34, aux_eq_lem_4664, ht] using this
  refine h.names s i j a b e1 e2 ?_
  unfold aux_sym_6593 at aux_sym_7858; rw [hp] at aux_sym_7858; exact add_right_cancel aux_sym_7858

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
  have fl : ∀ s p, G.aux_sym_6388 c m s p none = 1 ↔ ∃ i, AuxStruct247 c i ∧ G.aux_sym_2944 c m s i = p := fun s p => by
    unfold AuxStruct92.aux_sym_6388; exact aux_iff_lem_124 (v := fun i => optionDef_79 (aux_decl_685 (cond s (G.aux_sym_6593 false (m false) i) i.2)
      (lead c (G.aux_sym_6593 true (m true)) i))) (fun i => rfl) p
  have aux_sym_2072 : ∀ s i, AuxStruct247 c i → G.aux_sym_6388 c m s (G.aux_sym_2944 c m s i) =
      optionDef_79 (aux_decl_685 (cond s (G.aux_sym_6593 false (m false) i) i.2) (lead c (G.aux_sym_6593 true (m true)) i)) := fun s i a => by
    unfold AuxStruct92.aux_sym_6388; exact aux_lem_6367 (fun i j a b e => ok.aux_lem_23902 s i j a b e) a
  have fr : ∀ s g n, G.auxDef_9951 s (G.aux_sym_6388 c m s) g n none = 1 ↔
      ∃ i, AuxStruct247 c i ∧ G.aux_sym_331 m s i = g ∧ (aux_sym_957 c i, G.aux_sym_6593 s (m s) i) = n := fun s g n => by
    show G.aux_sym_6388 c m s (g + G.aux_sym_76 s n.2, n) none = 1 ↔ _
    rw [fl]; simp only [aux_iff_lem_865]
  have fs : ∀ s g n, G.aux_sym_6388 c m s (g, n) none = 1 ↔
      ∃ i, AuxStruct247 c i ∧ G.aux_decl_34 m s i = g ∧ (aux_sym_957 c i, G.aux_sym_6593 s (m s) i) = n := fun s g n => by
    rw [fl]; simp only [aux_sym_2944, Prod.mk.injEq]
  have det : ∀ s i j, AuxStruct247 c i → AuxStruct247 c j → G.aux_sym_331 m s i = G.aux_sym_331 m s j → aux_sym_957 c i = aux_sym_957 c j →
      G.aux_sym_6593 s (m s) i = G.aux_sym_6593 s (m s) j → i = j := fun s i j a b e1 e2 aux_sym_7858 => ok.aux_lem_23902 s i j a b <| by
    have hj : G.aux_sym_2944 c m s j = (G.aux_sym_331 m s j + G.aux_sym_76 s (G.aux_sym_6593 s (m s) j), (aux_sym_957 c j, G.aux_sym_6593 s (m s) j)) :=
      (aux_iff_lem_865 s j _ _).2 ⟨rfl, rfl⟩
    rw [hj]; exact (aux_iff_lem_865 s i _ (aux_sym_957 c j, G.aux_sym_6593 s (m s) j)).2 ⟨e1, by rw [e2, aux_sym_7858]⟩
  have mvs : ∀ s, u s = aux_sym_192 (AuxStruct247 c) (G.aux_sym_2944 c m s) v ↔ (∀ i, AuxStruct247 c i → u s (G.aux_sym_2944 c m s i) = v i) ∧
      ∀ p, (¬ ∃ i, AuxStruct247 c i ∧ G.aux_sym_2944 c m s i = p) → u s p = 0 := fun s =>
    aux_lem_25298 (fun i j a b e => ok.aux_lem_23902 s i j a b e)
  have aux_sym_6612 : ∀ i, G.auxDef_9951 false (u false) (G.aux_sym_331 m false i) (aux_sym_957 c i, G.aux_sym_6593 false (m false) i) =
      u false (G.aux_sym_2944 c m false i) := fun i => aux_eq_lem_4635 false (u false) i
  have r1 : ∀ i, G.auxDef_9951 true (u true) (G.aux_sym_331 m true i) (aux_sym_957 c i, G.aux_sym_6593 true (m true) i) =
      u true (G.aux_sym_2944 c m true i) := fun i => aux_eq_lem_4635 true (u true) i
  have hB := aux_iff_lem_2062 (ac := AuxStruct247 c) Prod.fst (fun i : aux_sym_5880 T η => ((0 : F), i.2))
    (fun i => (aux_sym_957 c i, G.aux_sym_6593 false (m false) i))
    (fa := fun g n => if n.1 = 0 then c (g, n.2) (.inl true) else 0) (fb := fun g n => G.aux_sym_6388 c m false (g, n) none)
    (ta := fun _ => aux_sym_293) (tb := fun g n => aux_sym_293 (0, fun t => G.aux_sym_6388 c m false (g, n) (some (false, t))))
    (va := fun g n => v (g, n.2)) (vb := fun g n => u false (g, n))
    (fun g n => by
      obtain ⟨r, k⟩ := n
      simp only [Prod.mk.injEq]
      split_ifs with hr
      · subst hr; exact ⟨fun e => ⟨(g, k), e, rfl, rfl, rfl⟩, by rintro ⟨i, a, rfl, -, rfl⟩; exact a⟩
      · exact ⟨fun e => absurd e (by decide), by rintro ⟨i, a, -, h0, -⟩; exact absurd h0.symm hr⟩)
    (fun g n => fs false g n)
    (fun i a => by
      show aux_sym_293 (0, fun t => G.aux_sym_6388 c m false (G.aux_sym_2944 c m false i) (some (false, t))) = aux_sym_293 (0, i.2)
      rw [aux_sym_2072 false i a]; rfl)
    (fun i j _ _ e1 e2 => Prod.ext e1 (Prod.ext_iff.1 (aux_lem_21362 e2)).2)
  have hC := aux_iff_lem_2062 (ac := AuxStruct247 c) (fun i => G.aux_sym_331 m false i) (fun i => (aux_sym_957 c i, G.aux_sym_6593 false (m false) i))
    (fun i => (aux_sym_957 c i, G.aux_sym_6593 true (m true) i))
    (fa := fun g n => G.auxDef_9951 false (G.aux_sym_6388 c m false) g n none) (fb := fun g n => G.aux_sym_6388 c m true (g, n) none)
    (ta := fun _ => aux_sym_293) (tb := fun g n => aux_sym_293 (n.1, fun t => G.aux_sym_6388 c m true (g, n) (some (false, t))))
    (va := fun g => G.auxDef_9951 false (u false) g) (vb := fun g n => u true (g, n))
    (fun g n => fr false g n) (fun g n => fs true g n)
    (fun i a => by
      show aux_sym_293 (aux_sym_957 c i, fun t => G.aux_sym_6388 c m true (G.aux_sym_2944 c m true i) (some (false, t))) = _
      rw [aux_sym_2072 true i a]; rfl)
    (fun i j a b e1 e2 => by
      have e := aux_lem_21362 e2
      exact aux_lem_18904 (ok.names false) i j a b e1 (congrArg Prod.fst e) (congrArg Prod.snd e))
  have hD := aux_iff_lem_1658 h (fun i => G.aux_sym_331 m true i) (fun i => G.aux_sym_6593 true (m true) i)
    (fun i => aux_sym_293 (0, G.aux_sym_6593 true (m true) i))
    (fb := fun g n => G.auxDef_9951 true (G.aux_sym_6388 c m true) g n none) (ta := fun _ => aux_sym_293)
    (tb := fun g n => aux_sym_293 (0, fun t => G.auxDef_9951 true (G.aux_sym_6388 c m true) g n (some (true, t))))
    (va := fun _ _ => (0 : V)) (vb := fun g => G.auxDef_9951 true (u true) g)
    (fun g n => fr true g n)
    (fun i a => funext fun t => by rw [aux_eq_lem_5629, aux_eq_lem_5629, ok.aux_sym_8561 _ i a])
    (fun i a => by
      show aux_sym_293 (0, fun t => G.auxDef_9951 true (G.aux_sym_6388 c m true) (G.aux_sym_331 m true i) (aux_sym_957 c i, G.aux_sym_6593 true (m true) i)
        (some (true, t))) = _
      rw [aux_eq_lem_4635, aux_sym_2072 true i a]
      simp only [lead, optionDef_79, aux_decl_685, Option.elim, Bool.cond_true]
      split_ifs
      rfl)
    (fun i j a b e1 e2 aux_sym_7858 => det true i j a b e1 e2 (congrArg Prod.snd (aux_lem_21362 aux_sym_7858)))
  refine (and_congr_right' (and_congr hB (and_congr hC hD))).trans ?_
  constructor
  · rintro ⟨hA, hb, hc, hd⟩
    have aux_sym_1305 : ∀ i, AuxStruct247 c i → u false (G.aux_sym_2944 c m false i) = v i := fun i a => (hb i a).symm
    have f1 : ∀ i, AuxStruct247 c i → u true (G.aux_sym_2944 c m true i) = v i := fun i a =>
      (hc i a).symm.trans ((aux_sym_6612 i).trans (aux_sym_1305 i a))
    refine ⟨fun s => (mvs s).2 ⟨?_, fun p hp => hA s p fun e => hp ((fl s p).1 e)⟩, fun i a => ?_⟩
    · cases s
      · exact aux_sym_1305
      · exact f1
    · exact (f1 i a).symm.trans ((r1 i).symm.trans ((hd i a).trans ((r1 _).trans (f1 _ (aux_lem_5897 h a)))))
  · rintro ⟨hu, aux_sym_6589⟩
    have E : ∀ s i, AuxStruct247 c i → u s (G.aux_sym_2944 c m s i) = v i := fun s => ((mvs s).1 (hu s)).1
    refine ⟨fun s p hp => ((mvs s).1 (hu s)).2 p fun e => hp ((fl s p).2 e), fun i a => (E false i a).symm,
      fun i a => (aux_sym_6612 i).trans ((E false i a).trans (E true i a).symm), fun i a => ?_⟩
    exact (r1 i).trans ((E true i a).trans ((aux_sym_6589 i a).trans ((E true _ (aux_lem_5897 h a)).symm.trans (r1 _).symm)))

end AuxStruct92

end
end aux_sym_4249.AuxNs385.AuxNs1120
