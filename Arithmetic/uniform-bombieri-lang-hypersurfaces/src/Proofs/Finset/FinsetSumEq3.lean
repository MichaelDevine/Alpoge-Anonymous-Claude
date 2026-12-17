module

public import Proofs.Convex.ConvexLogFinset

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ) (y : P → AuxNs119)
  {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem aux_eq_lem_9691 {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out (s := s) x))

open Classical in
private theorem sum_eq_of_finset_lem_8 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    finsetDef_320 S q (fun _ a => Quotient.mk σ a.out) (aux_sym_6193 w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x) then w x else 0 := by
  simp only [finsetDef_320, aux_sym_6193]
  rw [← sum_const_zero (s := (univ : Finset Ω)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const_zero, ← ite_and]
  obtain ⟨o, ho⟩ := hS
  refine aux_lem_8135 ⟨fun hz p => ⟨hz.2 p, ?_⟩, fun hz => ⟨fun u hu => ?_, fun p => (hz p).1⟩⟩
  · rw [(hz u).1, (hz q).2 rfl, aux_eq_lem_9691 (h u hu)]
  · rintro rfl
    rw [← hz.1 o ho, hz.2 o, aux_eq_lem_9691 (h o ho)]

omit [Fintype P] in
theorem eq_of_finset_lem_57 {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = aux_sym_10069 y S := by
  have := hS.coe_sort
  rw [G.aux_eq_lem_6618, eq_of_finset_lem_258]

private theorem le_of_finset_lem_99 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    auxDef_3963 G w y (aux_sym_9594 κ {q} σ) ≤ auxDef_3963 G w y κ + (aux_sym_10069 y (insert q S) - aux_sym_10069 y S) * aux_decl_424 σ := by
  classical
  have tell := G.log_finset_le_lem_29 (aux_sym_6193 w fun p => Quotient.mk (κ p)) y S hS (fun _ a => Quotient.mk σ a.out)
    (fun z hz u hu v aux_sym_6589 => by
      obtain ⟨x, hx⟩ := aux_eq_lem_9977 hz
      rw [hx u, hx v, aux_eq_lem_9691 (h u hu), aux_eq_lem_9691 (h v aux_sym_6589)]) q
  rw [eq_of_finset_lem_57 G y hS, eq_of_finset_lem_57 G y (insert_nonempty q S), ← Nat.card_eq_fintype_card] at tell
  refine le_trans (G.aux_sym_81 (AuxNs451.sub' (fun p (a : Quotient (aux_sym_9594 κ {q} σ p)) =>
    (Quotient.mk (κ p) a.out, Quotient.mk σ a.out)) fun z => Eq.symm ?_) y) tell
  refine (sum_eq_of_finset_lem_8 w hS h q _).trans (sum_congr rfl fun x _ => aux_lem_8135 (forall_congr' fun p => ?_))
  have hz : z p = Quotient.mk _ x ↔ aux_sym_9594 κ {q} σ p (z p).out x := Quotient.eq_mk_iff_out
  dsimp only
  rw [hz, Quotient.eq, Quotient.eq]
  generalize (z p).out = x'
  by_cases hp : p = q
  · rw [eq_of_finset_lem_224 κ σ (mem_singleton.2 hp)]
    exact and_congr_right fun _ => imp_iff_right hp
  · rw [eq_of_finset_lem_40 κ σ (notMem_singleton.2 hp)]
    simp [hp]

theorem le_of_finset_lem_83 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    auxDef_3963 G w y (aux_sym_9594 κ N σ) ≤ auxDef_3963 G w y κ + (aux_sym_10069 y (N ∪ S) - aux_sym_10069 y S) * aux_decl_424 σ := by
  induction N using Finset.induction_on with
  | empty => simp [aux_eq_lem_5161]
  | insert q N _ ih =>
    have step := le_of_finset_lem_99 G w y (κ := aux_sym_9594 κ N σ) (σ := σ) (hS.mono (subset_union_right (s₁ := N)))
      (fun u hu => (mem_union.1 hu).elim (fun hN => by simp [aux_sym_9594, hN]) fun hu => (le_of_finset_lem_144 ..).trans (h u hu)) q
    rw [eq_of_finset_lem_313, insert_union]
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def AuxNs2368 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def AuxNs341 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem aux_lem_6078 : AuxNs2368 Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] in
theorem AuxNs2368.aux_decl_208 {s s' : Setoid Ω} (h : AuxNs2368 Γ s) (h' : AuxNs2368 Γ s') : AuxNs2368 Γ (s ⊓ s') :=
  fun g x x' hx => ⟨h g x x' hx.1, h' g x x' hx.2⟩

omit [Fintype Ω] [Fintype P] in
theorem AuxNs2368.aux_sym_9594 (h : ∀ p, AuxNs2368 Γ (κ p)) (hσ : AuxNs2368 Γ σ) (N : Finset P) (p : P) : AuxNs2368 Γ (aux_sym_9594 κ N σ p) := by
  unfold AuxNs439.aux_sym_9594
  split_ifs
  exacts [(h p).aux_decl_208 hσ, h p]

omit [Fintype Ω] in
theorem AuxNs341.mono {s s' : Setoid Ω} (h : AuxNs341 Γ s) (hs : s ≤ s') : AuxNs341 Γ s' :=
  fun x x' => (h x x').imp fun _ hg => hs hg

@[reducible] def AuxNs2368.auxDef_139 {s : Setoid Ω} (h : AuxNs2368 Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def AuxNs2368.aux_decl_290 {s : Setoid Ω} (h : AuxNs2368 Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.auxDef_139
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem AuxNs2368.aux_eq_lem_44 {s : Setoid Ω} (h : AuxNs2368 Γ s) (g : Γ) (x : Ω) :
    h.aux_decl_290 g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem le_of_finset_lem_96 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, AuxNs2368 Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : AuxNs2368 Γ σ) (hσ' : AuxNs341 Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (q : P) :
    auxDef_3963 G w y κ + (aux_sym_10069 y (insert q S) - aux_sym_10069 y S) * aux_decl_424 σ ≤ auxDef_3963 G w y (aux_sym_9594 κ {q} σ) := by
  classical
  let := hσ.auxDef_139
  have : MulAction.IsPretransitive Γ (Quotient σ) := ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
    (hσ' x x').imp fun _ hg => Quotient.sound hg⟩
  have key := log_finset_le_lem_30 G (I := Quotient σ) (fun p => (hκ p).aux_decl_290) (aux_sym_6193 w fun p => Quotient.mk (κ p))
    (aux_ne_zero_lem_76 h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g z => ?_) S (fun p hp z a => ?_)
    hu (fun _ a => Quotient.mk σ a.out) (fun g a => ?_) y q
  · rw [eq_of_finset_lem_258, eq_of_finset_lem_258, ← Nat.card_eq_fintype_card] at key
    refine key.trans (G.aux_sym_81 (of_sum_lem_13 w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
      z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' hx hz => ?_) fun z => ?_) y)
    · have hx' := Quotient.exact hx
      refine ⟨hz.1.trans (Quotient.sound (le_of_finset_lem_144 κ {q} σ p hx')), fun hp => (hz.2 hp).trans (Quotient.sound ?_)⟩
      have hle : aux_sym_9594 κ {q} σ p ≤ σ := by simp [aux_sym_9594, hp]
      exact hle hx'
    · rw [sum_eq_of_finset_lem_8 w (singleton_nonempty u) (by simpa using h)]
      exact sum_congr rfl fun x _ => aux_lem_8135 Iff.rfl
  · rw [aux_sym_6193, aux_sym_6193, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulAction.toPerm_apply, hw]
    exact aux_lem_8135 (forall_congr' fun p => by rw [← (hκ p).aux_eq_lem_44, Equiv.apply_eq_iff_eq])
  · congr 1
    refine Function.update_eq_self_iff.2 (Quotient.inductionOn₂ a (z p) fun x x' => Quotient.sound ?_)
    rw [hS p hp]
    trivial
  · induction a using Quotient.inductionOn
    rw [(hκ u).aux_eq_lem_44, aux_eq_lem_9691 h, aux_eq_lem_9691 h]
    rfl

theorem le_of_finset_lem_91 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, AuxNs2368 Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : AuxNs2368 Γ σ) (hσ' : AuxNs341 Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (N : Finset P) :
    auxDef_3963 G w y κ + (aux_sym_10069 y (N ∪ S) - aux_sym_10069 y S) * aux_decl_424 σ ≤ auxDef_3963 G w y (aux_sym_9594 κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [aux_eq_lem_5161]
  | insert q N _ ih =>
    have step := le_of_finset_lem_96 G y (κ := aux_sym_9594 κ N σ) hw h0 (AuxNs2368.aux_sym_9594 hκ hσ N)
      (fun x x' hx => hsep x x' fun p => le_of_finset_lem_144 κ N σ p (hx p)) hσ hσ' (S := N ∪ S)
      (fun p hp => by rw [mem_union, not_or] at hp; simp [aux_sym_9594, hp.1, hS p hp.2])
      (mem_union_right _ hu) ((le_of_finset_lem_144 ..).trans h) q
    rw [eq_of_finset_lem_313, insert_union]
    linarith

end aux_sym_4249.AuxNs65.AuxNs439
