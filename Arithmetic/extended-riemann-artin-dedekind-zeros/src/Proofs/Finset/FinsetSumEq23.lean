module

public import Proofs.Convex.ConvexLogFinset2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ)
  (y : P → AuxNs119) {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem aux_eq_lem_9691 {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out x))

open Classical in
private theorem sum_eq_of_finset_lem_8 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    finsetDef_320 S q (fun _ a => Quotient.mk σ a.out) (aux_sym_6193 w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x)
        then w x else 0 := by
  obtain ⟨o, ho⟩ := hS
  simp only [finsetDef_320, aux_sym_6193]
  split_ifs with hA
  · refine sum_congr rfl fun x _ => aux_lem_8135 ⟨fun hx p => ⟨hx p, fun hp => ?_⟩, fun hx p => (hx p).1⟩
    subst hp
    rw [← hA o ho, hx o, aux_eq_lem_9691 (h o ho)]
  · refine (sum_eq_zero fun x _ => ite_eq_right fun hx => hA fun u hu => ?_).symm
    rw [(hx u).1, aux_eq_lem_9691 (h u hu), (hx q).2 rfl]

omit [Fintype P] in
theorem eq_of_finset_lem_57 {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = aux_sym_10069 y S := by
  haveI := hS.to_subtype
  exact (G.aux_eq_lem_6618 _).trans (eq_of_finset_lem_258 y S)

omit [Fintype Ω] [Fintype P] in
private theorem le_of_finset_lem_69 {N : Finset P} {u : P} (h : u ∉ N → κ u ≤ σ) :
    aux_sym_9594 κ N σ u ≤ σ := by
  by_cases hN : u ∈ N
  · rw [eq_of_finset_lem_224 κ σ hN]; exact inf_le_right
  · rw [eq_of_finset_lem_40 κ σ hN]; exact h hN

private theorem le_of_finset_lem_99 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    auxDef_3963 G w y (aux_sym_9594 κ {q} σ) ≤ auxDef_3963 G w y κ + (aux_sym_10069 y (insert q S) - aux_sym_10069 y S) * aux_decl_424 σ := by
  classical
  have key := AuxStruct18.log_finset_le_lem_29 G.toAuxStruct18 (aux_sym_6193 w fun p => Quotient.mk (κ p)) y S hS
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun x hx u hu v aux_sym_6589 => by
      obtain ⟨x₀, hx₀⟩ := aux_eq_lem_9977 hx
      simp only [hx₀, aux_eq_lem_9691 (h u hu), aux_eq_lem_9691 (h v aux_sym_6589)]) q
  rw [eq_of_finset_lem_57 G y (insert_nonempty q S), eq_of_finset_lem_57 G y hS, Fintype.card_eq_nat_card] at key
  refine (G.aux_sym_81 (AuxNs451.sub' (fun p a => (Quotient.mk (κ p) a.out, Quotient.mk σ a.out))
    fun z => ?_) y).trans key
  refine Eq.trans ?_ (sum_eq_of_finset_lem_8 w hS h q _).symm
  refine sum_congr rfl fun x _ => aux_lem_8135 (forall_congr' fun p => ?_)
  rw [Quotient.eq_mk_iff_out, Quotient.eq, Quotient.eq]
  generalize (z p).out = a
  by_cases hp : p = q
  · subst hp
    rw [eq_of_finset_lem_224 κ σ (mem_singleton_self p)]
    exact Setoid.inf_iff_and.trans (by simp)
  · rw [eq_of_finset_lem_40 κ σ (by simpa using hp)]
    exact (and_iff_left fun hq => (hp hq).elim).symm

theorem le_of_finset_lem_83 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    auxDef_3963 G w y (aux_sym_9594 κ N σ) ≤ auxDef_3963 G w y κ + (aux_sym_10069 y (N ∪ S) - aux_sym_10069 y S) * aux_decl_424 σ := by
  induction N using Finset.induction_on with
  | empty => simp [aux_eq_lem_5161]
  | insert q N hq ih =>
    have step := le_of_finset_lem_99 G w y (κ := aux_sym_9594 κ N σ) (hS.mono subset_union_right)
      (fun u hu => le_of_finset_lem_69 fun hN => h u ((mem_union.1 hu).resolve_left hN)) q
    rw [← eq_of_finset_lem_313, ← insert_union] at step
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def AuxNs2368 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def AuxNs341 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem aux_lem_6078 : AuxNs2368 Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] [Fintype P] in
theorem AuxNs2368.aux_sym_9594 (h : ∀ p, AuxNs2368 Γ (κ p)) (hσ : AuxNs2368 Γ σ) (N : Finset P) (p : P) :
    AuxNs2368 Γ (aux_sym_9594 κ N σ p) := by
  unfold AuxNs439.aux_sym_9594
  split_ifs
  · exact fun g x x' hx => Setoid.inf_iff_and.2
      ⟨h p g x x' (Setoid.inf_iff_and.1 hx).1, hσ g x x' (Setoid.inf_iff_and.1 hx).2⟩
  · exact h p

omit [Fintype Ω] in
theorem AuxNs341.mono {s s' : Setoid Ω} (h : AuxNs341 Γ s) (hs : s ≤ s') : AuxNs341 Γ s' :=
  fun x x' => let ⟨g, hg⟩ := h x x'; ⟨g, hs hg⟩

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

private theorem le_of_finset_lem_96 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, AuxNs2368 Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : AuxNs2368 Γ σ)
    (hσ' : AuxNs341 Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (q : P) :
    auxDef_3963 G w y κ + (aux_sym_10069 y (insert q S) - aux_sym_10069 y S) * aux_decl_424 σ ≤ auxDef_3963 G w y (aux_sym_9594 κ {q} σ) := by
  classical
  letI := hσ.auxDef_139
  haveI : MulAction.IsPretransitive Γ (Quotient σ) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
      let ⟨g, hg⟩ := hσ' x x'; ⟨g, Quotient.sound hg⟩⟩
  have hg := log_finset_le_lem_30 G (fun p => (hκ p).aux_decl_290) (aux_sym_6193 w fun p => Quotient.mk (κ p))
    (aux_ne_zero_lem_76 h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g x => by
    unfold aux_sym_6193
    rw [← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x' _ => ?_
    simp only [MulAction.toPerm_apply, hw, ← AuxNs2368.aux_eq_lem_44 (hκ _), EmbeddingLike.apply_eq_iff_eq]
    exact aux_lem_8135 Iff.rfl) S (fun v aux_sym_6589 x a => by
    rw [Function.update_eq_self_iff.2 (Quotient.inductionOn₂ (motive := (· = ·)) a (x v) fun b c =>
      Quotient.sound (Setoid.eq_top_iff.1 (hS v aux_sym_6589) b c))]) hu
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun g x => Quotient.inductionOn x fun b =>
      (aux_eq_lem_9691 h (g • b)).trans (congrArg (g • ·) (aux_eq_lem_9691 h b)).symm) y q
  rw [eq_of_finset_lem_258, eq_of_finset_lem_258, Fintype.card_eq_nat_card] at hg
  refine hg.trans (G.aux_sym_81 (of_sum_lem_13 w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
    z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' e hz => ?_)
    fun z => (sum_eq_of_finset_lem_8 w (singleton_nonempty u)
      (fun v aux_sym_6589 => by rw [mem_singleton.1 aux_sym_6589]; exact h) q z).trans
        (sum_congr rfl fun _ _ => aux_lem_8135 Iff.rfl)) y)
  have hl := Quotient.exact e
  refine ⟨hz.1.trans (Quotient.sound (le_of_finset_lem_144 κ {q} σ p hl)), fun hp => (hz.2 hp).trans ?_⟩
  rw [eq_of_finset_lem_224 κ σ (mem_singleton.2 hp)] at hl
  exact Quotient.sound (Setoid.inf_iff_and.1 hl).2

theorem le_of_finset_lem_91 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, AuxNs2368 Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : AuxNs2368 Γ σ)
    (hσ' : AuxNs341 Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (N : Finset P) :
    auxDef_3963 G w y κ + (aux_sym_10069 y (N ∪ S) - aux_sym_10069 y S) * aux_decl_424 σ ≤ auxDef_3963 G w y (aux_sym_9594 κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [aux_eq_lem_5161]
  | insert q N hq ih =>
    have step := le_of_finset_lem_96 G y hw h0 (AuxNs2368.aux_sym_9594 hκ hσ N) (fun x x' hx =>
      hsep x x' fun p => le_of_finset_lem_144 κ N σ p (hx p)) hσ hσ' (S := N ∪ S) (fun p hp => by
        rw [mem_union, not_or] at hp; rw [eq_of_finset_lem_40 κ σ hp.1, hS p hp.2])
      (mem_union_right N hu) (le_of_finset_lem_69 fun _ => h) q
    rw [← eq_of_finset_lem_313, ← insert_union] at step
    linarith

end aux_sym_4249.AuxNs65.AuxNs439
