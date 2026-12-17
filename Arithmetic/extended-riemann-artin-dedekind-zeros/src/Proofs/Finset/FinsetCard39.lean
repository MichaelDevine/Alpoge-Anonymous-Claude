module
public import Proofs.Finset.FinsetIff3

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs1985
open AuxNs2836
set_option linter.unusedSectionVars false
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (auxDef_77 N)}

abbrev finsetDef_156 (I : Finset N) : Type := (n : I) → Fin (AuxClass.size (n : N))

def aux_decl_105 (I : Finset N) (ω : auxDef_77 N) : finsetDef_156 I := fun n => ω n

def aux_decl_245 (I : Finset N) (ω : auxDef_77 N) (a : finsetDef_156 I) : auxDef_77 N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem aux_iff_lem_340 {ω ω' : auxDef_77 N} : aux_sym_3124 I ω ω' ↔ aux_decl_105 I ω = aux_decl_105 I ω' := Iff.rfl

theorem aux_eq_lem_13802 (ω : auxDef_77 N) (a : finsetDef_156 I) : aux_decl_105 I (aux_decl_245 I ω a) = a :=
  funext fun n => dite_eq_left n.2

theorem aux_lem_25962 (ω : auxDef_77 N) (a : finsetDef_156 I) : aux_sym_90 I (aux_decl_245 I ω a) ω :=
  aux_sym_8342.2 fun _ hn => dite_eq_right hn

theorem aux_eq_lem_10882 (a : finsetDef_156 I) : aux_decl_105 I (aux_sym_383 I a) = a :=
  funext fun n => dite_eq_left n.2

theorem aux_lem_16750 (a b : finsetDef_156 I) : aux_sym_90 I (aux_sym_383 I a) (aux_sym_383 I b) :=
  aux_sym_8342.2 fun _ hn => by simp [aux_sym_383, hn]

theorem aux_lem_17267 (ω : auxDef_77 N) : aux_sym_3124 I (aux_sym_383 I (aux_decl_105 I ω)) ω :=
  aux_iff_lem_2007.2 fun _ hn => dite_eq_left hn

theorem aux_eq_lem_9879 {ω ω' : auxDef_77 N} (h : aux_sym_3124 I ω ω') (h' : aux_sym_90 I ω ω') : ω = ω' :=
  funext fun n => if hn : n ∈ I then aux_iff_lem_2007.1 h n hn else aux_sym_8342.1 h' n hn

theorem aux_le_lem_10363 (hd : Disjoint I I') : aux_sym_90 I ≤ aux_sym_3124 I' :=
  fun _ _ e => aux_iff_lem_2007.2 fun n hn => aux_sym_8342.1 e n (Finset.disjoint_right.1 hd hn)

def aux_decl_86 (I : Finset N) (g : Equiv.Perm (auxDef_77 N)) (a : finsetDef_156 I) : finsetDef_156 I :=
  aux_decl_105 I (g (aux_sym_383 I a))

theorem aux_lem_323 (hg : Renaming g I) (ω : auxDef_77 N) : aux_decl_105 I (g ω) = aux_decl_86 I g (aux_decl_105 I ω) :=
  aux_iff_lem_340.1 (hg.2 _ _ ((aux_sym_3124 I).symm (aux_lem_17267 ω)))

theorem aux_injective_lem_100 (hg : Renaming g I) : Function.Injective (aux_decl_86 I g) := by
  intro a b e
  have hoff : aux_sym_90 I (g (aux_sym_383 I a)) (g (aux_sym_383 I b)) :=
    (aux_sym_90 I).trans (hg.1 _) ((aux_sym_90 I).trans (aux_lem_16750 a b) ((aux_sym_90 I).symm (hg.1 _)))
  have := g.injective (aux_eq_lem_9879 (aux_iff_lem_340.2 e) hoff)
  rw [← aux_eq_lem_10882 a, ← aux_eq_lem_10882 b, this]

theorem aux_eq_lem_11056 {g' : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : aux_decl_86 I g = aux_decl_86 I g') : g = g' :=
  Equiv.ext fun ω => aux_eq_lem_9879
    (aux_iff_lem_340.2 (by rw [aux_lem_323 hg, aux_lem_323 hg', e]))
    ((aux_sym_90 I).trans (hg.1 ω) ((aux_sym_90 I).symm (hg'.1 ω)))

theorem aux_lem_32080 (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => (aux_sym_90 I).symm (by simpa using hg.1 (g.symm ω)), fun ω ω' e => ?_⟩
  refine aux_iff_lem_340.2 (aux_injective_lem_100 hg ?_)
  rw [← aux_lem_323 hg, ← aux_lem_323 hg, g.apply_symm_apply, g.apply_symm_apply]
  exact aux_iff_lem_340.1 e

def auxDef_1290 (hg : Renaming g I) : Equiv.Perm (finsetDef_156 I) :=
  Equiv.ofBijective (aux_decl_86 I g) (aux_injective_lem_100 hg).bijective_of_finite

theorem aux_lem_20133 (hg : Renaming g I) (a : finsetDef_156 I) :
    aux_sym_3124 I (aux_sym_383 I (auxDef_1290 hg a)) (g (aux_sym_383 I a)) :=
  aux_iff_lem_340.2 (aux_eq_lem_10882 _)

theorem aux_eq_lem_11351 (e : Equiv.Perm (finsetDef_156 I)) (ω : auxDef_77 N) :
    aux_decl_245 I (aux_decl_245 I ω (e (aux_decl_105 I ω))) (e.symm (aux_decl_105 I (aux_decl_245 I ω (e (aux_decl_105 I ω))))) = ω := by
  rw [aux_eq_lem_13802, Equiv.symm_apply_apply]
  funext n
  simp only [aux_decl_245, aux_decl_105]
  split_ifs <;> rfl

def finsetDef_367 (I : Finset N) (e : Equiv.Perm (finsetDef_156 I)) : Equiv.Perm (auxDef_77 N) where
  toFun ω := aux_decl_245 I ω (e (aux_decl_105 I ω))
  invFun ω := aux_decl_245 I ω (e.symm (aux_decl_105 I ω))
  left_inv := aux_eq_lem_11351 e
  right_inv := aux_eq_lem_11351 e.symm

theorem aux_eq_lem_14025 (e : Equiv.Perm (finsetDef_156 I)) (ω : auxDef_77 N) :
    aux_decl_105 I (finsetDef_367 I e ω) = e (aux_decl_105 I ω) :=
  aux_eq_lem_13802 ω _

theorem aux_lem_15764 (e : Equiv.Perm (finsetDef_156 I)) : Renaming (finsetDef_367 I e) I :=
  ⟨fun ω => aux_lem_25962 ω _, fun ω ω' h => aux_iff_lem_340.2 (by
    rw [aux_eq_lem_14025, aux_eq_lem_14025, aux_iff_lem_340.1 h])⟩

theorem aux_iff_lem_860 {Y : aux_sym_384 N} (hY : Y.aux_sym_7508 I) {a a' b b' : auxDef_77 N} (ha : aux_sym_3124 I a a') (hb : aux_sym_3124 I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun h => Y.trans (Y.symm (hY ha)) (Y.trans h (hY hb)),
    fun h => Y.trans (hY ha) (Y.trans h (Y.symm (hY hb)))⟩

theorem aux_eq_lem_6048 (hg : Renaming g I) {Y : aux_sym_384 N} (hY : Y.aux_sym_7508 I) : aux_sym_6188 I (Y.move g) = aux_sym_6188 I Y := by
  set σ := auxDef_1290 (aux_lem_32080 hg)
  have key : ∀ a b, Y.move g (aux_sym_383 I a) (aux_sym_383 I b) ↔ Y (aux_sym_383 I (σ a)) (aux_sym_383 I (σ b)) :=
    fun a b => aux_iff_lem_860 hY ((aux_sym_3124 I).symm (aux_lem_20133 _ a))
      ((aux_sym_3124 I).symm (aux_lem_20133 _ b))
  refine Fintype.expect_equiv σ _ _ fun a => ?_
  simp only [Finset.dens]
  congr 4
  refine congrArg (Nat.cast (R := ℚ≥0)) (Finset.card_equiv σ fun b => ?_)
  simpa using key a b

theorem eq_of_finset_card_lem_7 {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have E : ∀ a, {b // f b = a} ≃ {b // f' b = a} := fun a =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h a)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv f')), fun b => ?_⟩
  exact (E (f b) ⟨b, rfl⟩).2

end aux_sym_4249.AuxNs1985
