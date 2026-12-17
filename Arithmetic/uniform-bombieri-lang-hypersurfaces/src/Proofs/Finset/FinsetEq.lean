module

public import Proofs.Measure.MeasureEventuallyFilterEq3
import Proofs.Finset.LogFinsetCardEq6
import Proofs.Finset.FinsetIff

@[expose] public section

noncomputable section
namespace aux_sym_4249.FinsetNs4

theorem finset_eq_lem_107 (I : Finset aux_sym_247) : ∃ (I' : Finset aux_sym_247) (g : aux_sym_4202 aux_sym_247), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (aux_sym_3124 I).move g.1 = aux_sym_3124 I' ∧ (aux_sym_90 I).move g.1 = aux_sym_90 I' := by
  obtain ⟨σ, size, -, aux_sym_2695, fix⟩ := aux_eq_lem_272 I ∅
  obtain ⟨g, hg, -, move⟩ := finset_eq_lem_144 σ (fun n => congrArg (· + 2) (size n)) _ fix
  exact ⟨_, ⟨g, _, hg⟩, aux_sym_2695.symm.mono_left Finset.subset_union_right, hg, move I⟩

variable {N : Type} [AuxClass N] [DecidableEq N] {I : Finset N}

private theorem aux_eq_lem_12531 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (p : auxDef_77 N → Prop) :
    aux_sym_10343.aux_sym_297 (fun a => p (g (aux_sym_383 I a))) = aux_sym_10343.aux_sym_297 fun a => p (aux_sym_383 I a) := by
  classical
  let e : ((n : I) → Fin (AuxClass.size (n : N))) → (n : I) → Fin (AuxClass.size (n : N)) :=
    fun a n => g (aux_sym_383 I a) n
  have comm : ∀ a, aux_sym_383 I (e a) = g (aux_sym_383 I a) := fun a => funext fun n => by
    by_cases hn : n ∈ I
    · simp [aux_sym_383, hn, e]
    · rw [AuxNs2836.aux_sym_8342.1 (hg.1 _) n hn]
      simp [aux_sym_383, hn]
  have inj : Function.Injective e := fun a b h => funext fun n => by
    have := congrFun (g.injective ((comm a).symm.trans (h ▸ comm b))) n
    simpa [aux_sym_383] using this
  unfold aux_sym_10343.aux_sym_297
  congr 2
  exact Finset.card_bijective e inj.bijective_of_finite fun a => by simp [comm]

private theorem aux_eq_lem_5698 {α β : Type} (f : auxDef_77 N → α) (f' : auxDef_77 N → β)
    (h : aux_sym_6188 I (Setoid.ker f ⊓ Setoid.ker f') = aux_sym_6188 I (Setoid.ker f) + aux_sym_6188 I (Setoid.ker f')) (a : α) (b : β) :
    aux_sym_10343.aux_sym_297 (fun c => (f (aux_sym_383 I c), f' (aux_sym_383 I c)) = (a, b)) =
      aux_sym_10343.aux_sym_297 (fun c => f (aux_sym_383 I c) = a) * aux_sym_10343.aux_sym_297 fun c => f' (aux_sym_383 I c) = b := by
  have ker : ∀ {γ : Type} (k : auxDef_77 N → γ), aux_sym_6188 I (Setoid.ker k) = aux_sym_10343.H fun c => k (aux_sym_383 I c) := fun k =>
    (of_finset_lem_19 I _).trans (aux_sym_10343.aux_eq_lem_11571 fun _ _ => (Quotient.eq (r := Setoid.ker k)).symm)
  have pair : Setoid.ker f ⊓ Setoid.ker f' = Setoid.ker fun ω => (f ω, f' ω) :=
    Setoid.ext fun _ _ => Prod.mk_inj.symm
  rw [pair, ker, ker, ker] at h
  simpa only [Prod.mk_inj] using aux_sym_10343.aux_eq_lem_9071 h a b

theorem aux_eq_lem_5376 {Y Y' : aux_sym_384 N} (hY : Y.aux_sym_7508 I) (hY' : Y'.aux_sym_7508 I) {g : Equiv.Perm (auxDef_77 N)}
    (hg : Renaming g I) (h : aux_sym_6188 I (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I Y')
    (h' : aux_sym_6188 I (Y ⊓ Y'.move g) = aux_sym_6188 I Y + aux_sym_6188 I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  classical
  have ker : Setoid.ker (fun ω => Quotient.mk Y' (g.symm ω)) = Y'.move g := Setoid.ext fun _ _ => Quotient.eq
  have on := (hg.aux_eq_lem_6048 hY').1
  obtain ⟨k, hk, e⟩ := aux_lem_28708 I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (on e))) fun ⟨a, b⟩ => by
      have law := aux_eq_lem_5698 (I := I) (Quotient.mk Y) (Quotient.mk Y') (by simpa only [Setoid.ker_mk_eq] using h) a b
      have aux_sym_11000 := aux_eq_lem_5698 (I := I) (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω))
        (by simpa only [Setoid.ker_mk_eq, ker] using h') a b
      rw [show aux_sym_10343.aux_sym_297 (fun c => Quotient.mk Y' (g.symm (aux_sym_383 I c)) = b) = _ from
        aux_eq_lem_12531 hg.aux_decl_130 fun ω => Quotient.mk Y' ω = b, ← law, aux_sym_10343.aux_sym_297, aux_sym_10343.aux_sym_297,
        div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at aux_sym_11000
      unfold finsetCardDef_46
      convert aux_sym_11000.symm
  have back : ∀ ω, (Quotient.mk Y (k.symm ω), Quotient.mk Y' (k.symm ω)) =
      (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)) := fun ω => by simpa using (e (k.symm ω)).symm
  refine ⟨k, hk, Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩
  · rw [AuxNs2836.aux_iff_lem_1832, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).1, (Prod.mk.inj (back ω')).1]
  · rw [AuxNs2836.aux_iff_lem_1832, AuxNs2836.aux_iff_lem_1832, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).2,
      (Prod.mk.inj (back ω')).2]

theorem finset_eq_lem_55 {I : Finset aux_sym_247} {Y Y' : aux_sym_384 aux_sym_247} (hY : Y.aux_sym_7508 I) (hY' : Y'.aux_sym_7508 I)
    (h : aux_sym_6188 I (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I Y') :
    ∃ (k : aux_sym_4202 aux_sym_247) (I' : Finset aux_sym_247), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).aux_sym_7508 I' := by
  obtain ⟨I', g, hd, hg, h_step_42098, -⟩ := finset_eq_lem_107 I
  have left : I ⊆ I ∪ I' := Finset.subset_union_left
  have on : (Y'.move g.1).aux_sym_7508 I' := h_step_42098.ge.trans ((aux_sym_384.aux_iff_lem_1183 _).2 hY')
  obtain ⟨k, hk, keep, move⟩ := aux_eq_lem_5376 ((AuxNs2836.aux_le_lem_6321 left).trans hY)
    ((AuxNs2836.aux_le_lem_6321 left).trans hY') hg
    (by rw [aux_eq_lem_13047 left (le_inf hY hY'), aux_eq_lem_13047 left hY, aux_eq_lem_13047 left hY', h])
    (by rw [aux_eq_lem_1216 hd hY on, aux_eq_lem_13047 left hY, aux_eq_lem_13047 Finset.subset_union_right on])
  exact ⟨⟨k, _, hk⟩, I', hd, keep, move ▸ on⟩

end aux_sym_4249.FinsetNs4
