module
public import Proofs.Measure.MeasureSubgroupFilter6
public import Proofs.Finset.FinsetIff3

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs2160
open AuxNs2836
set_option linter.unusedSectionVars false
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : aux_sym_384 N}

def aux_sym_4646 (I : Finset N) (a b : auxDef_77 N) : auxDef_77 N := fun n => if n ∈ I then b n else a n

theorem aux_lem_16890 (a b : auxDef_77 N) : aux_sym_3124 I (aux_sym_4646 I a b) b := aux_iff_lem_2007.2 fun _ hn => ite_eq_left hn
theorem aux_lem_20869 (a b : auxDef_77 N) : aux_sym_90 I a (aux_sym_4646 I a b) := aux_sym_8342.2 fun _ hn => (ite_eq_right
    hn).symm

theorem aux_eq_lem_8215 {a b : auxDef_77 N} (h : aux_sym_90 I a b) : aux_sym_4646 I a b = b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [aux_sym_4646, hn, aux_sym_8342.1 h n]

theorem aux_eq_lem_4116 (c : auxDef_77 N) {a b : auxDef_77 N} (h : aux_sym_3124 I a b) : aux_sym_4646 I c a = aux_sym_4646 I c b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [aux_sym_4646, hn, aux_iff_lem_2007.1 h n]

theorem aux_eq_lem_10240 (c a : auxDef_77 N) : aux_sym_4646 I' c (aux_sym_4646 I c a) = aux_sym_4646 (I ∩ I') c a :=
  funext fun n => by by_cases h₁ : n ∈ I <;> by_cases h₂ : n ∈ I' <;> simp [aux_sym_4646, h₁, h₂]

theorem aux_le_lem_10363 (hd : Disjoint I I') : aux_sym_90 I ≤ aux_sym_3124 I' :=
  fun _ _ e => aux_iff_lem_2007.2 fun n hn => aux_sym_8342.1 e n (Finset.disjoint_right.1 hd hn)

theorem aux_eq_lem_15359 : aux_sym_3124 I ⊓ aux_sym_90 I = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n =>
  if hn : n ∈ I then aux_iff_lem_2007.1 e.1 n hn else aux_sym_8342.1 e.2 n hn

theorem aux_eq_lem_12733 (h : Y ≤ aux_sym_3124 I) : Y ⊓ aux_sym_90 I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans aux_eq_lem_15359.le)

theorem aux_lem_8854 (h : Y.aux_sym_7508 I) (le : I ⊆ I') : Y.aux_sym_7508 I' := (aux_le_lem_6321 le).trans h

theorem aux_lem_26568 (h : Y.aux_sym_7508 I) (h' : Y'.aux_sym_7508 I') : (Y ⊓ Y').aux_sym_7508 (I ∪ I') :=
  le_inf (aux_lem_8854 h Finset.subset_union_left) (aux_lem_8854 h' Finset.subset_union_right)

theorem aux_lem_4957 (h : Y.aux_sym_7508 I) (h' : Y.aux_sym_7508 I') : Y.aux_sym_7508 (I ∩ I') := fun a b e =>
  Y.trans (h' (aux_iff_lem_2007.2 fun n hn => by by_cases hI : n ∈ I <;> simp [aux_sym_4646, hI, hn, aux_iff_lem_2007.1 e
      n]))
    (h (aux_lem_16890 a b))

theorem aux_eq_lem_6426 (h : Y.aux_sym_7508 I) : Y ⊓ aux_sym_90 I ⊔ aux_sym_3124 I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  exact (Y ⊓ aux_sym_90 I ⊔ aux_sym_3124 I).trans
    (le_sup_left (a := Y ⊓ aux_sym_90 I) ⟨Y.trans e (Y.symm (h (aux_lem_16890 a b))), aux_lem_20869 a b⟩)
    (le_sup_right (b := aux_sym_3124 I) (aux_lem_16890 a b))

theorem aux_eq_lem_7346 (h : Y.aux_sym_7508 I) (h' : Y'.aux_sym_7508 I') (hd : Disjoint I I') :
    Y ⊓ aux_sym_90 I ⊔ Y' ⊓ aux_sym_90 I' = Y ⊓ Y' ⊓ aux_sym_90 (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left (inf_le_right.trans ((aux_le_lem_10363
      hd).trans h')))
    (inf_le_right.trans (aux_le_lem_2711 Finset.subset_union_left))) (le_inf (le_inf (inf_le_right.trans
    ((aux_le_lem_10363 hd.symm).trans
        h)) inf_le_left) (inf_le_right.trans (aux_le_lem_2711 Finset.subset_union_right))))
    fun a b e => ?_
  obtain ⟨⟨aux_sym_7699, eY'⟩, aux_sym_5086⟩ := e
  have h_step_5202 : aux_sym_3124 I' (aux_sym_4646 I a b) a := aux_iff_lem_2007.2 fun n hn => ite_eq_right (Finset.disjoint_right.1
      hd hn)
  have hcb : aux_sym_90 I' (aux_sym_4646 I a b) b :=
    aux_sym_8342.2 fun n hn => by by_cases hI : n ∈ I <;> simp [aux_sym_4646, hI, hn, aux_sym_8342.1 aux_sym_5086 n]
  exact (Y ⊓ aux_sym_90 I ⊔ Y' ⊓ aux_sym_90 I').trans
    (le_sup_left (a := Y ⊓ aux_sym_90 I) ⟨Y.trans aux_sym_7699 (Y.symm (h (aux_lem_16890 a b))), aux_lem_20869 a b⟩)
    (le_sup_right (b := Y' ⊓ aux_sym_90 I') ⟨Y'.trans (h' h_step_5202) eY', hcb⟩)

def AuxNs5469 (I : Finset N) (Z : aux_sym_384 N) : Prop := ∀ c a b, Z a b → Z (aux_sym_4646 I c a) (aux_sym_4646 I c b)

theorem aux_lem_6793 (h : Y.aux_sym_7508 I) : AuxNs5469 I (Y ⊓ aux_sym_90 I) := fun c a b e =>
  ⟨Y.trans (h (aux_lem_16890 c a)) (Y.trans e.1 (Y.symm (h (aux_lem_16890 c b)))),
    aux_sym_8342.2 fun _ hn => (ite_eq_right hn).trans (ite_eq_right hn).symm⟩

theorem AuxNs5469.aux_lem_4 (h : AuxNs5469 I Z) (h' : AuxNs5469 I' Z) : AuxNs5469 (I ∩ I') Z := fun c a b e => by
  rw [← aux_eq_lem_10240, ← aux_eq_lem_10240]
  exact h' c _ _ (h c a b e)

theorem AuxNs5469.aux_eq_lem_8196 (h : AuxNs5469 I Z) (le : Z ≤ aux_sym_90 I) : Z = (Z ⊔ aux_sym_3124 I) ⊓ aux_sym_90 I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have := sup_le (a := Z) (b := aux_sym_3124 I) (c := Setoid.comap (aux_sym_4646 I a) Z) (fun x y e' => h a x y e')
    (fun x y e' => by change Z (aux_sym_4646 I a x) (aux_sym_4646 I a y); rw [aux_eq_lem_4116 a e']) e.1
  change Z (aux_sym_4646 I a a) (aux_sym_4646 I a b) at this
  rwa [aux_eq_lem_8215 ((aux_sym_90 I).refl' a), aux_eq_lem_8215 e.2] at this

theorem aux_le_lem_2438 (h : Z ≤ aux_sym_90 I) (h' : Z ≤ aux_sym_90 I') : Z ≤ aux_sym_90 (I ∩ I') := fun _ _ e =>
  aux_sym_8342.2 fun n hn => by
    rcases not_and_or.1 (Finset.mem_inter.not.1 hn) with hn | hn
    exacts [aux_sym_8342.1 (h e) n hn, aux_sym_8342.1 (h' e) n hn]

theorem aux_eq_lem_6696 (g : Equiv.Perm (auxDef_77 N)) : (⊥ : aux_sym_384 N).move g = ⊥ := (auxDef_9082 g).map_bot
theorem aux_eq_lem_16312 (g : Equiv.Perm (auxDef_77 N)) : (⊤ : aux_sym_384 N).move g = ⊤ := (auxDef_9082 g).map_top

private theorem aux_lem_19416 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (hd : Disjoint I I')
    {x y : auxDef_77 N} (e : aux_sym_90 I' x y) : aux_sym_90 I' (g x) (g y) := aux_sym_8342.2 fun n hn => by
  by_cases hI : n ∈ I
  · exact aux_iff_lem_2007.1 (hg.2 x y (aux_iff_lem_2007.2 fun m hm => aux_sym_8342.1 e m (Finset.disjoint_left.1 hd
      hm))) n hI
  · rw [aux_sym_8342.1 (hg.1 x) n hI, aux_sym_8342.1 (hg.1 y) n hI]
    exact aux_sym_8342.1 e n hn

theorem aux_eq_lem_9596 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (aux_sym_90 I').move g = aux_sym_90 I' :=
  Setoid.ext fun a b => ⟨fun e => by simpa only [Equiv.apply_symm_apply] using aux_lem_19416 hg hd e,
    fun e => aux_lem_19416 hg.aux_decl_130 hd e⟩

theorem aux_lem_32196 {g r : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (h₁ : (aux_sym_3124 I).move r = aux_sym_3124
    I')
    (h₂ : (aux_sym_90 I).move r = aux_sym_90 I') : Renaming (r * g * r⁻¹) I' := by
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · rw [← h₂]; change aux_sym_90 I (r.symm (r _)) _; rw [Equiv.symm_apply_apply]; exact hg.1 _
  · rw [← h₁] at e ⊢; change aux_sym_3124 I (r.symm (r _)) (r.symm (r _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hg.2 _ _ e

end aux_sym_4249.AuxNs2160
