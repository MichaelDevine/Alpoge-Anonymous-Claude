module

public import Proofs.Measure.MeasureSubgroupFilter3
public import Proofs.Finset.FinsetIff

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs2160
open AuxNs2836
set_option linter.unusedSectionVars false
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : aux_sym_384 N}

def aux_sym_4646 (I : Finset N) (a b : auxDef_77 N) : auxDef_77 N := fun n => if n ∈ I then b n else a n

theorem aux_lem_16890 (a b : auxDef_77 N) : aux_sym_3124 I (aux_sym_4646 I a b) b := aux_iff_lem_2007.2 fun _ hn => ite_eq_left hn
theorem aux_lem_20869 (a b : auxDef_77 N) : aux_sym_90 I a (aux_sym_4646 I a b) := aux_sym_8342.2 fun _ hn => (ite_eq_right hn).symm

theorem aux_eq_lem_8215 {a b : auxDef_77 N} (h : aux_sym_90 I a b) : aux_sym_4646 I a b = b := by
  funext n
  by_cases hn : n ∈ I
  exacts [ite_eq_left hn, (ite_eq_right hn).trans (aux_sym_8342.1 h n hn)]

theorem aux_eq_lem_4116 (c : auxDef_77 N) {a b : auxDef_77 N} (h : aux_sym_3124 I a b) : aux_sym_4646 I c a = aux_sym_4646 I c b := by
  funext n
  by_cases hn : n ∈ I
  · simp only [aux_sym_4646, hn, ite_true, aux_iff_lem_2007.1 h n hn]
  · simp only [aux_sym_4646, hn, ite_false]

theorem aux_eq_lem_10240 (c a : auxDef_77 N) : aux_sym_4646 I' c (aux_sym_4646 I c a) = aux_sym_4646 (I ∩ I') c a := by
  funext n
  by_cases hn : n ∈ I <;> by_cases hn' : n ∈ I' <;> simp [aux_sym_4646, hn, hn']

theorem aux_le_lem_10363 (hd : Disjoint I I') : aux_sym_90 I ≤ aux_sym_3124 I' :=
  fun _ _ e => aux_iff_lem_2007.2 fun n hn => aux_sym_8342.1 e n (Finset.disjoint_right.1 hd hn)

theorem aux_eq_lem_15359 : aux_sym_3124 I ⊓ aux_sym_90 I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [aux_iff_lem_2007.1 e.1 n hn, aux_sym_8342.1 e.2 n hn]

theorem aux_eq_lem_12733 (h : Y ≤ aux_sym_3124 I) : Y ⊓ aux_sym_90 I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans aux_eq_lem_15359.le)

theorem aux_lem_8854 (h : Y.aux_sym_7508 I) (le : I ⊆ I') : Y.aux_sym_7508 I' := (aux_le_lem_6321 le).trans h

theorem aux_lem_26568 (h : Y.aux_sym_7508 I) (h' : Y'.aux_sym_7508 I') : (Y ⊓ Y').aux_sym_7508 (I ∪ I') :=
  le_inf (aux_lem_8854 h Finset.subset_union_left) (aux_lem_8854 h' Finset.subset_union_right)

theorem aux_lem_4957 (h : Y.aux_sym_7508 I) (h' : Y.aux_sym_7508 I') : Y.aux_sym_7508 (I ∩ I') := fun a b e =>
  Y.trans (h' (aux_iff_lem_2007.2 fun n hn => by
    by_cases hI : n ∈ I
    · rw [aux_sym_4646, ite_eq_left hI, aux_iff_lem_2007.1 e n (Finset.mem_inter.2 ⟨hI, hn⟩)]
    · rw [aux_sym_4646, ite_eq_right hI])) (h (aux_lem_16890 a b))

theorem aux_eq_lem_6426 (h : Y.aux_sym_7508 I) : Y ⊓ aux_sym_90 I ⊔ aux_sym_3124 I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ aux_sym_90 I) a (aux_sym_4646 I a b) := ⟨Y.trans e (Y.symm (h (aux_lem_16890 a b))), aux_lem_20869 a b⟩
  exact (Y ⊓ aux_sym_90 I ⊔ aux_sym_3124 I).trans (le_sup_left (a := Y ⊓ aux_sym_90 I) h₁) (le_sup_right (b := aux_sym_3124 I) (aux_lem_16890 a b))

theorem aux_eq_lem_7346 (h : Y.aux_sym_7508 I) (h' : Y'.aux_sym_7508 I') (hd : Disjoint I I') :
    Y ⊓ aux_sym_90 I ⊔ Y' ⊓ aux_sym_90 I' = Y ⊓ Y' ⊓ aux_sym_90 (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left ?_) ?_) (le_inf (le_inf ?_ inf_le_left) ?_))
    fun a b e => ?_
  · exact inf_le_right.trans ((aux_le_lem_10363 hd).trans h')
  · exact inf_le_right.trans (aux_le_lem_2711 Finset.subset_union_left)
  · exact inf_le_right.trans ((aux_le_lem_10363 hd.symm).trans h)
  · exact inf_le_right.trans (aux_le_lem_2711 Finset.subset_union_right)
  have h₁ : (Y ⊓ aux_sym_90 I) a (aux_sym_4646 I a b) := ⟨Y.trans e.1.1 (Y.symm (h (aux_lem_16890 a b))), aux_lem_20869 a b⟩
  have h₂ : (Y' ⊓ aux_sym_90 I') (aux_sym_4646 I a b) b := by
    refine ⟨Y'.trans (Y'.symm (h' (aux_le_lem_10363 hd (aux_lem_20869 a b)))) e.1.2, aux_sym_8342.2 fun n hn => ?_⟩
    by_cases hI : n ∈ I
    · exact ite_eq_left hI
    · exact (ite_eq_right hI).trans (aux_sym_8342.1 e.2 n (by simp [hI, hn]))
  exact Setoid.trans' _ (le_sup_left (b := Y' ⊓ aux_sym_90 I') h₁) (le_sup_right (a := Y ⊓ aux_sym_90 I) h₂)

def AuxNs5469 (I : Finset N) (Z : aux_sym_384 N) : Prop := ∀ c a b, Z a b → Z (aux_sym_4646 I c a) (aux_sym_4646 I c b)

theorem aux_lem_6793 (h : Y.aux_sym_7508 I) : AuxNs5469 I (Y ⊓ aux_sym_90 I) := fun c a b e =>
  ⟨Y.trans (h (aux_lem_16890 c a)) (Y.trans e.1 (Y.symm (h (aux_lem_16890 c b)))),
    (aux_sym_90 I).trans ((aux_sym_90 I).symm (aux_lem_20869 c a)) (aux_lem_20869 c b)⟩

theorem AuxNs5469.aux_lem_4 (h : AuxNs5469 I Z) (h' : AuxNs5469 I' Z) : AuxNs5469 (I ∩ I') Z := fun c a b e => by
  simpa only [aux_eq_lem_10240] using h' c _ _ (h c a b e)

theorem AuxNs5469.aux_eq_lem_8196 (h : AuxNs5469 I Z) (le : Z ≤ aux_sym_90 I) : Z = (Z ⊔ aux_sym_3124 I) ⊓ aux_sym_90 I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have hle : Z ⊔ aux_sym_3124 I ≤ Setoid.comap (aux_sym_4646 I a) Z :=
    sup_le (h a) fun u v huv => by
      change Z (aux_sym_4646 I a u) (aux_sym_4646 I a v)
      rw [aux_eq_lem_4116 a huv]
  have := hle e.1
  change Z (aux_sym_4646 I a a) (aux_sym_4646 I a b) at this
  rwa [aux_eq_lem_8215 ((aux_sym_90 I).refl' a), aux_eq_lem_8215 e.2] at this

theorem aux_le_lem_2438 (h : Z ≤ aux_sym_90 I) (h' : Z ≤ aux_sym_90 I') : Z ≤ aux_sym_90 (I ∩ I') := fun a b e =>
  aux_sym_8342.2 fun n hn => by
    by_cases hI : n ∈ I
    exacts [aux_sym_8342.1 (h' e) n fun hI' => hn (Finset.mem_inter.2 ⟨hI, hI'⟩), aux_sym_8342.1 (h e) n hI]

theorem aux_eq_lem_6696 (g : Equiv.Perm (auxDef_77 N)) : (⊥ : aux_sym_384 N).move g = ⊥ := (auxDef_9082 g).map_bot
theorem aux_eq_lem_16312 (g : Equiv.Perm (auxDef_77 N)) : (⊤ : aux_sym_384 N).move g = ⊤ := (auxDef_9082 g).map_top

theorem aux_eq_lem_9596 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (aux_sym_90 I').move g = aux_sym_90 I' := by
  have split : aux_sym_90 I' = aux_sym_3124 I ⊓ aux_sym_90 (I ∪ I') := by
    refine le_antisymm (le_inf (aux_le_lem_10363 hd.symm) (aux_le_lem_2711 Finset.subset_union_right)) fun a b e => ?_
    refine aux_sym_8342.2 fun n hn => ?_
    by_cases hI : n ∈ I
    exacts [aux_iff_lem_2007.1 e.1 n hI, aux_sym_8342.1 e.2 n (by simp [hI, hn])]
  rw [split, aux_sym_384.aux_eq_lem_387, hg.eq_of_finset_lem_403.1, (hg.mono Finset.subset_union_left).eq_of_finset_lem_403.2]

theorem aux_lem_32196 {g r : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (h₁ : (aux_sym_3124 I).move r = aux_sym_3124 I')
    (h₂ : (aux_sym_90 I).move r = aux_sym_90 I') : Renaming (r * g * r⁻¹) I' := by
  rw [Renaming, ← h₁, ← h₂]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · simpa [aux_iff_lem_1832, Equiv.Perm.inv_def] using hg.1 (r.symm ω)
  · simpa [aux_iff_lem_1832, Equiv.Perm.inv_def] using hg.2 _ _ (aux_iff_lem_1832.1 e)

end aux_sym_4249.AuxNs2160
