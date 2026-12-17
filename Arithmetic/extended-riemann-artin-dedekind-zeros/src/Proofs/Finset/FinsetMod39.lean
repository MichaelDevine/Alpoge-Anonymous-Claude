module
public import Proofs.Measure.MeasureEventuallyFilterEq6
public import Proofs.Finset.FinsetIff3

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs6200
open AuxNs2836 aux_sym_1917
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' D : Finset N} {x x' : aux_sym_1917 N} {Y Y' Z : aux_sym_384 N}

private def aux_sym_4646 (I : Finset N) (a b : auxDef_77 N) : auxDef_77 N := fun n => if n ∈ I then b n else a n
private theorem aux_lem_16890 (a b : auxDef_77 N) : aux_sym_3124 I (aux_sym_4646 I a b) b := aux_iff_lem_2007.2 fun n hn => by simp [aux_sym_4646, hn]
private theorem aux_lem_20869 (a b : auxDef_77 N) : aux_sym_90 I a (aux_sym_4646 I a b) := aux_sym_8342.2 fun n hn => by simp [aux_sym_4646, hn]
private theorem aux_lem_18822 (h : Y.aux_sym_7508 I) {a b : auxDef_77 N} (e : aux_sym_3124 I a b) : Y a b := h e
private theorem aux_lem_10659 {r s : aux_sym_384 N} {a c b : auxDef_77 N} (h₁ : r a c) (h₂ : s c b) : (r ⊔ s) a b :=
  Setoid.trans' _ (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem aux_le_lem_10363 (hd : Disjoint I D) : aux_sym_90 I ≤ aux_sym_3124 D :=
  fun _ _ e => aux_iff_lem_2007.2 fun n hn => aux_sym_8342.1 e n (Finset.disjoint_right.1 hd hn)

theorem aux_eq_lem_15359 : aux_sym_3124 I ⊓ aux_sym_90 I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [aux_iff_lem_2007.1 e.1 n hn, aux_sym_8342.1 e.2 n hn]

theorem aux_eq_lem_6426 (h : Y.aux_sym_7508 I) : Y ⊓ aux_sym_90 I ⊔ aux_sym_3124 I = Y :=
  le_antisymm (sup_le inf_le_left h) fun a b e =>
    aux_lem_10659 ⟨Setoid.trans' Y e (Setoid.symm' Y (aux_lem_18822 h (aux_lem_16890 a b))),
        aux_lem_20869 a b⟩ (aux_lem_16890 a b)

theorem aux_le_lem_8482 (hY : Y.aux_sym_7508 I) (aux_sym_5944 : Z.aux_sym_7508 I) (hd : Disjoint I D) (h : Y ⊓ aux_sym_3124 D ≤ Z) : Y ≤ Z := fun a b e => by
  have hc : (Y ⊓ aux_sym_3124 D) a (aux_sym_4646 I a b) :=
    ⟨Setoid.trans' Y e (Setoid.symm' Y (aux_lem_18822 hY (aux_lem_16890 a b))), aux_le_lem_10363 hd (aux_lem_20869 a b)⟩
  exact Setoid.trans' Z (h hc) (aux_lem_18822 aux_sym_5944 (aux_lem_16890 a b))

theorem of_finset_lem_96 (x : aux_sym_1917 N) (I : Finset N) (t : ℝ) : (x.aux_decl_158 I t).aux_sym_7508 I := le_sup_right

theorem aux_lem_7015 (h : x.AuxNs6217 I) : Monotone (x.aux_decl_158 I) := fun _ _ hst => sup_le_sup_right (h.mono hst) _

theorem aux_eq_lem_14159 (h : x.AuxNs6217 I) {t : ℝ} (ht : 0 < t) : x.aux_decl_158 I t = x t := sup_eq_left.2 (h.pos t ht)

theorem aux_eq_lem_9700 (ϱ t : ℝ) : (x.lift ϱ I).aux_decl_158 I t = x.aux_decl_158 I (t - ϱ) := by
  simp only [aux_sym_1917.aux_decl_158, aux_sym_1917.lift]
  split_ifs
  · exact aux_eq_lem_6426 (of_finset_lem_96 x I _)
  · exact sup_eq_left.2 (of_finset_lem_96 x I _)

theorem aux_le_lem_4363 (h : Y.aux_sym_7508 I) (t : ℝ) : (F Y).aux_decl_158 I t = if t ≤ 0 then aux_sym_3124 I else if t ≤ 1 then Y else ⊤ := by
  simp only [aux_sym_1917.aux_decl_158, aux_sym_1917.F]
  split_ifs
  · simp
  · exact sup_eq_left.2 h
  · simp

theorem aux_le_lem_1916 (t : ℝ) : (aux_sym_256 : aux_sym_1917 N).aux_decl_158 I t = if t ≤ 0 then aux_sym_3124 I else ⊤ := by
  simp only [aux_sym_1917.aux_decl_158, aux_sym_1917.aux_sym_256, aux_sym_1917.F]
  split_ifs <;> first | linarith | simp

theorem aux_le_lem_9036 (t : ℝ) : (F (aux_sym_3124 I)).aux_decl_158 I t = if t ≤ 1 then aux_sym_3124 I else ⊤ := by
  simp only [aux_sym_1917.aux_decl_158, aux_sym_1917.F]
  split_ifs <;> first | linarith | simp

theorem aux_le_lem_232 (t : ℝ) : (aux_sym_8411 ⊤ I).aux_decl_158 I t = if t ≤ -1 then aux_sym_3124 I else ⊤ := by
  simp only [aux_sym_1917.aux_decl_158, aux_sym_1917.aux_sym_8411]
  split_ifs
  · simp
  · exact aux_eq_lem_6426 le_top
  · simp

theorem aux_eq_lem_11063 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).aux_decl_158 I t = (x.aux_decl_158 I t).move g := by
  simp only [aux_sym_1917.aux_decl_158, aux_sym_1917.move]
  rw [aux_sym_384.aux_eq_lem_11064, hg.eq_of_finset_lem_403.1]

theorem aux_eq_lem_3444 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').aux_decl_158 (I ∪ I') t = x.aux_decl_158 I t ⊓ x'.aux_decl_158 I' t := by
  simp only [aux_sym_1917.aux_decl_158, aux_sym_1917.add]
  split_ifs with ht
  · apply le_antisymm
    · have hx : x t ≤ aux_sym_90 I := (h.neg t ht).le.trans inf_le_right
      have hx' : x' t ≤ aux_sym_90 I' := (h'.neg t ht).le.trans inf_le_right
      refine sup_le (sup_le (le_inf le_sup_left ?_) (le_inf ?_ le_sup_left)) (le_inf ?_ ?_)
      · exact hx.trans ((aux_le_lem_10363 hd).trans le_sup_right)
      · exact hx'.trans ((aux_le_lem_10363 hd.symm).trans le_sup_right)
      · exact (aux_le_lem_6321 Finset.subset_union_left).trans le_sup_right
      · exact (aux_le_lem_6321 Finset.subset_union_right).trans le_sup_right
    · intro a b e
      have hac : x t a (aux_sym_4646 I a b) := by
        rw [h.neg t ht]
        exact ⟨Setoid.trans' _ e.1 (Setoid.symm' _ (aux_lem_18822 (of_finset_lem_96 x I t) (aux_lem_16890 a b))),
            aux_lem_20869 a b⟩
      have hcd : x' t (aux_sym_4646 I a b) (aux_sym_4646 I' (aux_sym_4646 I a b) b) := by
        rw [h'.neg t ht]
        refine ⟨?_, aux_lem_20869 _ b⟩
        have hca := Setoid.symm' _ (aux_lem_18822 (of_finset_lem_96 x' I' t) (aux_le_lem_10363 hd (aux_lem_20869 a b)))
        exact Setoid.trans' _ hca (Setoid.trans' _ e.2
          (Setoid.symm' _ (aux_lem_18822 (of_finset_lem_96 x' I' t) (aux_lem_16890 _ b))))
      refine aux_lem_10659 (aux_lem_10659 hac hcd) (aux_iff_lem_2007.2 fun n hn => ?_)
      by_cases h1 : n ∈ I'
      · simp [aux_sym_4646, h1]
      · simp [aux_sym_4646, h1, (Finset.mem_union.1 hn).resolve_right h1]
  · have ht' : 0 < t := not_le.1 ht
    rw [sup_eq_left.2 (h.pos t ht'), sup_eq_left.2 (h'.pos t ht')]
    exact sup_eq_left.2 (le_inf ((aux_le_lem_6321 Finset.subset_union_left).trans (h.pos t ht'))
      ((aux_le_lem_6321 Finset.subset_union_right).trans (h'.pos t ht')))

theorem aux_eq_lem_16512 (h : x.AuxNs6217 I) (hd : Disjoint I D) (t : ℝ) :
    x.aux_decl_158 (I ∪ D) t = x.aux_decl_158 I t ⊓ (aux_sym_256 : aux_sym_1917 N).aux_decl_158 D t := by
  have := aux_eq_lem_3444 h (aux_sym_4249.aux_sym_1917.aux_lem_14245 (I := D)) hd t
  rwa [aux_sym_4249.aux_sym_1917.aux_sym_627] at this

theorem aux_le_lem_5921 (hY : Y.aux_sym_7508 I) (p : Prop) [Decidable p] :
    Y ≤ (if p then aux_sym_3124 I else ⊤) ∨ (if p then aux_sym_3124 I else ⊤) ≤ Y := by
  split_ifs
  exacts [Or.inr hY, Or.inl le_top]

end aux_sym_4249.AuxNs6200
