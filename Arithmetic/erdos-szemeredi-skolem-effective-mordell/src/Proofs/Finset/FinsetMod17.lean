module

public import Proofs.Measure.MeasureEventuallyFilterEq3
public import Proofs.Finset.FinsetIff

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs6200
open AuxNs2836 aux_sym_1917
set_option linter.unusedSectionVars false
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' D : Finset N} {x x' : aux_sym_1917 N} {Y Y' Z : aux_sym_384 N}

private def aux_sym_4646 (I : Finset N) (a b : auxDef_77 N) : auxDef_77 N := fun n => if n ∈ I then b n else a n

private theorem aux_lem_16890 (a b : auxDef_77 N) : aux_sym_3124 I (aux_sym_4646 I a b) b := aux_iff_lem_2007.2 fun _ hn => ite_eq_left hn
private theorem aux_lem_20869 (a b : auxDef_77 N) : aux_sym_90 I a (aux_sym_4646 I a b) := aux_sym_8342.2 fun _ hn => (ite_eq_right hn).symm

theorem aux_le_lem_10363 (hd : Disjoint I D) : aux_sym_90 I ≤ aux_sym_3124 D :=
  fun _ _ e => aux_iff_lem_2007.2 fun n hn => aux_sym_8342.1 e n (Finset.disjoint_right.1 hd hn)

theorem aux_eq_lem_15359 : aux_sym_3124 I ⊓ aux_sym_90 I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [aux_iff_lem_2007.1 e.1 n hn, aux_sym_8342.1 e.2 n hn]

theorem aux_eq_lem_6426 (h : Y.aux_sym_7508 I) : Y ⊓ aux_sym_90 I ⊔ aux_sym_3124 I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ aux_sym_90 I) a (aux_sym_4646 I a b) := ⟨Y.trans e (Y.symm (h (aux_lem_16890 a b))), aux_lem_20869 a b⟩
  exact (Y ⊓ aux_sym_90 I ⊔ aux_sym_3124 I).trans (le_sup_left (a := Y ⊓ aux_sym_90 I) h₁) (le_sup_right (b := aux_sym_3124 I) (aux_lem_16890 a b))

theorem aux_le_lem_8482 (hY : Y.aux_sym_7508 I) (aux_sym_5944 : Z.aux_sym_7508 I) (hd : Disjoint I D) (h : Y ⊓ aux_sym_3124 D ≤ Z) : Y ≤ Z :=
  fun a b e => Z.trans (h ⟨Y.trans e (Y.symm (hY (aux_lem_16890 a b))), aux_le_lem_10363 hd (aux_lem_20869 a b)⟩) (aux_sym_5944 (aux_lem_16890 a b))

theorem of_finset_lem_96 (x : aux_sym_1917 N) (I : Finset N) (t : ℝ) : (x.aux_decl_158 I t).aux_sym_7508 I := le_sup_right

theorem aux_lem_7015 (h : x.AuxNs6217 I) : Monotone (x.aux_decl_158 I) := fun _ _ st => sup_le_sup_right (h.mono st) _

theorem aux_eq_lem_14159 (h : x.AuxNs6217 I) {t : ℝ} (ht : 0 < t) : x.aux_decl_158 I t = x t := sup_eq_left.2 (h.pos t ht)

theorem aux_eq_lem_9700 (ϱ t : ℝ) : (x.lift ϱ I).aux_decl_158 I t = x.aux_decl_158 I (t - ϱ) := by
  rw [aux_sym_1917.aux_decl_158, aux_sym_1917.lift]
  split_ifs
  exacts [aux_eq_lem_6426 (of_finset_lem_96 x I _), sup_eq_left.2 (of_finset_lem_96 x I _)]

theorem aux_le_lem_4363 (h : Y.aux_sym_7508 I) (t : ℝ) : (F Y).aux_decl_158 I t = if t ≤ 0 then aux_sym_3124 I else if t ≤ 1 then Y else ⊤ := by
  rw [aux_sym_1917.aux_decl_158, F]
  split_ifs
  exacts [bot_sup_eq _, sup_eq_left.2 h, top_sup_eq _]

theorem aux_le_lem_1916 (t : ℝ) : (aux_sym_256 : aux_sym_1917 N).aux_decl_158 I t = if t ≤ 0 then aux_sym_3124 I else ⊤ := by
  rw [aux_sym_256, aux_le_lem_4363 le_top, ite_self]

theorem aux_le_lem_9036 (t : ℝ) : (F (aux_sym_3124 I)).aux_decl_158 I t = if t ≤ 1 then aux_sym_3124 I else ⊤ := by
  rw [aux_le_lem_4363 le_rfl]
  split_ifs with h₀ h₁
  exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]

theorem aux_le_lem_232 (t : ℝ) : (aux_sym_8411 ⊤ I).aux_decl_158 I t = if t ≤ -1 then aux_sym_3124 I else ⊤ := by
  rw [aux_sym_1917.aux_decl_158, aux_sym_8411]
  split_ifs
  exacts [bot_sup_eq _, aux_eq_lem_6426 le_top, top_sup_eq _]

theorem aux_eq_lem_11063 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).aux_decl_158 I t = (x.aux_decl_158 I t).move g := by
  rw [aux_sym_1917.aux_decl_158, aux_sym_1917.aux_decl_158, aux_sym_384.aux_eq_lem_11064, hg.eq_of_finset_lem_403.1]
  rfl

theorem aux_eq_lem_3444 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').aux_decl_158 (I ∪ I') t = x.aux_decl_158 I t ⊓ x'.aux_decl_158 I' t := by
  have le : aux_sym_3124 (I ∪ I') ≤ x.aux_decl_158 I t ⊓ x'.aux_decl_158 I' t :=
    le_inf ((aux_le_lem_6321 Finset.subset_union_left).trans (of_finset_lem_96 x I t))
      ((aux_le_lem_6321 Finset.subset_union_right).trans (of_finset_lem_96 x' I' t))
  rw [aux_sym_1917.aux_decl_158, aux_sym_1917.add]
  split_ifs with ht
  · rw [h.neg t ht, h'.neg t ht]
    refine le_antisymm (sup_le (sup_le (le_inf inf_le_left ?_) (le_inf ?_ inf_le_left)) le) fun a b e => ?_
    · exact inf_le_right.trans ((aux_le_lem_10363 hd).trans (of_finset_lem_96 x' I' t))
    · exact inf_le_right.trans ((aux_le_lem_10363 hd.symm).trans (of_finset_lem_96 x I t))
    ·
      have h₁ : (x.aux_decl_158 I t ⊓ aux_sym_90 I) a (aux_sym_4646 I a b) :=
        ⟨(x.aux_decl_158 I t).trans e.1 ((x.aux_decl_158 I t).symm (of_finset_lem_96 x I t (aux_lem_16890 a b))), aux_lem_20869 a b⟩
      have h₂ : (x'.aux_decl_158 I' t ⊓ aux_sym_90 I') (aux_sym_4646 I a b) (aux_sym_4646 I' (aux_sym_4646 I a b) b) :=
        ⟨(x'.aux_decl_158 I' t).trans ((x'.aux_decl_158 I' t).symm (of_finset_lem_96 x' I' t (aux_le_lem_10363 hd (aux_lem_20869 a b))))
          ((x'.aux_decl_158 I' t).trans e.2 ((x'.aux_decl_158 I' t).symm (of_finset_lem_96 x' I' t (aux_lem_16890 _ b)))), aux_lem_20869 _ b⟩
      have h₃ : aux_sym_3124 (I ∪ I') (aux_sym_4646 I' (aux_sym_4646 I a b) b) b := aux_iff_lem_2007.2 fun n hn => by
        rcases Finset.mem_union.1 hn with hn | hn <;> simp [aux_sym_4646, hn]
      exact Setoid.trans' _ (le_sup_left (b := aux_sym_3124 (I ∪ I')) (Setoid.trans' _
        (le_sup_left (b := x'.aux_decl_158 I' t ⊓ aux_sym_90 I') h₁) (le_sup_right (a := x.aux_decl_158 I t ⊓ aux_sym_90 I) h₂)))
        (le_sup_right (b := aux_sym_3124 (I ∪ I')) h₃)
  · rw [← aux_eq_lem_14159 h (not_le.1 ht), ← aux_eq_lem_14159 h' (not_le.1 ht), sup_eq_left.2 le]

theorem aux_eq_lem_16512 (h : x.AuxNs6217 I) (hd : Disjoint I D) (t : ℝ) :
    x.aux_decl_158 (I ∪ D) t = x.aux_decl_158 I t ⊓ (aux_sym_256 : aux_sym_1917 N).aux_decl_158 D t := by
  rw [← aux_eq_lem_3444 h aux_sym_1917.aux_lem_14245 hd, aux_sym_627]

theorem aux_le_lem_5921 (hY : Y.aux_sym_7508 I) (p : Prop) [Decidable p] :
    Y ≤ (if p then aux_sym_3124 I else ⊤) ∨ (if p then aux_sym_3124 I else ⊤) ≤ Y := by
  split_ifs
  exacts [.inr hY, .inl le_top]

end aux_sym_4249.AuxNs6200
