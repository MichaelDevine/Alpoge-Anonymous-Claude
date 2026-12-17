import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem aux_lem_7583 : auxDef_13729 := by
  intro cl aux_sym_6762 co lo aux_sym_1168 rc aux_sym_3555 aux_sym_8801 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have aux_sym_1508 := fun i => (aux_sym_3555 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have aux_sym_2212 : ∀ j i, M.aux_sym_4658 X n i (q j) ≤ 1 := fun j => (aux_lem_17857 hM aux_sym_6762 ht hg hn (hq j) 1).1 ((aux_lem_31098 hon).1 j).le
  have aux_sym_3679 : ∀ x ∈ D, ∀ h, (∀ i, M.aux_sym_4658 X n i h ≤ 1) → (∀ y ∉ D, y.aux_decl_218 (-(n * X.K y)) h) → ∀ j,
      aux_sym_7087 b.1 (aux_decl_138 X n (aux_sym_5619 M x) x j (aux_decl_27 X n a h))
        (auxDef_5497 S n (auxDef_12100 M) (M.sp x) j (auxDef_10302 S n (derivationDef_133 M a) (M.aux_sym_8801 X n h))) := fun x hx h aux_sym_6589 hr j => by
    rw [← show M.aux_sym_8801 X n (aux_decl_27 X n a h) = _ from funext fun i => (aux_sym_1508 i h (aux_sym_6589 i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (aux_sym_1508 _ h (aux_sym_6589 _)).1 (fun y hy e => ?_) j
    have h_step_27721 : y ∉ D := fun h_step_27721 => hy (hI.marks.1 h_step_27721 hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.aux_eq_lem_12895 cl.fld_1474)).2.1 (hI.aux_sym_889.2 y h_step_27721) h).2 n (hr y h_step_27721)
  have aux_sym_8639 := fun x hx j => aux_sym_3679 x hx (q j) (aux_sym_2212 j) fun y _ => by simpa using (aux_iff_lem_444 cl).1 (hq j) y
  have tail := fun j i => sum_le_of_finset_lem_56 hM (n := n) (i := i) D fun x hx => sum_le_of_finset_lem_56 hM (Finset.range N) fun l _ =>
    aux_le_lem_8189 hM (aux_sym_8639 x hx j (aux_sym_6568 l)) ((he x hx).2 l i)
  have aux_sym_3 : ∀ j j', ∃ l : L, aux_sym_7087 b.1 (m j j') l := fun j j' => by
    refine ((aux_sym_1168 L Ω F t ht hg X b S M hM).1 _).1 (((aux_lem_31098 hon).2 (m j) j').trans ?_)
    rw [aux_lem_17857 hM aux_sym_6762 ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (aux_le_lem_9956 hM (aux_sym_1508 i _ (aux_sym_2212 j i)).1 (tail j i).1).1
  choose m' hm' using aux_sym_3
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (sum_mem_of_finset_lem_57 _ fun j _ => hm' j j).add (sum_mem_of_finset_lem_57 _ fun x hx => sum_mem_of_finset_lem_57 _ fun j _ =>
      (aux_sym_3679 x hx _ ((he x hx).2 j) (fun y hy => ?_) _).aux_sym_60
        (((aux_sym_8801 L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (aux_lem_26779 _)))
    have aux_sym_8036 : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne aux_sym_8036] using (aux_iff_lem_444 cl).1 ((he x hx).1 j).1 y
  · have hd := sum_le_of_finset_lem_56 hM (n := n) (i := i) Finset.univ fun l _ => aux_le_lem_8189 hM (hm' j l) (aux_sym_2212 l i)
    have := (aux_le_lem_7954 hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (aux_sym_1508 i _ (aux_sym_2212 j i)).2] at this
    simpa [Finset.sum_apply] using this

end aux_sym_5167.AuxNs6291.AuxNs253
