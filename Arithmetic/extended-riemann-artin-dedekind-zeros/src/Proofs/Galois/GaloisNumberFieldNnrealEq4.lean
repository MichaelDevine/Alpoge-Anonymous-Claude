module

public import Proofs.Galois.GaloisNumberFieldMatrix14
public import Proofs.Finset.FinsetMod41

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs3796

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finset_eq_lem_78 {h : AuxStruct6 L} {p : aux_sym_360 L} (s : AuxNs343 h p) (J₀ : Finset aux_sym_247)
    (hs : ∀ z ∈ s.aux_sym_9445, AuxNs6681 J₀ z) {I₀ J : Finset aux_sym_247} (hIJ : Disjoint I₀ J) :
    ∃ σ : aux_sym_4202 aux_sym_247, (h.aux_sym_2198 p).aux_decl_812 σ s.aux_sym_283 = s.aux_sym_283 ∧
      (∀ x : h.W.M.F, AuxNs6681 I₀ x → σ • (auxDef_8594 h.toExt).φ x = (auxDef_8594 h.toExt).φ x) ∧
      ∃ aux_sym_2506 : Finset aux_sym_247, AuxNs3832 aux_sym_2506 ∧ Disjoint aux_sym_2506 J₀ ∧
        ∀ x : h.W.M.F, AuxNs6681 J x → AuxNs6681 aux_sym_2506 (σ • (auxDef_8594 h.toExt).φ x) := by
  classical
  let h_step_15852 : h.W.M.F → Finset aux_sym_247 := fun z => if hz : z ∈ s.aux_sym_9445 then (s.aux_sym_3399 z hz).choose else ∅
  have h_step_15904 : ∀ z ∈ s.aux_sym_9445, AuxNs3832 (h_step_15852 z) ∧ AuxNs6681 (h_step_15852 z) z := fun z hz => by
    simp only [h_step_15852, dif_pos hz]
    exact (s.aux_sym_3399 z hz).choose_spec
  let D : Finset aux_sym_247 := J.image (aux_sym_247.aux_sym_240 0)
  let A : Finset aux_sym_247 := J₀ ∪ (I₀ ∪ J).image (aux_sym_247.aux_sym_240 0) ∪ s.aux_sym_9445.toFinset.biUnion h_step_15852
  let c : ℕ := A.sup Prod.snd + 1
  have hA : ∀ n ∈ A, n.2 < c := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hn)
  have hDA : D ⊆ A := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨m, Finset.mem_union_right _ hm, rfl⟩))
  have hc : ∀ n ∈ D, n.2 < c := fun n hn => hA n (hDA hn)
  have hoff : ∀ n, aux_sym_247.aux_sym_240 c n ∉ A := fun n hn =>
    absurd (hA _ hn) (not_lt.2 (Nat.left_le_pair c n.2))
  obtain ⟨σ, hσ⟩ := exists_of_finset_lem_4 D hc
  have h_step_55918 : Renaming σ.1 (D ∪ D.image (aux_sym_247.aux_sym_240 c)) := (AuxNs4454.renaming hσ).1
  have h_step_46070 : Disjoint (D.image (aux_sym_247.aux_sym_240 c)) A := by
    rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact hoff m hnA
  have hdisj : ∀ I : Finset aux_sym_247, I ⊆ A → Disjoint I D → Disjoint I (D ∪ D.image (aux_sym_247.aux_sym_240 c)) :=
    fun I hI hID => Finset.disjoint_union_right.2 ⟨hID, (h_step_46070.mono_right hI).symm⟩
  have hz : ∀ z ∈ s.aux_sym_9445, σ • z = z := fun z hz => by
    obtain ⟨hF, hL⟩ := h_step_15904 z hz
    refine hL σ _ h_step_55918 (hdisj _ ?_ ?_)
    · intro n hn
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, List.mem_toFinset.2 hz, hn⟩)
    · rw [Finset.disjoint_left]
      intro n hn h_step_25156
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 h_step_25156
      exact hF _ hn m rfl
  have h_step_23863 : ∀ (l : List h.W.M.F) (n : (h.aux_sym_7739 p).T.toAuxStruct262.X), (∀ z ∈ l, σ • z = z) →
      (h.aux_sym_2198 p).aux_decl_812 σ n = n →
        (h.aux_sym_2198 p).aux_decl_812 σ (l.foldl (aux_sym_7026 (h.aux_sym_7739 p)) n) = l.foldl (aux_sym_7026 (h.aux_sym_7739 p)) n := by
    intro l
    induction l with
    | nil => intro n _ hn; exact hn
    | cons z l ih =>
      intro n hl hn
      simp only [List.foldl_cons]
      apply ih _ (fun z' hz' => hl z' (List.mem_cons_of_mem _ hz'))
      rw [aux_eq_lem_12628 (h.aux_sym_7739 p) (h.aux_sym_2198 p) ⟨h.W.act, h.W.fld_1840⟩ (h.aux_sym_8677 p), hn]
      congr 1
      exact hl z (by simp)
  refine ⟨σ, h_step_23863 s.aux_sym_9445 AuxNs423.o hz ((h.aux_sym_2198 p).aux_eq_lem_13819 σ), ?_, D.image (aux_sym_247.aux_sym_240 c), ?_, ?_, ?_⟩
  · intro x hx
    have hl := of_finset_lem_69 (hd := aux_lem_7224 h.toExt) hx
    refine hl σ _ h_step_55918 (hdisj _ ?_ ?_)
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_union_left _ hm, rfl⟩))
    · rw [Finset.disjoint_left]
      intro n hn h_step_25156
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', hm', he⟩ := Finset.mem_image.1 h_step_25156
      obtain rfl := (aux_sym_247.aux_lem_20930 he).2
      exact Finset.disjoint_left.1 hIJ hm hm'
  · intro n hn m he
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hn
    exact Nat.succ_ne_zero _ (aux_sym_247.aux_lem_20930 he).1.symm
  · exact h_step_46070.mono_right (fun n hn => Finset.mem_union_left _ (Finset.mem_union_left _ hn))
  · intro x hx
    have hl := of_finset_lem_69 (hd := aux_lem_7224 h.toExt) hx
    have h2 := AuxNs6681.aux_sym_8974 (I := ∅) (I₁ := D) (by rw [Finset.empty_union]; exact hl) hσ
      (Finset.disjoint_empty_left _)
    rw [Finset.empty_union] at h2
    exact h2

end aux_sym_10207.AuxNs1824.AuxNs3796
