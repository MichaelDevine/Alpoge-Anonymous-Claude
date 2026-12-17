module

public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Galois.GaloisNumberFieldDist14
public import Proofs.Measure.MeasureIntegrableNumberFieldEq
public import Proofs.Galois.GaloisNumberFieldDist15
public import Proofs.Measure.MeasureIntegrableGaloisEq
public import Proofs.Galois.GaloisNumberFieldDistEqZero
public import Proofs.Measure.MeasureIntegralEventually2
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs3976

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

private theorem of_finset_lem_351 {J : Finset aux_sym_247} {x : h.W.M.F} (hx : AuxNs6681 J x) (a : ℝ) :
    AuxNs6681 J (aux_sym_6440.aux_sym_294 (x.step a)) := by
  intro g I' hg hd
  have e : h.W.aux_sym_192 g x = x := hx g I' hg hd
  show h.W.aux_sym_192 g (aux_sym_6440.aux_sym_294 (x.step a)) = aux_sym_6440.aux_sym_294 (x.step a)
  refine aux_sym_6440.ext (funext fun b => ?_)
  rw [AuxStruct53.aux_sym_4406, aux_sym_6440.aux_sym_4019]
  split_ifs
  · simp
  · rw [← AuxStruct53.aux_sym_4406, e]
  · simp

private theorem of_finset_lem_151 {J : Finset aux_sym_247} {w : h.W.M.F} (hw : AuxNs6681 J w) : AuxNs6681 J w.aux_sym_2728 := by
  intro g I' hg hd
  have e : h.W.aux_sym_192 g w = w := hw g I' hg hd
  show h.W.aux_sym_192 g w.aux_sym_2728 = w.aux_sym_2728
  unfold aux_sym_6440.aux_sym_2728
  rw [AuxStruct53.aux_eq_lem_2644, e]

private theorem aux_eq_lem_16439 (n : (h.aux_sym_7739 p).T.toAuxStruct262.X) (z : h.W.M.F) :
    aux_sym_7026 (h.aux_sym_7739 p) n z.aux_sym_2728 = aux_sym_7026 (h.aux_sym_7739 p) n z := by
  unfold aux_sym_7026
  split_ifs with hb
  · simp only [aux_sym_9762.aux_sym_344, aux_sym_6440.aux_eq_lem_9342 (aux_sym_9833.Field.MeasureIntegrableNs25.aux_sym_1852 h.toExt)]
  · rfl

private theorem finset_mem_of_list_lem (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset aux_sym_247, AuxNs6681 I x) :
    ∃ J₀ : Finset aux_sym_247, ∀ x ∈ l, AuxNs6681 J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, aux_sym_5952⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (aux_sym_5952 x hx).mono Finset.subset_union_right

theorem le_of_finset_lem_22 (U : AuxStruct10 h p ℓ A ρ o) (i : ι) {J : Finset aux_sym_247} (aux_sym_5952 : Disjoint U.I₀ J)
    {x : h.W.M.F} (hx : AuxNs6681 J x) (a : ℝ) :
    aux_sym_6129 (U.s.auxDef_274.aux_sym_27 (U.aux_sym_3989 i).1).aux_sym_2728 (aux_sym_6440.aux_sym_294 (U.s.auxDef_274.res.red (x.step a))).aux_sym_2728 ≤ U.e := by
  have hm1 := aux_sym_9833.Field.MeasureIntegrableNs25.aux_sym_1852 h.toExt
  rw [← aux_sym_10207.AuxNs2966.aux_eq_lem_8942 U.s.auxDef_274.res (U.aux_sym_3989 i).1 (x.step a)]
  have aux_sym_6589 : U.s.auxDef_274.aux_sym_10069 (U.s.auxDef_274.aux_sym_344 (aux_sym_6440.aux_sym_294 (x.step a))) = 0 := aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74.aux_eq_zero_lem_582 _ _
  change U.s.auxDef_274.b (U.aux_sym_3989 i).1 (U.s.auxDef_274.aux_sym_344 (aux_sym_6440.aux_sym_294 (x.step a))) ≤ U.e
  rw [U.s.aux_eq_lem_13128 (U.aux_sym_3989 i).1 aux_sym_6589, U.s.aux_eq_lem_4694]
  obtain ⟨J₀, hJ₀⟩ := finset_mem_of_list_lem U.s.aux_sym_9445 (fun z hz => let ⟨I', _, hI'⟩ := U.s.aux_sym_3399 z hz; ⟨I', hI'⟩)
  obtain ⟨σ, h_step_44857, h_step_5365, aux_sym_2506, h_step_54295, -, h_step_21542⟩ := finset_eq_lem_78 U.s J₀ hJ₀ aux_sym_5952
  have hind : AuxNs6681 J (aux_sym_6440.aux_sym_294 (x.step a)) := of_finset_lem_351 hx a
  have e1 := aux_sym_10207.AuxNs1824.AuxNs4092.aux_lem_28342 U.s σ h_step_44857 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1) ((auxDef_8594 h.toExt).φ (aux_sym_6440.aux_sym_294 (x.step a)))
  rw [h_step_5365 _ (U.aux_sym_1635 i).1] at e1
  obtain ⟨aux_sym_6713, hg0⟩ := (auxDef_8594 h.toExt).spec J
  have hφ : (auxDef_8594 h.toExt).φ (aux_sym_6440.aux_sym_294 (x.step a)) = aux_sym_6713 • aux_sym_6440.aux_sym_294 (x.step a) := hg0 _ hind
  have hI1 : aux_sym_740 (aux_sym_6440.aux_sym_294 (x.step a)) 1 := by
    refine ⟨by rw [aux_sym_6440.aux_sym_4019, if_pos (by norm_num)], fun b hb => ?_⟩
    rw [aux_sym_6440.aux_sym_4019, if_neg (by linarith), if_neg (by linarith)]
  have aux_sym_7253 : aux_sym_740 (σ • (auxDef_8594 h.toExt).φ (aux_sym_6440.aux_sym_294 (x.step a))) 1 := by
    rw [hφ, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22]
    exact aux_sym_9833.Field.MeasureIntegrableNs25.aux_lem_24246 h.toExt σ (aux_sym_9833.Field.MeasureIntegrableNs25.aux_lem_24246 h.toExt aux_sym_6713 hI1)
  have h_step_2295 : aux_sym_2804 (σ • (auxDef_8594 h.toExt).φ (aux_sym_6440.aux_sym_294 (x.step a))) ≤ 1 := by
    rw [hφ, aux_sym_10207.AuxNs2966.GaloisNumberFieldNs12.aux_lem_32242, aux_sym_10207.AuxNs2966.GaloisNumberFieldNs12.aux_lem_32242]
    exact aux_sym_4249.aux_sym_1256.AuxNs6519.aux_le_lem_3759 hm1 _
  have hA : (σ • (auxDef_8594 h.toExt).φ (aux_sym_6440.aux_sym_294 (x.step a))).aux_sym_2728 ∈ finsetDef_49 h.toExt U.r' := by
    refine ⟨aux_sym_6440.aux_eq_zero_lem_991 hm1 _, ⟨_, aux_sym_7253.aux_sym_366 _⟩, ?_, aux_sym_2506, h_step_54295, of_finset_lem_151 (h_step_21542 _ hind)⟩
    exact (aux_sym_6440.aux_le_lem_2853 hm1 _).trans (h_step_2295.trans U.one_le)
  have hμ : (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 (σ • (auxDef_8594 h.toExt).φ (aux_sym_6440.aux_sym_294 (x.step a))).aux_sym_2728 ∈
      (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_427 (finsetDef_49 h.toExt U.r') U.s.aux_sym_283 2 :=
    Or.inl (Or.inr ⟨U.s.aux_sym_283, Set.mem_singleton _, _, hA, rfl⟩)
  have key := U.aux_sym_940.aux_sym_2026 _ hμ _ (U.mem i).1
  have h_step_44942 : (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 (σ • (auxDef_8594 h.toExt).φ (aux_sym_6440.aux_sym_294 (x.step a))).aux_sym_2728 =
      (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 (σ • (auxDef_8594 h.toExt).φ (aux_sym_6440.aux_sym_294 (x.step a))) :=
    aux_eq_lem_16439 _ _
  rw [h_step_44942, e1] at key
  exact key

theorem aux_eq_zero_lem_303 (U : AuxStruct10 h p ℓ A ρ o) (i : ι) : (U.aux_sym_3989 i).1.aux_sym_181 = 0 := by
  have hc : ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1).aux_sym_181 = 0 := (U.aux_sym_5172.1 _ (U.mem i).1).1
  obtain ⟨aux_sym_6713, hg0⟩ := (auxDef_8594 h.toExt).spec U.I₀
  rw [hg0 _ (U.aux_sym_1635 i).1, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_14757] at hc
  exact hc

end aux_sym_10207.AuxNs1824.AuxNs3976
