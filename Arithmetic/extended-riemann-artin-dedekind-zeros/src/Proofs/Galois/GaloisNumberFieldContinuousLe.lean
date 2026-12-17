module

public import Proofs.Galois.GaloisNumberField2
public import Proofs.Finset.FinsetMod30
public import Proofs.Galois.GaloisNumberFieldNnreal12
public import Proofs.Galois.GaloisNumberFieldAlgHom2

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs5086

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_2125 (h : Ext L) (z : h.W.M.F) : aux_sym_2804 (aux_sym_10645 z) ≤ aux_sym_2804 z := by
  obtain ⟨-, hip, -⟩ := dist_le_lem_121 (aux_lem_2902 (X := h.W.M.F)).1 (aux_lem_2902 (X := h.W.M.F)).2 z
  have h_step_45571 : aux_sym_6129 z (aux_sym_10645 z) = aux_sym_2804 (aux_sym_10645 z) ^ 2 := hip
  have h1 := (abs_le.1 (aux_le_lem_2748 z (aux_sym_10645 z))).2
  have ha : 0 ≤ aux_sym_2804 (aux_sym_10645 z) := dist_nonneg
  have hb : 0 ≤ aux_sym_2804 z := dist_nonneg
  nlinarith

theorem of_finset_lem_267 {I J : Finset aux_sym_247} (aux_sym_5952 : AuxNs3832 J) : Disjoint (I.image (aux_sym_247.aux_sym_240 0)) J := by
  rw [Finset.disjoint_left]
  intro n hn h_step_15334
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact aux_sym_5952 _ h_step_15334 m rfl

theorem eq_of_finset_lem_364 (h : Ext L) {I J : Finset aux_sym_247} (aux_sym_5952 : AuxNs3832 J) {y z : h.W.M.F}
    (hy : AuxNs6681 I y) (hz : AuxNs6681 J z) :
    aux_sym_6129 ((auxDef_8594 h).φ y) z = aux_sym_6129 (aux_sym_10645 y) (aux_sym_10645 z) := by
  obtain ⟨g, hg⟩ := (auxDef_8594 h).spec I
  have hc : AuxNs6681 (I.image (aux_sym_247.aux_sym_240 0)) ((auxDef_8594 h).φ y) := of_finset_lem_69 (aux_lem_7224 h) hy
  rw [(h.aux_decl_263 _ J (of_finset_lem_267 aux_sym_5952) _ _ z z hc hc hz hz).2.1, hg y hy, (aux_eq_lem_6955 g y).1]

theorem aux_mem_lem_2336 (h : Ext L) (y : h.W.M.F) : y ∈ closure {y : h.W.M.F | auxDef_10762 y} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨I, y', hd, -, hw⟩ := AuxNs2043.dist_finset_lt_lem h y hε
  exact ⟨y', ⟨I, of_finset_lem_191 fun t => aux_sym_3844.aux_sym_7752 (hw t)⟩, hd⟩

theorem le_of_finset_lem_39 (h : Ext L) {z : h.W.M.F} {J : Finset aux_sym_247} (aux_sym_5952 : AuxNs3832 J) (hzJ : AuxNs6681 J z)
    (y : h.W.M.F) : -(aux_sym_2804 (aux_sym_10645 y) * aux_sym_2804 z) ≤ aux_sym_6129 ((auxDef_8594 h).φ y) z := by
  have h1 : Continuous (auxDef_8594 h).φ := (aux_sym_3844.aux_lem_16599 (aux_decl_406 (aux_lem_7224 h))
    (fun A => aux_lem_32529 (aux_lem_7224 h) Unit A)).continuous
  have h2 : Continuous (aux_sym_10645 : h.W.M.F → h.W.M.F) :=
    (AuxNs355.aux_lem_19695 ((aux_lem_2902 (X := h.W.M.F)).1.aux_sym_571 (aux_lem_2902 (X := h.W.M.F)).2)).continuous
  have hcont : Continuous fun y : h.W.M.F => aux_sym_6129 ((auxDef_8594 h).φ y) z + aux_sym_2804 (aux_sym_10645 y) * aux_sym_2804 z :=
    (continuous_lem_125.comp (h1.prodMk continuous_const)).add
      ((continuous_dist.comp (h2.prodMk continuous_const)).mul continuous_const)
  have hclosed : IsClosed {y : h.W.M.F | 0 ≤ aux_sym_6129 ((auxDef_8594 h).φ y) z + aux_sym_2804 (aux_sym_10645 y) * aux_sym_2804 z} :=
    isClosed_le continuous_const hcont
  have hsub : {y : h.W.M.F | auxDef_10762 y} ⊆
      {y : h.W.M.F | 0 ≤ aux_sym_6129 ((auxDef_8594 h).φ y) z + aux_sym_2804 (aux_sym_10645 y) * aux_sym_2804 z} := by
    rintro y ⟨I, hI⟩
    simp only [Set.mem_ofPred_eq]
    rw [eq_of_finset_lem_364 h aux_sym_5952 hI hzJ]
    have e1 := (abs_le.1 (aux_le_lem_2748 (aux_sym_10645 y) (aux_sym_10645 z))).1
    have e2 := aux_le_lem_2125 h z
    have aux_sym_7858 : 0 ≤ aux_sym_2804 (aux_sym_10645 y) := dist_nonneg
    nlinarith
  have := closure_minimal hsub hclosed (aux_mem_lem_2336 h y)
  simp only [Set.mem_ofPred_eq] at this
  linarith

end aux_sym_10207.AuxNs1824.AuxNs5086
