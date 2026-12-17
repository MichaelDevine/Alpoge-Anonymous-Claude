import Proofs.General.AuxDefs29

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
open _root_.aux_sym_5167.aux_sym_7962.Order AuxNs102 AuxNs5779 Filter Topology
open AuxNs3501 (AuxStruct191)

variable {k d n : ℕ}

private lemma aux_lem_28434 (hG : AuxStruct191) {V : Type} [DecidableEq V] [Fintype V]
    {j : Fin (d + 2) ↪o Fin (d + n + 2)} {ε : Fin (d + 2) → Sym2 V} {ε' : Fin (d + n + 2) → Sym2 V}
    (hε : AuxNs652 j ε ε') (h : auxDef_6570 ε') : auxDef_6570 ε := by
  obtain ⟨π, σ, -, -, aux_sym_446, aux_sym_6589⟩ := hG.erase d (d + n) V j ε ε' hε
  intro v w
  obtain ⟨m, hm⟩ := h v w
  refine ⟨m, ?_⟩
  have hu : π (aux_sym_160 .univ) = aux_sym_160 .univ := by
    rw [aux_sym_446]
    congr 1
    ext i
    simp
  rw [← hm, ← ((aux_sym_6589 v).1 (aux_sym_160 .univ ^ m)).1, map_pow, hu]

theorem aux_lem_24827 : auxDef_1998 := by
  intro hC hG hE hN k d n Q u L a β v hu h_step_26491 hcusp
  obtain ⟨O, hO, hOu⟩ := hN k d n Q (u 0) L a β h_step_26491
  have aux_sym_398 : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O := hu.eventually hO
  by_cases hpc : AuxNs1909.complexDef_341 (fun s => (u s).1)
  ·
    have hi : ∃ i, (u 0).1.auxDef_3065 ((u 0).2 i).1 := by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      exact hcusp ⟨hpc, aux_sym_8036⟩
    obtain ⟨i, hi⟩ := hi
    filter_upwards [aux_sym_398] with s hs w col hw hcol
    by_contra hoff
    push Not at hoff
    have h_step_31574 := hG.aux_sym_7461 d (d + n) (Fin k) (Q.j w) (Q.ε w.aux_sym_5632) (Q.ε' w) (Q.extend w) col v
      (aux_lem_28434 hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    have hm : Q.m w i ∉ Set.range (Q.j w) := (Q.cover w (Q.m w i)).2 ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := h_step_31574.2 (Q.m w i) hm
    obtain ⟨-, hβ, hnorm⟩ := (hOu w (hw ▸ hs)).2 col hcol
    exact hx ((hnorm _ (hcol.2 _).1).1 (hβ i ▸ hi) x)
  ·
    have h_step_46747 := hC.aux_sym_3603 k d Q.toAuxStruct41 (fun s => (u s).1) L a β v
      (continuous_fst.continuousAt.comp hu) h_step_26491.1 hpc
    filter_upwards [aux_sym_398, h_step_46747] with s hs h_step_32469 w col hw hcol
    by_contra hoff
    push Not at hoff
    have h_step_31574 := hG.aux_sym_7461 d (d + n) (Fin k) (Q.j w) (Q.ε w.aux_sym_5632) (Q.ε' w) (Q.extend w) col v
      (aux_lem_28434 hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    obtain ⟨l, t, hlt⟩ := h_step_32469 w.aux_sym_5632 (col ∘ Q.j w) (by rw [← hw]; rfl) ((hOu w (hw ▸ hs)).2 col hcol).1
    exact h_step_31574.1 l t hlt

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
