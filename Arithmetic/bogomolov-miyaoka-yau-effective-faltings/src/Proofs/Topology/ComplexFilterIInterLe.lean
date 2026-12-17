import Proofs.General.AuxDefs29

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
open AuxNs5779

private lemma aux_le_lem_239 {a : ℕ → ℝ} (ha : StrictMono a) {x x' : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x' ∈ Ioo (a c') (a (c' + 1))) (h : x ≤ x') : c ≤ c' := by
  by_contra hc
  have : a (c' + 1) ≤ a c := ha.monotone (by omega)
  linarith [hx.1, hx'.2]

private lemma aux_eq_lem_3123 {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x ∈ Ioo (a c') (a (c' + 1))) : c = c' :=
  le_antisymm (aux_le_lem_239 ha hx hx' le_rfl) (aux_le_lem_239 ha hx' hx le_rfl)

private lemma aux_lem_4453 {D L : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) (y : Fin D → ℂ)
    (hy : Monotone fun p => (y p).re) (h : ∀ p, ∃ t < L, (y p).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ col, complexDef_540 y L a col := by
  choose col hcol hmem using h
  exact ⟨col, fun p q hpq => aux_le_lem_239 ha (hmem p) (hmem q) (hy hpq), fun p => ⟨hcol p, hmem p⟩⟩

private lemma eq_of_complex_lem_63 {D : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) {y : Fin D → ℂ} {col col' : Fin D → ℕ}
    (h : ∀ p, (y p).re ∈ Ioo (a (col p)) (a (col p + 1))) (h' : ∀ p, (y p).re ∈ Ioo (a (col' p)) (a (col' p + 1))) :
    col = col' :=
  funext fun p => aux_eq_lem_3123 ha (h p) (h' p)

private lemma aux_mono_lem_74 {D : ℕ} (R : AuxNs141 D) (b : AuxNs46 D) : Monotone fun p => (R.y b p).re := by
  intro p q hpq
  rcases hpq.lt_or_eq with h | h
  · have := R.sorted b h
    rcases Prod.Lex.lt_iff.1 this with h₁ | ⟨h₁, -⟩
    · exact h₁.le
    · exact h₁.le
  · rw [h]

theorem aux_lem_15585 : auxDef_7051 := by
  intro aux_sym_3265 k d n Q u₀ L a β h_step_26491
  obtain ⟨h_step_10739, aux_sym_2202⟩ := h_step_26491
  obtain ⟨ha, hβ, -⟩ := id h_step_10739
  choose tm htm h_step_6429 using aux_sym_2202
  obtain ⟨-, O₁, h_step_26234, h_step_40890⟩ := aux_sym_3265.aux_sym_8824 k d Q.toAuxStruct41 u₀.1 L a β h_step_10739
  set O₂ : Set (AuxNs3673 k (d + 2) n) := ⋂ i, (fun w : AuxNs3673 k (d + 2) n => (w.2 i).1.re) ⁻¹'
    Ioo (a (tm i)) (a (tm i + 1))
  have h_step_32238 : IsOpen O₂ := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have h_step_22970 : u₀ ∈ O₂ := mem_iInter.2 fun i => by
    rw [mem_preimage, h_step_6429 i]; exact hβ _ (htm i)
  refine ⟨Prod.fst ⁻¹' O₁ ∩ O₂, inter_mem (continuous_fst.continuousAt.preimage_mem_nhds h_step_26234)
    (h_step_32238.mem_nhds h_step_22970), fun u hu => ?_⟩
  obtain ⟨h_step_52410, ⟨-, h_step_26967⟩, hc₀⟩ := h_step_40890 u.aux_sym_5632 hu.1
  have h_step_838 : ∀ i, (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a (tm i)) (a (tm i + 1)) := fun i => by
    rw [(Q.point u i).1]; exact mem_iInter.1 hu.2 i
  refine ⟨aux_lem_4453 ha _ (aux_mono_lem_74 _ _) fun p => ?_, fun col ⟨hmono, hcol⟩ => ?_⟩
  · by_cases hp : p ∈ range (Q.j u)
    · obtain ⟨i, rfl⟩ := hp
      refine ⟨h_step_52410 i, (h_step_26967 i).1, ?_⟩
      rw [Q.branch]; exact (h_step_26967 i).2
    · obtain ⟨i, rfl⟩ := (Q.cover u p).1 hp
      exact ⟨tm i, htm i, h_step_838 i⟩
  have hj : auxDef_4448 Q.R u.aux_sym_5632 L a (col ∘ Q.j u) :=
    ⟨hmono.comp (Q.j u).monotone, fun i => ⟨(hcol _).1, by
      have := (hcol (Q.j u i)).2; rwa [Q.branch] at this⟩⟩
  have heq : col ∘ Q.j u = h_step_52410 := eq_of_complex_lem_63 ha (fun i => hj.2 i |>.2) fun i => (h_step_26967 i).2
  refine ⟨hj, fun i => ?_, fun t ht => ?_⟩
  · rw [aux_eq_lem_3123 ha (hcol _).2 (h_step_838 i)]; exact (h_step_6429 i).symm
  · have := (hc₀ t ht).2.2
    rw [this]
    simp only [← heq, Function.comp_apply]

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
