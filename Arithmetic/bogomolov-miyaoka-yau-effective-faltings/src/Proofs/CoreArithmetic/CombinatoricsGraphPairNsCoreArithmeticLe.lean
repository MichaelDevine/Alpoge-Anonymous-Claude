import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
open LinearRecurrenceNs140

private lemma core_arithmetic_le_lem_206 {a : ℕ → ℝ} (ha : StrictMono a) {x x' : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x' ∈ Ioo (a c') (a (c' + 1))) (h : x ≤ x') : c ≤ c' := by
  by_contra hc
  have : a (c' + 1) ≤ a c := ha.monotone (by omega)
  linarith [hx.1, hx'.2]

private lemma core_arithmetic_eq_lem_4606 {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x ∈ Ioo (a c') (a (c' + 1))) : c = c' :=
  le_antisymm (core_arithmetic_le_lem_206 ha hx hx' le_rfl) (core_arithmetic_le_lem_206 ha hx' hx le_rfl)

private lemma tendsto_exp_exists_lem {D L : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) (y : Fin D → ℂ)
    (hy : Monotone fun p => (y p).re) (h : ∀ p, ∃ t < L, (y p).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ col, IsMonoLtPred y L a col := by
  choose col hcol hmem using h
  exact ⟨col, fun p q hpq => core_arithmetic_le_lem_206 ha (hmem p) (hmem q) (hy hpq), fun p => ⟨hcol p, hmem p⟩⟩

private lemma core_arithmetic_eq_lem_1328 {D : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) {y : Fin D → ℂ} {col col' : Fin D → ℕ}
    (h : ∀ p, (y p).re ∈ Ioo (a (col p)) (a (col p + 1))) (h' : ∀ p, (y p).re ∈ Ioo (a (col' p)) (a (col' p + 1))) :
    col = col' :=
  funext fun p => core_arithmetic_eq_lem_4606 ha (h p) (h' p)

private lemma mono_abs_eq_lem_6 {D : ℕ} (R : ArtinGaloisNs14 D) (b : ConvexMeasureNs18 D) : Monotone fun p => (R.y b p).re := by
  intro p q hpq
  rcases hpq.lt_or_eq with h | h
  · have := R.sorted b h
    rcases Prod.Lex.lt_iff.1 this with h₁ | ⟨h₁, -⟩
    · exact h₁.le
    · exact h₁.le
  · rw [h]

theorem core_arithmetic_eq_lem_12034 : IsCoreArithmeticEqPred1490 := by
  intro core_arithmetic_eq_lem_7248 k d n Q u₀ L a β h_eq_hyp_4572
  obtain ⟨h_step_hyp_12184, matrix_linear_exists_lem_288⟩ := h_eq_hyp_4572
  obtain ⟨ha, hβ, -⟩ := id h_step_hyp_12184
  choose tm htm h_step_hyp_7330 using matrix_linear_exists_lem_288
  obtain ⟨-, O₁, h_step_hyp_29690, h_card_hyp_132⟩ := core_arithmetic_eq_lem_7248.val_fld_5382 k d Q.toArtinGaloisNs206 u₀.1 L a β h_step_hyp_12184
  set O₂ : Set (LinearRecurrenceNs90 k (d + 2) n) := ⋂ i, (fun w : LinearRecurrenceNs90 k (d + 2) n => (w.2 i).1.re) ⁻¹'
    Ioo (a (tm i)) (a (tm i + 1))
  have h_step_hyp_36528 : IsOpen O₂ := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have h_ne_zero_hyp_810 : u₀ ∈ O₂ := mem_iInter.2 fun i => by
    rw [mem_preimage, h_step_hyp_7330 i]; exact hβ _ (htm i)
  refine ⟨Prod.fst ⁻¹' O₁ ∩ O₂, inter_mem (continuous_fst.continuousAt.preimage_mem_nhds h_step_hyp_29690)
    (h_step_hyp_36528.mem_nhds h_ne_zero_hyp_810), fun u hu => ?_⟩
  obtain ⟨h_step_hyp_59228, ⟨-, h_step_hyp_30554⟩, hc₀⟩ := h_card_hyp_132 u.polynomial_rings_mem_of_has_deriv_deriv_lem hu.1
  have h_step_hyp_1004 : ∀ i, (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a (tm i)) (a (tm i + 1)) := fun i => by
    rw [(Q.point u i).1]; exact mem_iInter.1 hu.2 i
  refine ⟨tendsto_exp_exists_lem ha _ (mono_abs_eq_lem_6 _ _) fun p => ?_, fun col ⟨hmono, hcol⟩ => ?_⟩
  · by_cases hp : p ∈ range (Q.j u)
    · obtain ⟨i, rfl⟩ := hp
      refine ⟨h_step_hyp_59228 i, (h_step_hyp_30554 i).1, ?_⟩
      rw [Q.branch]; exact (h_step_hyp_30554 i).2
    · obtain ⟨i, rfl⟩ := (Q.cover u p).1 hp
      exact ⟨tm i, htm i, h_step_hyp_1004 i⟩
  have hj : IsWittSubspaceEqPred530 Q.R u.polynomial_rings_mem_of_has_deriv_deriv_lem L a (col ∘ Q.j u) :=
    ⟨hmono.comp (Q.j u).monotone, fun i => ⟨(hcol _).1, by
      have := (hcol (Q.j u i)).2; rwa [Q.branch] at this⟩⟩
  have heq : col ∘ Q.j u = h_step_hyp_59228 := core_arithmetic_eq_lem_1328 ha (fun i => hj.2 i |>.2) fun i => (h_step_hyp_30554 i).2
  refine ⟨hj, fun i => ?_, fun t ht => ?_⟩
  · rw [core_arithmetic_eq_lem_4606 ha (hcol _).2 (h_step_hyp_1004 i)]; exact (h_step_hyp_7330 i).symm
  · have := (hc₀ t ht).2.2
    rw [this]
    simp only [← heq, Function.comp_apply]

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
