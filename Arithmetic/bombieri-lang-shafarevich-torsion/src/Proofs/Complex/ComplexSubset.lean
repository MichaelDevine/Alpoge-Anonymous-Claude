import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
set_option autoImplicit false

namespace aux_sym_9078.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {R : A → A → Prop}

private theorem aux_sym_223.aux_subset_lem_116 {W : Set A} (hW : aux_sym_223 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem aux_subset_lem_17 {W W' : Set A} (h : W ⊆ W') : aux_sym_4418 R W ⊆ aux_sym_4418 R W' := by
  rintro τ' ⟨τ, hτ, hR⟩
  exact ⟨τ, h hτ, hR⟩

private theorem AuxNs504.aux_lem_430 (h : AuxNs504 X 𝓕 R) : AuxNs504 X 𝓕 (flip R) where
  mem τ τ' hR := (h.mem τ' τ hR).symm
  left τ hτ := by
    obtain ⟨τ', hR⟩ := h.right τ hτ
    exact ⟨τ', hR⟩
  right τ' hτ' := by
    obtain ⟨τ, hR⟩ := h.left τ' hτ'
    exact ⟨τ, hR⟩
  fwd f hf := by
    obtain ⟨f', hf', hiff⟩ := h.bwd f hf
    exact ⟨f', hf', fun τ τ' hR => (hiff τ' τ hR).symm⟩
  bwd f' hf' := by
    obtain ⟨f, hf, hiff⟩ := h.fwd f' hf'
    exact ⟨f, hf, fun τ τ' hR => (hiff τ' τ hR).symm⟩

private theorem AuxNs504.aux_mem_lem_2497 (h : AuxNs504 X 𝓕 R) {W : Set A} (hW : aux_sym_223 X 𝓕 W) {τ τ' : A}
    (hR : R τ τ') (hτ' : τ' ∈ aux_sym_4418 R W) : τ ∈ W := by
  obtain ⟨T, hT, rfl⟩ := hW
  obtain ⟨σ, hσ, h_step_16227⟩ := hτ'
  refine ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩
  obtain ⟨f', -, hiff⟩ := h.fwd f (hT hf)
  exact (hiff τ τ' hR).2 ((hiff σ τ' h_step_16227).1 (hσ.2 f hf))

private theorem AuxNs504.aux_sym_6698 (h : AuxNs504 X 𝓕 R) {W : Set A} (hW : aux_sym_223 X 𝓕 W) :
    aux_sym_223 X 𝓕 (aux_sym_4418 R W) := by
  obtain ⟨T, hT, rfl⟩ := hW
  refine ⟨{f' | f' ∈ 𝓕 ∧ ∃ f ∈ T, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)}, fun f' hf' => hf'.1, ?_⟩
  ext τ'
  constructor
  · rintro ⟨τ, hτ, hR⟩
    refine ⟨(h.mem τ τ' hR).2, ?_⟩
    rintro f' ⟨-, f, hf, hiff⟩
    exact (hiff τ τ' hR).1 (hτ.2 f hf)
  · rintro ⟨hτ', h_step_17180⟩
    obtain ⟨τ, hR⟩ := h.right τ' hτ'
    refine ⟨τ, ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩, hR⟩
    obtain ⟨f', hf', hiff⟩ := h.fwd f (hT hf)
    exact (hiff τ τ' hR).2 (h_step_17180 f' ⟨hf', f, hf, hiff⟩)

private theorem AuxNs504.aux_eq_lem_12265 (h : AuxNs504 X 𝓕 R) {W : Set A} (hW : aux_sym_223 X 𝓕 W) :
    aux_sym_4418 (flip R) (aux_sym_4418 R W) = W := by
  ext τ
  constructor
  · rintro ⟨τ', hτ', hR⟩
    exact h.aux_mem_lem_2497 hW hR hτ'
  · intro hτ
    obtain ⟨τ', hR⟩ := h.left τ (hW.aux_subset_lem_116 hτ)
    exact ⟨τ', ⟨τ, hτ, hR⟩, hR⟩

private theorem AuxNs504.aux_lem_4367 (h : AuxNs504 X 𝓕 R) {W : Set A} (hW : auxDef_14139 X 𝓕 W) :
    auxDef_14139 X 𝓕 (aux_sym_4418 R W) := by
  obtain ⟨h_step_16388, ⟨τ, hτ⟩, hirr⟩ := hW
  refine ⟨h.aux_sym_6698 h_step_16388, ?_, fun Y Z hY aux_sym_5944 h_step_4428 => ?_⟩
  · obtain ⟨τ', hR⟩ := h.left τ (h_step_16388.aux_subset_lem_116 hτ)
    exact ⟨τ', τ, hτ, hR⟩
  have hr := h.aux_lem_430
  have hcover : W ⊆ aux_sym_4418 (flip R) Y ∪ aux_sym_4418 (flip R) Z := by
    intro σ hσ
    obtain ⟨σ', hR⟩ := h.left σ (h_step_16388.aux_subset_lem_116 hσ)
    rcases h_step_4428 ⟨σ, hσ, hR⟩ with hY' | hZ'
    · exact Or.inl ⟨σ', hY', hR⟩
    · exact Or.inr ⟨σ', hZ', hR⟩
  rcases hirr _ _ (hr.aux_sym_6698 hY) (hr.aux_sym_6698 aux_sym_5944) hcover with hW' | hW'
  · left
    exact (aux_subset_lem_17 hW').trans (hr.aux_eq_lem_12265 hY).subset
  · right
    exact (aux_subset_lem_17 hW').trans (hr.aux_eq_lem_12265 aux_sym_5944).subset

private theorem AuxNs504.aux_subset_lem_114 (h : AuxNs504 X 𝓕 R) (W : Set A) :
    aux_decl_20 X 𝓕 W ⊆ aux_decl_20 X 𝓕 (aux_sym_4418 R W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => aux_sym_4418 R (c i), fun i j hij => ?_, fun i => ⟨h.aux_lem_4367 (hsub i).1,
    aux_subset_lem_17 (hsub i).2⟩⟩
  have hlt : c i < c j := hc hij
  refine lt_of_le_of_ne (aux_subset_lem_17 hlt.le) fun heq => hlt.ne ?_
  rw [← h.aux_eq_lem_12265 (hsub i).1.1, ← h.aux_eq_lem_12265 (hsub j).1.1]
  exact congrArg (aux_sym_4418 (flip R)) heq

end aux_sym_9078.F

theorem aux_sym_9078.F.aux_lem_28734 : aux_sym_9078.F.aux_sym_10769 := by
  intro A X 𝓕 R h
  refine ⟨h.aux_lem_430, fun W hW => ⟨h.aux_sym_6698 hW, fun τ τ' hR => ⟨fun hτ => ⟨τ, hτ, hR⟩,
    h.aux_mem_lem_2497 hW hR⟩, h.aux_eq_lem_12265 hW, h.aux_lem_4367, ?_⟩⟩
  refine le_antisymm ?_ (h.aux_subset_lem_114 W)
  have := h.aux_lem_430.aux_subset_lem_114 (aux_sym_4418 R W)
  rwa [h.aux_eq_lem_12265 hW] at this

