import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
set_option autoImplicit false

namespace MatrixLinearNs2372.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {R : A → A → Prop}

private theorem Closed2.core_arithmetic_subset_lem_34 {W : Set A} (hW : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem core_arithmetic_subset_lem_10 {W W' : Set A} (h : W ⊆ W') : IsAbsExistsPred156 R W ⊆ IsAbsExistsPred156 R W' := by
  rintro τ' ⟨τ, hτ, hR⟩
  exact ⟨τ, h hτ, hR⟩

private theorem CoreArithmeticNs262.computable_eq_lem_36 (h : CoreArithmeticNs262 X 𝓕 R) : CoreArithmeticNs262 X 𝓕 (flip R) where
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

private theorem CoreArithmeticNs262.core_arithmetic_mem_lem_1206 (h : CoreArithmeticNs262 X 𝓕 R) {W : Set A} (hW : Closed2 X 𝓕 W) {τ τ' : A}
    (hR : R τ τ') (hτ' : τ' ∈ IsAbsExistsPred156 R W) : τ ∈ W := by
  obtain ⟨T, hT, rfl⟩ := hW
  obtain ⟨σ, hσ, h_step_hyp_18358⟩ := hτ'
  refine ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩
  obtain ⟨f', -, hiff⟩ := h.fwd f (hT hf)
  exact (hiff τ τ' hR).2 ((hiff σ τ' h_step_hyp_18358).1 (hσ.2 f hf))

private theorem CoreArithmeticNs262.core_arithmetic_prop_lem_2380 (h : CoreArithmeticNs262 X 𝓕 R) {W : Set A} (hW : Closed2 X 𝓕 W) :
    Closed2 X 𝓕 (IsAbsExistsPred156 R W) := by
  obtain ⟨T, hT, rfl⟩ := hW
  refine ⟨{f' | f' ∈ 𝓕 ∧ ∃ f ∈ T, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)}, fun f' hf' => hf'.1, ?_⟩
  ext τ'
  constructor
  · rintro ⟨τ, hτ, hR⟩
    refine ⟨(h.mem τ τ' hR).2, ?_⟩
    rintro f' ⟨-, f, hf, hiff⟩
    exact (hiff τ τ' hR).1 (hτ.2 f hf)
  · rintro ⟨hτ', h_mem_hyp_1406⟩
    obtain ⟨τ, hR⟩ := h.right τ' hτ'
    refine ⟨τ, ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩, hR⟩
    obtain ⟨f', hf', hiff⟩ := h.fwd f (hT hf)
    exact (hiff τ τ' hR).2 (h_mem_hyp_1406 f' ⟨hf', f, hf, hiff⟩)

private theorem CoreArithmeticNs262.core_arithmetic_eq_lem_18954 (h : CoreArithmeticNs262 X 𝓕 R) {W : Set A} (hW : Closed2 X 𝓕 W) :
    IsAbsExistsPred156 (flip R) (IsAbsExistsPred156 R W) = W := by
  ext τ
  constructor
  · rintro ⟨τ', hτ', hR⟩
    exact h.core_arithmetic_mem_lem_1206 hW hR hτ'
  · intro hτ
    obtain ⟨τ', hR⟩ := h.left τ (hW.core_arithmetic_subset_lem_34 hτ)
    exact ⟨τ', ⟨τ, hτ, hR⟩, hR⟩

private theorem CoreArithmeticNs262.core_arithmetic_prop_lem_532 (h : CoreArithmeticNs262 X 𝓕 R) {W : Set A} (hW : Subvariety X 𝓕 W) :
    Subvariety X 𝓕 (IsAbsExistsPred156 R W) := by
  obtain ⟨h_cont_hyp_88, ⟨τ, hτ⟩, hirr⟩ := hW
  refine ⟨h.core_arithmetic_prop_lem_2380 h_cont_hyp_88, ?_, fun Y Z hY IsConvexMeasureExistsPred82 h_step_hyp_5020 => ?_⟩
  · obtain ⟨τ', hR⟩ := h.left τ (h_cont_hyp_88.core_arithmetic_subset_lem_34 hτ)
    exact ⟨τ', τ, hτ, hR⟩
  have hr := h.computable_eq_lem_36
  have hcover : W ⊆ IsAbsExistsPred156 (flip R) Y ∪ IsAbsExistsPred156 (flip R) Z := by
    intro σ hσ
    obtain ⟨σ', hR⟩ := h.left σ (h_cont_hyp_88.core_arithmetic_subset_lem_34 hσ)
    rcases h_step_hyp_5020 ⟨σ, hσ, hR⟩ with hY' | hZ'
    · exact Or.inl ⟨σ', hY', hR⟩
    · exact Or.inr ⟨σ', hZ', hR⟩
  rcases hirr _ _ (hr.core_arithmetic_prop_lem_2380 hY) (hr.core_arithmetic_prop_lem_2380 IsConvexMeasureExistsPred82) hcover with hW' | hW'
  · left
    exact (core_arithmetic_subset_lem_10 hW').trans (hr.core_arithmetic_eq_lem_18954 hY).subset
  · right
    exact (core_arithmetic_subset_lem_10 hW').trans (hr.core_arithmetic_eq_lem_18954 IsConvexMeasureExistsPred82).subset

private theorem CoreArithmeticNs262.core_arithmetic_subset_lem_32 (h : CoreArithmeticNs262 X 𝓕 R) (W : Set A) :
    chains_2 X 𝓕 W ⊆ chains_2 X 𝓕 (IsAbsExistsPred156 R W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => IsAbsExistsPred156 R (c i), fun i j hij => ?_, fun i => ⟨h.core_arithmetic_prop_lem_532 (hsub i).1,
    core_arithmetic_subset_lem_10 (hsub i).2⟩⟩
  have hlt : c i < c j := hc hij
  refine lt_of_le_of_ne (core_arithmetic_subset_lem_10 hlt.le) fun heq => hlt.ne ?_
  rw [← h.core_arithmetic_eq_lem_18954 (hsub i).1.1, ← h.core_arithmetic_eq_lem_18954 (hsub j).1.1]
  exact congrArg (IsAbsExistsPred156 (flip R)) heq

end MatrixLinearNs2372.F

theorem MatrixLinearNs2372.F.core_arithmetic_eq_lem_22258 : MatrixLinearNs2372.F.ArtinGaloisNs3102 := by
  intro A X 𝓕 R h
  refine ⟨h.computable_eq_lem_36, fun W hW => ⟨h.core_arithmetic_prop_lem_2380 hW, fun τ τ' hR => ⟨fun hτ => ⟨τ, hτ, hR⟩,
    h.core_arithmetic_mem_lem_1206 hW hR⟩, h.core_arithmetic_eq_lem_18954 hW, h.core_arithmetic_prop_lem_532, ?_⟩⟩
  refine le_antisymm ?_ (h.core_arithmetic_subset_lem_32 W)
  have := h.computable_eq_lem_36.core_arithmetic_subset_lem_32 (IsAbsExistsPred156 R W)
  rwa [h.core_arithmetic_eq_lem_18954 hW] at this

