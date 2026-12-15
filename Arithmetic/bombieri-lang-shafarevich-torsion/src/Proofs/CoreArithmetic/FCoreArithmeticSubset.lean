import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
set_option autoImplicit false

namespace MatrixLinearNs2372.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

private lemma core_arithmetic_subset_lem_24 {W : Set A} (hW : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma core_arithmetic_prop_lem_634 {Y Z : Set A} (hY : Closed2 X 𝓕 Y) (IsConvexMeasureExistsPred82 : Closed2 X 𝓕 Z) :
    Closed2 X 𝓕 (Y ∩ Z) := by
  obtain ⟨T, hT, rfl⟩ := hY
  obtain ⟨U, hU, rfl⟩ := IsConvexMeasureExistsPred82
  refine ⟨T ∪ U, Set.union_subset hT hU, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hX, hT⟩, -, hU⟩
    exact ⟨hX, fun f hf => hf.elim (hT f) (hU f)⟩
  · rintro ⟨hX, h⟩
    exact ⟨⟨hX, fun f hf => h f (Or.inl hf)⟩, hX, fun f hf => h f (Or.inr hf)⟩

private lemma core_arithmetic_exists_lem_668 (hN : ArtinGaloisStruct628 X 𝓕) (𝒞 : Set (Set A))
    (h𝒞 : 𝒞.Finite) (hc : ∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) :
    Closed2 X 𝓕 (⋃₀ 𝒞) ∧ ∀ W, Subvariety X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y := by
  obtain ⟨t, rfl⟩ := h𝒞.exists_finset_coe
  clear h𝒞
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hN.empty, fun W hW hsub => ?_⟩
    obtain ⟨x, hx⟩ := hW.2.1
    simpa using hsub hx
  | insert a t ha ih =>
    simp only [Finset.coe_insert, Set.mem_insert_iff, forall_eq_or_imp] at hc ⊢
    obtain ⟨polynomial_rings_eq_lem_148, hsub⟩ := ih hc.2
    rw [Set.sUnion_insert]
    refine ⟨hN.union _ _ hc.1 polynomial_rings_eq_lem_148, fun W hW h_step_hyp_38166 => ?_⟩
    rcases hW.2.2 _ _ hc.1 polynomial_rings_eq_lem_148 h_step_hyp_38166 with h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · obtain ⟨Y, hY, hWY⟩ := hsub W hW h
      exact ⟨Y, Or.inr hY, hWY⟩

private lemma core_arithmetic_mem_lem_332 (hN : ArtinGaloisStruct628 X 𝓕) (W : Set A) (hW : Closed2 X 𝓕 W) :
    ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, Subvariety X 𝓕 D ∧ D ⊆ W) ∧ W = ⋃₀ 𝒟 := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨Y, ⟨h_exists_hyp_348, hY⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := hN.wf
    {Y | Closed2 X 𝓕 Y ∧ ¬ ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, Subvariety X 𝓕 D ∧ D ⊆ Y) ∧
      Y = ⋃₀ 𝒟} ⟨W, hW, coeff_ne_zero_of_val_lem⟩ (fun Y hY => hY.1)
  apply hY
  rcases Y.eq_empty_or_nonempty with rfl | h_step_hyp_36436
  · exact ⟨∅, Set.finite_empty, by simp, by simp⟩
  by_cases hirr : ∀ Y₁ Y₂, Closed2 X 𝓕 Y₁ → Closed2 X 𝓕 Y₂ → Y ⊆ Y₁ ∪ Y₂ → Y ⊆ Y₁ ∨ Y ⊆ Y₂
  · refine ⟨{Y}, Set.finite_singleton Y, fun D hD => ?_, (Set.sUnion_singleton Y).symm⟩
    rw [Set.mem_singleton_iff.mp hD]
    exact ⟨⟨h_exists_hyp_348, h_step_hyp_36436, hirr⟩, le_rfl⟩
  push Not at hirr
  obtain ⟨Y₁, Y₂, h₁, h₂, hsub, hn₁, hn₂⟩ := hirr
  have cover : ∀ Z, Closed2 X 𝓕 Z → ¬ Y ⊆ Z → ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧
      (∀ D ∈ 𝒟, Subvariety X 𝓕 D ∧ D ⊆ Y ∩ Z) ∧ Y ∩ Z = ⋃₀ 𝒟 := by
    intro Z IsConvexMeasureExistsPred82 h_step_hyp_5020
    by_contra hno
    have hle := artin_galois_exists_of_submodule_matrix_lem ⟨core_arithmetic_prop_lem_634 h_exists_hyp_348 IsConvexMeasureExistsPred82, hno⟩ Set.inter_subset_left
    exact h_step_hyp_5020 fun x hx => (hle hx).2
  obtain ⟨val_fld_376, hf₁, h_le_hyp_11480, he₁⟩ := cover Y₁ h₁ hn₁
  obtain ⟨h_step_hyp_214, hf₂, h_le_hyp_440, he₂⟩ := cover Y₂ h₂ hn₂
  refine ⟨val_fld_376 ∪ h_step_hyp_214, hf₁.union hf₂, ?_, ?_⟩
  · rintro D (hD | hD)
    · exact ⟨(h_le_hyp_11480 D hD).1, (h_le_hyp_11480 D hD).2.trans Set.inter_subset_left⟩
    · exact ⟨(h_le_hyp_440 D hD).1, (h_le_hyp_440 D hD).2.trans Set.inter_subset_left⟩
  · rw [Set.sUnion_union, ← he₁, ← he₂, ← Set.inter_union_distrib_left,
      Set.inter_eq_left.mpr hsub]

private lemma abs_subset_lem_20 (hN : ArtinGaloisStruct628 X 𝓕) (W : Set A) (hW : Closed2 X 𝓕 W) :
    {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
      W = ⋃₀ {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y} := by
  obtain ⟨𝒟, hf, hD, he⟩ := core_arithmetic_mem_lem_332 hN W hW
  have polynomial_rings_eq_lem_148 : ∀ D ∈ 𝒟, Closed2 X 𝓕 D := fun D hD' => (hD D hD').1.1
  have key : ∀ M, Maximal (· ∈ 𝒟) M → Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) M := by
    intro M hM
    refine ⟨hD M hM.1, fun Y hY h_le_hyp_13354 => ?_⟩
    obtain ⟨D, hD', h_eq_hyp_2202⟩ := (core_arithmetic_exists_lem_668 hN 𝒟 hf polynomial_rings_eq_lem_148).2 Y hY.1
      (he ▸ hY.2)
    exact h_eq_hyp_2202.trans (hM.2 hD' (h_le_hyp_13354.trans h_eq_hyp_2202))
  refine ⟨hf.subset fun M hM => ?_, ?_⟩
  · obtain ⟨D, hD', h_step_hyp_43588⟩ := (core_arithmetic_exists_lem_668 hN 𝒟 hf polynomial_rings_eq_lem_148).2 M hM.1.1
      (he ▸ hM.1.2)
    have h_step_hyp_44440 : D ⊆ M := hM.2 (hD D hD') h_step_hyp_43588
    exact (Set.Subset.antisymm h_step_hyp_43588 h_step_hyp_44440) ▸ hD'
  · refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun M hM => hM.1.2)
    rw [he] at hx
    obtain ⟨D, hD', hxD⟩ := hx
    obtain ⟨M, h_step_hyp_44440, hM⟩ := hf.exists_le_maximal hD'
    exact ⟨M, key M hM, h_step_hyp_44440 hxD⟩

private lemma core_arithmetic_le_lem_3782 (hN : ArtinGaloisStruct628 X 𝓕) (W : Set A) : BddAbove (chains_2 X 𝓕 W) :=
by
  refine BddAbove.mono ?_ hN.bdd
  rintro _ ⟨c, hc, h_step_hyp_42952⟩
  exact ⟨c, hc, fun i => ⟨(h_step_hyp_42952 i).1, core_arithmetic_subset_lem_24 (h_step_hyp_42952 i).1.1⟩⟩

private lemma core_arithmetic_le_lem_3934 (hN : ArtinGaloisStruct628 X 𝓕) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le_csSup' (core_arithmetic_le_lem_3782 hN W') fun _ ⟨c, hc, h_step_hyp_42952⟩ =>
    ⟨c, hc, fun i => ⟨(h_step_hyp_42952 i).1, (h_step_hyp_42952 i).2.trans h⟩⟩

private lemma core_arithmetic_prop_lem_734 (hN : ArtinGaloisStruct628 X 𝓕) {W : Set A} (hW : Subvariety X 𝓕 W) :
    IsGreatest (chains_2 X 𝓕 W) (dim X 𝓕 W) := by
  have coeff_ne_zero_of_val_lem : (chains_2 X 𝓕 W).Nonempty :=
    ⟨0, fun _ => W, fun i j hij => absurd hij (by omega), fun _ => ⟨hW, le_rfl⟩⟩
  exact ⟨Nat.sSup_mem coeff_ne_zero_of_val_lem (core_arithmetic_le_lem_3782 hN W), fun _ hm => le_csSup (core_arithmetic_le_lem_3782 hN W) hm⟩

private lemma core_arithmetic_mem_lem_50 {W W' : Set A} {n : ℕ} (hn : n ∈ chains_2 X 𝓕 W)
    (hW' : Subvariety X 𝓕 W') (h : W ⊂ W') : n + 1 ∈ chains_2 X 𝓕 W' := by
  obtain ⟨c, hc, h_step_hyp_42952⟩ := hn
  let c' : Fin (n + 2) → Set A := Fin.snoc (α := fun _ => Set A) c W'
  refine ⟨c', fun i j hij => ?_, fun i => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast k => simpa [c'] using Set.ssubset_of_subset_of_ssubset (h_step_hyp_42952 k).2 h
    | cast k =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast l => simpa [c'] using hc (Fin.castSucc_lt_castSucc_iff.mp hij)
  · induction i using Fin.lastCases with
    | last => simpa [c'] using hW'
    | cast k => simpa [c'] using ⟨(h_step_hyp_42952 k).1, (h_step_hyp_42952 k).2.trans h.subset⟩

private lemma core_arithmetic_lt_lem_24 (hN : ArtinGaloisStruct628 X 𝓕) {W W' : Set A} (hW : Subvariety X 𝓕 W)
    (hW' : Subvariety X 𝓕 W') (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' :=
  Nat.lt_of_succ_le
    (le_csSup (core_arithmetic_le_lem_3782 hN W') (core_arithmetic_mem_lem_50 (core_arithmetic_prop_lem_734 hN hW).1 hW' h))

theorem core_arithmetic_eq_lem_21844 : WittSubspaceWeightNs10 := by
  intro A X 𝓕 hN
  exact ⟨fun _ _ => core_arithmetic_prop_lem_634, abs_subset_lem_20 hN,
    core_arithmetic_exists_lem_668 hN, fun _ _ => core_arithmetic_le_lem_3934 hN,
    fun _ hW => ⟨core_arithmetic_prop_lem_734 hN hW, fun _ hW' => core_arithmetic_lt_lem_24 hN hW hW'⟩⟩

end MatrixLinearNs2372.F
