import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
set_option autoImplicit false

namespace aux_sym_9078.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

private lemma aux_subset_lem_65 {W : Set A} (hW : aux_sym_223 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma aux_lem_5316 {Y Z : Set A} (hY : aux_sym_223 X 𝓕 Y) (aux_sym_5944 : aux_sym_223 X 𝓕 Z) :
    aux_sym_223 X 𝓕 (Y ∩ Z) := by
  obtain ⟨T, hT, rfl⟩ := hY
  obtain ⟨U, hU, rfl⟩ := aux_sym_5944
  refine ⟨T ∪ U, Set.union_subset hT hU, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hX, hT⟩, -, hU⟩
    exact ⟨hX, fun f hf => hf.elim (hT f) (hU f)⟩
  · rintro ⟨hX, h⟩
    exact ⟨⟨hX, fun f hf => h f (Or.inl hf)⟩, hX, fun f hf => h f (Or.inr hf)⟩

private lemma i_union_mem_lem_3 (hN : AuxStruct322 X 𝓕) (𝒞 : Set (Set A))
    (h𝒞 : 𝒞.Finite) (hc : ∀ Y ∈ 𝒞, aux_sym_223 X 𝓕 Y) :
    aux_sym_223 X 𝓕 (⋃₀ 𝒞) ∧ ∀ W, auxDef_14139 X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y := by
  obtain ⟨t, rfl⟩ := h𝒞.exists_finset_coe
  clear h𝒞
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hN.empty, fun W hW hsub => ?_⟩
    obtain ⟨x, hx⟩ := hW.2.1
    simpa using hsub hx
  | insert a t ha ih =>
    simp only [Finset.coe_insert, Set.mem_insert_iff, forall_eq_or_imp] at hc ⊢
    obtain ⟨aux_sym_446, hsub⟩ := ih hc.2
    rw [Set.sUnion_insert]
    refine ⟨hN.union _ _ hc.1 aux_sym_446, fun W hW h_step_33703 => ?_⟩
    rcases hW.2.2 _ _ hc.1 aux_sym_446 h_step_33703 with h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · obtain ⟨Y, hY, hWY⟩ := hsub W hW h
      exact ⟨Y, Or.inr hY, hWY⟩

private lemma i_union_eq_lem_5 (hN : AuxStruct322 X 𝓕) (W : Set A) (hW : aux_sym_223 X 𝓕 W) :
    ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, auxDef_14139 X 𝓕 D ∧ D ⊆ W) ∧ W = ⋃₀ 𝒟 := by
  by_contra aux_sym_8036
  obtain ⟨Y, ⟨h_step_43800, hY⟩, aux_sym_2099⟩ := hN.wf
    {Y | aux_sym_223 X 𝓕 Y ∧ ¬ ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, auxDef_14139 X 𝓕 D ∧ D ⊆ Y) ∧
      Y = ⋃₀ 𝒟} ⟨W, hW, aux_sym_8036⟩ (fun Y hY => hY.1)
  apply hY
  rcases Y.eq_empty_or_nonempty with rfl | h_step_32150
  · exact ⟨∅, Set.finite_empty, by simp, by simp⟩
  by_cases hirr : ∀ Y₁ Y₂, aux_sym_223 X 𝓕 Y₁ → aux_sym_223 X 𝓕 Y₂ → Y ⊆ Y₁ ∪ Y₂ → Y ⊆ Y₁ ∨ Y ⊆ Y₂
  · refine ⟨{Y}, Set.finite_singleton Y, fun D hD => ?_, (Set.sUnion_singleton Y).symm⟩
    rw [Set.mem_singleton_iff.mp hD]
    exact ⟨⟨h_step_43800, h_step_32150, hirr⟩, le_rfl⟩
  push Not at hirr
  obtain ⟨Y₁, Y₂, h₁, h₂, hsub, hn₁, hn₂⟩ := hirr
  have cover : ∀ Z, aux_sym_223 X 𝓕 Z → ¬ Y ⊆ Z → ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧
      (∀ D ∈ 𝒟, auxDef_14139 X 𝓕 D ∧ D ⊆ Y ∩ Z) ∧ Y ∩ Z = ⋃₀ 𝒟 := by
    intro Z aux_sym_5944 h_step_4428
    by_contra hno
    have hle := aux_sym_2099 ⟨aux_lem_5316 h_step_43800 aux_sym_5944, hno⟩ Set.inter_subset_left
    exact h_step_4428 fun x hx => (hle hx).2
  obtain ⟨aux_sym_993, hf₁, h_step_41229, he₁⟩ := cover Y₁ h₁ hn₁
  obtain ⟨h_step_169, hf₂, h_step_1551, he₂⟩ := cover Y₂ h₂ hn₂
  refine ⟨aux_sym_993 ∪ h_step_169, hf₁.union hf₂, ?_, ?_⟩
  · rintro D (hD | hD)
    · exact ⟨(h_step_41229 D hD).1, (h_step_41229 D hD).2.trans Set.inter_subset_left⟩
    · exact ⟨(h_step_1551 D hD).1, (h_step_1551 D hD).2.trans Set.inter_subset_left⟩
  · rw [Set.sUnion_union, ← he₁, ← he₂, ← Set.inter_union_distrib_left,
      Set.inter_eq_left.mpr hsub]

private lemma i_union_eq_lem_8 (hN : AuxStruct322 X 𝓕) (W : Set A) (hW : aux_sym_223 X 𝓕 W) :
    {Y | Maximal (fun Y => auxDef_14139 X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
      W = ⋃₀ {Y | Maximal (fun Y => auxDef_14139 X 𝓕 Y ∧ Y ⊆ W) Y} := by
  obtain ⟨𝒟, hf, hD, he⟩ := i_union_eq_lem_5 hN W hW
  have aux_sym_446 : ∀ D ∈ 𝒟, aux_sym_223 X 𝓕 D := fun D hD' => (hD D hD').1.1
  have key : ∀ M, Maximal (· ∈ 𝒟) M → Maximal (fun Y => auxDef_14139 X 𝓕 Y ∧ Y ⊆ W) M := by
    intro M hM
    refine ⟨hD M hM.1, fun Y hY h_step_48145 => ?_⟩
    obtain ⟨D, hD', h_step_12743⟩ := (i_union_mem_lem_3 hN 𝒟 hf aux_sym_446).2 Y hY.1
      (he ▸ hY.2)
    exact h_step_12743.trans (hM.2 hD' (h_step_48145.trans h_step_12743))
  refine ⟨hf.subset fun M hM => ?_, ?_⟩
  · obtain ⟨D, hD', h_step_38491⟩ := (i_union_mem_lem_3 hN 𝒟 hf aux_sym_446).2 M hM.1.1
      (he ▸ hM.1.2)
    have h_step_39252 : D ⊆ M := hM.2 (hD D hD') h_step_38491
    exact (Set.Subset.antisymm h_step_38491 h_step_39252) ▸ hD'
  · refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun M hM => hM.1.2)
    rw [he] at hx
    obtain ⟨D, hD', hxD⟩ := hx
    obtain ⟨M, h_step_39252, hM⟩ := hf.exists_le_maximal hD'
    exact ⟨M, key M hM, h_step_39252 hxD⟩

private lemma aux_lem_18191 (hN : AuxStruct322 X 𝓕) (W : Set A) : BddAbove (aux_decl_20 X 𝓕 W) :=
by
  refine BddAbove.mono ?_ hN.bdd
  rintro _ ⟨c, hc, h_step_37944⟩
  exact ⟨c, hc, fun i => ⟨(h_step_37944 i).1, aux_subset_lem_65 (h_step_37944 i).1.1⟩⟩

private lemma aux_sym_6367 (hN : AuxStruct322 X 𝓕) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le_csSup' (aux_lem_18191 hN W') fun _ ⟨c, hc, h_step_37944⟩ =>
    ⟨c, hc, fun i => ⟨(h_step_37944 i).1, (h_step_37944 i).2.trans h⟩⟩

private lemma aux_lem_6067 (hN : AuxStruct322 X 𝓕) {W : Set A} (hW : auxDef_14139 X 𝓕 W) :
    IsGreatest (aux_decl_20 X 𝓕 W) (dim X 𝓕 W) := by
  have aux_sym_8036 : (aux_decl_20 X 𝓕 W).Nonempty :=
    ⟨0, fun _ => W, fun i j hij => absurd hij (by omega), fun _ => ⟨hW, le_rfl⟩⟩
  exact ⟨Nat.sSup_mem aux_sym_8036 (aux_lem_18191 hN W), fun _ hm => le_csSup (aux_lem_18191 hN W) hm⟩

private lemma aux_mem_lem_59 {W W' : Set A} {n : ℕ} (hn : n ∈ aux_decl_20 X 𝓕 W)
    (hW' : auxDef_14139 X 𝓕 W') (h : W ⊂ W') : n + 1 ∈ aux_decl_20 X 𝓕 W' := by
  obtain ⟨c, hc, h_step_37944⟩ := hn
  let c' : Fin (n + 2) → Set A := Fin.snoc (α := fun _ => Set A) c W'
  refine ⟨c', fun i j hij => ?_, fun i => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast k => simpa [c'] using Set.ssubset_of_subset_of_ssubset (h_step_37944 k).2 h
    | cast k =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast l => simpa [c'] using hc (Fin.castSucc_lt_castSucc_iff.mp hij)
  · induction i using Fin.lastCases with
    | last => simpa [c'] using hW'
    | cast k => simpa [c'] using ⟨(h_step_37944 k).1, (h_step_37944 k).2.trans h.subset⟩

private lemma aux_lt_lem_58 (hN : AuxStruct322 X 𝓕) {W W' : Set A} (hW : auxDef_14139 X 𝓕 W)
    (hW' : auxDef_14139 X 𝓕 W') (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' :=
  Nat.lt_of_succ_le
    (le_csSup (aux_lem_18191 hN W') (aux_mem_lem_59 (aux_lem_6067 hN hW).1 hW' h))

theorem aux_lem_28231 : aux_sym_10678 := by
  intro A X 𝓕 hN
  exact ⟨fun _ _ => aux_lem_5316, i_union_eq_lem_8 hN,
    i_union_mem_lem_3 hN, fun _ _ => aux_sym_6367 hN,
    fun _ hW => ⟨aux_lem_6067 hN hW, fun _ hW' => aux_lt_lem_58 hN hW hW'⟩⟩

end aux_sym_9078.F
