import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafOptionLe

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

theorem sheaf_comap_le_of_scheme_lem {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxNs3813 W p I m Mem Z) :
    ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ aux_sym_2398 N μ) ∧ AuxNs1066 W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          AuxNs3813 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) := by
  cases h with
  | ctorSchemeSheaf_3 h => exact Or.inl h
  | aux_sym_9646 hm => exact Or.inr (Or.inl hm)
  | ctorSchemeSheaf_2 M N μ hI hM h_step_53620 aux_sym_5944 h_step_35614 =>
      exact Or.inr (Or.inr (Or.inl ⟨M, N, μ, hI, hM, h_step_53620, aux_sym_5944, h_step_35614⟩))
  | localize U hU h_step_35614 => exact Or.inr (Or.inr (Or.inr ⟨U, hU, h_step_35614⟩))

theorem of_scheme_sheaf_lem_286 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ aux_sym_2398 N μ) ∧ AuxNs1066 W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          AuxNs3813 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :
    AuxNs3813 W p I m Mem Z := by
  rcases h with h | h | ⟨M, N, μ, hI, hM, h_step_53620, aux_sym_5944, h_step_35614⟩ | ⟨U, hU, h_step_35614⟩
  · exact AuxNs3813.ctorSchemeSheaf_3 h
  · exact AuxNs3813.aux_sym_9646 h
  · exact AuxNs3813.ctorSchemeSheaf_2 M N μ hI hM h_step_53620 aux_sym_5944 h_step_35614
  · exact AuxNs3813.localize U hU h_step_35614

theorem sheaf_comap_iff_of_scheme_lem {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} :
    AuxNs3813 W p I m Mem Z ↔
      (((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
        (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
          ((Z.support : Set ↥W) ⊆ aux_sym_2398 N μ) ∧ AuxNs1066 W p N μ Mem Z) ∨
        (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
          (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
          ∀ (z : ↥W) (hz : z ∈ Z.support),
            AuxNs3813 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
              ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :=
  ⟨sheaf_comap_le_of_scheme_lem, of_scheme_sheaf_lem_286⟩

theorem of_scheme_sheaf_lem_108 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ)
    (hI : I = M * N) (hM : (M.support : Set ↥W) = ∅) (h_step_53620 : m ≤ μ)
    (aux_sym_5944 : (Z.support : Set ↥W) ⊆ aux_sym_2398 N μ)
    (h_step_35614 : AuxNs1066 W p N μ Mem Z) :
    AuxNs3813 W p I m Mem Z := by
  refine AuxNs3813.ctorSchemeSheaf_2 M N μ hI ?_ h_step_53620 aux_sym_5944 h_step_35614
  rw [hM]
  exact Set.empty_subset Mem

private theorem subset_of_scheme_sheaf_lem_8 {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxNs3813 W p I m Mem Z) :
    ∀ h_step_8331 : Set ↥W, Mem ⊆ h_step_8331 → AuxNs3813 W p I m h_step_8331 Z := by
  refine AuxNs3813.rec
    (motive_1 := fun W p I m Mem Z _ =>
      ∀ h_step_8331 : Set ↥W, Mem ⊆ h_step_8331 → AuxNs3813 W p I m h_step_8331 Z)
    (motive_2 := fun W p N μ Mem Z _ =>
      ∀ h_step_8331 : Set ↥W, Mem ⊆ h_step_8331 → AuxNs1066 W p N μ h_step_8331 Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z hmem h_step_8331 hsub
    exact AuxNs3813.ctorSchemeSheaf_3 (Set.Subset.trans hmem hsub)
  · intro W p I m Mem Z hm h_step_8331 _
    exact AuxNs3813.aux_sym_9646 hm
  · intro W p I m Mem Z M N μ hI hM h_step_53620 aux_sym_5944 _ ih h_step_8331 hsub
    exact AuxNs3813.ctorSchemeSheaf_2 M N μ hI (Set.Subset.trans hM hsub) h_step_53620 aux_sym_5944 (ih h_step_8331 hsub)
  · intro W p I m Mem Z U hU _ ih h_step_8331 hsub
    refine AuxNs3813.localize U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' h_step_8331) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z hmem h_step_8331 hsub
    exact AuxNs1066.ctorSchemeSheaf_3 (Set.Subset.trans hmem hsub)
  · intro W p N μ Mem Z h_step_53620 h_step_8331 _
    exact AuxNs1066.aux_sym_9646 h_step_53620
  · intro W p N μ Mem Z U hU _ ih h_step_8331 hsub
    refine AuxNs1066.ctorSchemeSheaf U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' h_step_8331) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252 _ ih h_step_8331 hsub
    refine AuxNs1066.aux_sym_188 U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 ?_ ?_
    · intro z hz aux_sym_1383 h_step_15536 x hx
      exact h_step_12252 z hz aux_sym_1383 h_step_15536 x fun hmem => hx (hsub hmem)
    · intro z hz aux_sym_1383 h_step_15536
      exact ih z hz aux_sym_1383 h_step_15536 (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' h_step_8331)
        (Set.preimage_mono hsub)

theorem of_scheme_sheaf_lem_148 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem h_step_8331 : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ h_step_8331)
    (h : AuxNs3813 W p I m Mem Z) :
    AuxNs3813 W p I m h_step_8331 Z := by
  exact subset_of_scheme_sheaf_lem_8 h h_step_8331 hsub

private theorem subset_of_scheme_sheaf_lem_22 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxNs1066 W p N μ Mem Z) :
    ∀ h_step_8331 : Set ↥W, Mem ⊆ h_step_8331 → AuxNs1066 W p N μ h_step_8331 Z := by
  refine @AuxNs1066.rec k ‹Field k›
    (fun W p I m Mem Z _ => ∀ h_step_8331 : Set ↥W, Mem ⊆ h_step_8331 → AuxNs3813 W p I m h_step_8331 Z)
    (fun W p N μ Mem Z _ => ∀ h_step_8331 : Set ↥W, Mem ⊆ h_step_8331 → AuxNs1066 W p N μ h_step_8331 Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ W p N μ Mem Z h
  · intro W p I m Mem Z hmem h_step_8331 hs
    exact AuxNs3813.ctorSchemeSheaf_3 (Set.Subset.trans hmem hs)
  · intro W p I m Mem Z hm h_step_8331 _
    exact AuxNs3813.aux_sym_9646 hm
  · intro W p I m Mem Z M N μ hI hM h_step_53620 aux_sym_5944 _ ih h_step_8331 hs
    exact AuxNs3813.ctorSchemeSheaf_2 M N μ hI (Set.Subset.trans hM hs) h_step_53620 aux_sym_5944 (ih h_step_8331 hs)
  · intro W p I m Mem Z U hU _ ih h_step_8331 hs
    exact AuxNs3813.localize U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' h_step_8331) (Set.preimage_mono hs)
  · intro W p N μ Mem Z hmem h_step_8331 hs
    exact AuxNs1066.ctorSchemeSheaf_3 (Set.Subset.trans hmem hs)
  · intro W p N μ Mem Z h_step_53620 h_step_8331 _
    exact AuxNs1066.aux_sym_9646 h_step_53620
  · intro W p N μ Mem Z U hU _ ih h_step_8331 hs
    exact AuxNs1066.ctorSchemeSheaf U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' h_step_8331) (Set.preimage_mono hs)
  · intro W p N μ Mem Z U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252 _ ih h_step_8331 hs
    refine AuxNs1066.aux_sym_188 U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 ?_ ?_
    · intro z hz aux_sym_1383 aux_sym_5952 x hx
      exact h_step_12252 z hz aux_sym_1383 aux_sym_5952 x fun hm => hx (hs hm)
    · intro z hz aux_sym_1383 aux_sym_5952
      exact ih z hz aux_sym_1383 aux_sym_5952 (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' h_step_8331)
        (Set.preimage_mono hs)

theorem of_scheme_sheaf_lem_126 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem h_step_8331 : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ h_step_8331)
    (h : AuxNs1066 W p N μ Mem Z) :
    AuxNs1066 W p N μ h_step_8331 Z := by
  exact subset_of_scheme_sheaf_lem_22 h h_step_8331 hsub

end AuxNs6572
