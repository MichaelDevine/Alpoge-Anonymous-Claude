import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

theorem ideal_supp_exists_of_scheme_lem {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : SchemesCurvesNs542 W p I m Mem Z) :
    ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ IsIdealAbsIdealIffPred2 N μ) ∧ SchemesCurvesNs130 W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          SchemesCurvesNs542 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) := by
  cases h with
  | val_fld_2724 h => exact Or.inl h
  | abs_le_lem_2164 hm => exact Or.inr (Or.inl hm)
  | val_fld_1954 M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 h_eq_hyp_6184 =>
      exact Or.inr (Or.inr (Or.inl ⟨M, N, μ, hI, hM, h_eq_hyp_9392, IsConvexMeasureExistsPred82, h_eq_hyp_6184⟩))
  | localize U hU h_eq_hyp_6184 => exact Or.inr (Or.inr (Or.inr ⟨U, hU, h_eq_hyp_6184⟩))

theorem schemes_curves_prop_of_ideal_supp_lem_96 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ IsIdealAbsIdealIffPred2 N μ) ∧ SchemesCurvesNs130 W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          SchemesCurvesNs542 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :
    SchemesCurvesNs542 W p I m Mem Z := by
  rcases h with h | h | ⟨M, N, μ, hI, hM, h_eq_hyp_9392, IsConvexMeasureExistsPred82, h_eq_hyp_6184⟩ | ⟨U, hU, h_eq_hyp_6184⟩
  · exact SchemesCurvesNs542.val_fld_2724 h
  · exact SchemesCurvesNs542.abs_le_lem_2164 h
  · exact SchemesCurvesNs542.val_fld_1954 M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 h_eq_hyp_6184
  · exact SchemesCurvesNs542.localize U hU h_eq_hyp_6184

theorem ideal_supp_iff_of_scheme_lem_4 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} :
    SchemesCurvesNs542 W p I m Mem Z ↔
      (((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
        (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
          ((Z.support : Set ↥W) ⊆ IsIdealAbsIdealIffPred2 N μ) ∧ SchemesCurvesNs130 W p N μ Mem Z) ∨
        (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
          (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
          ∀ (z : ↥W) (hz : z ∈ Z.support),
            SchemesCurvesNs542 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
              ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :=
  ⟨ideal_supp_exists_of_scheme_lem, schemes_curves_prop_of_ideal_supp_lem_96⟩

theorem schemes_curves_prop_of_ideal_supp_lem_34 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ)
    (hI : I = M * N) (hM : (M.support : Set ↥W) = ∅) (h_eq_hyp_9392 : m ≤ μ)
    (IsConvexMeasureExistsPred82 : (Z.support : Set ↥W) ⊆ IsIdealAbsIdealIffPred2 N μ)
    (h_eq_hyp_6184 : SchemesCurvesNs130 W p N μ Mem Z) :
    SchemesCurvesNs542 W p I m Mem Z := by
  refine SchemesCurvesNs542.val_fld_1954 M N μ hI ?_ h_eq_hyp_9392 IsConvexMeasureExistsPred82 h_eq_hyp_6184
  rw [hM]
  exact Set.empty_subset Mem

private theorem schemes_curves_subset_of_ideal_scheme_lem_6 {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : SchemesCurvesNs542 W p I m Mem Z) :
    ∀ h_subset_hyp_44 : Set ↥W, Mem ⊆ h_subset_hyp_44 → SchemesCurvesNs542 W p I m h_subset_hyp_44 Z := by
  refine SchemesCurvesNs542.rec
    (motive_1 := fun W p I m Mem Z _ =>
      ∀ h_subset_hyp_44 : Set ↥W, Mem ⊆ h_subset_hyp_44 → SchemesCurvesNs542 W p I m h_subset_hyp_44 Z)
    (motive_2 := fun W p N μ Mem Z _ =>
      ∀ h_subset_hyp_44 : Set ↥W, Mem ⊆ h_subset_hyp_44 → SchemesCurvesNs130 W p N μ h_subset_hyp_44 Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z hmem h_subset_hyp_44 hsub
    exact SchemesCurvesNs542.val_fld_2724 (Set.Subset.trans hmem hsub)
  · intro W p I m Mem Z hm h_subset_hyp_44 _
    exact SchemesCurvesNs542.abs_le_lem_2164 hm
  · intro W p I m Mem Z M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 _ ih h_subset_hyp_44 hsub
    exact SchemesCurvesNs542.val_fld_1954 M N μ hI (Set.Subset.trans hM hsub) h_eq_hyp_9392 IsConvexMeasureExistsPred82 (ih h_subset_hyp_44 hsub)
  · intro W p I m Mem Z U hU _ ih h_subset_hyp_44 hsub
    refine SchemesCurvesNs542.localize U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' h_subset_hyp_44) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z hmem h_subset_hyp_44 hsub
    exact SchemesCurvesNs130.val_fld_2724 (Set.Subset.trans hmem hsub)
  · intro W p N μ Mem Z h_eq_hyp_9392 h_subset_hyp_44 _
    exact SchemesCurvesNs130.abs_le_lem_2164 h_eq_hyp_9392
  · intro W p N μ Mem Z U hU _ ih h_subset_hyp_44 hsub
    refine SchemesCurvesNs130.val_fld_8 U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' h_subset_hyp_44) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894 _ ih h_subset_hyp_44 hsub
    refine SchemesCurvesNs130.core_arithmetic_prop_lem_28 U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 ?_ ?_
    · intro z hz CoreArithmeticNs598 h_card_hyp_38 x hx
      exact h_step_hyp_13894 z hz CoreArithmeticNs598 h_card_hyp_38 x fun hmem => hx (hsub hmem)
    · intro z hz CoreArithmeticNs598 h_card_hyp_38
      exact ih z hz CoreArithmeticNs598 h_card_hyp_38 (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' h_subset_hyp_44)
        (Set.preimage_mono hsub)

theorem schemes_curves_prop_of_ideal_scheme_lem_288 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem h_subset_hyp_44 : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ h_subset_hyp_44)
    (h : SchemesCurvesNs542 W p I m Mem Z) :
    SchemesCurvesNs542 W p I m h_subset_hyp_44 Z := by
  exact schemes_curves_subset_of_ideal_scheme_lem_6 h h_subset_hyp_44 hsub

private theorem schemes_curves_subset_of_ideal_scheme_lem_16 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : SchemesCurvesNs130 W p N μ Mem Z) :
    ∀ h_subset_hyp_44 : Set ↥W, Mem ⊆ h_subset_hyp_44 → SchemesCurvesNs130 W p N μ h_subset_hyp_44 Z := by
  refine @SchemesCurvesNs130.rec k ‹Field k›
    (fun W p I m Mem Z _ => ∀ h_subset_hyp_44 : Set ↥W, Mem ⊆ h_subset_hyp_44 → SchemesCurvesNs542 W p I m h_subset_hyp_44 Z)
    (fun W p N μ Mem Z _ => ∀ h_subset_hyp_44 : Set ↥W, Mem ⊆ h_subset_hyp_44 → SchemesCurvesNs130 W p N μ h_subset_hyp_44 Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ W p N μ Mem Z h
  · intro W p I m Mem Z hmem h_subset_hyp_44 hs
    exact SchemesCurvesNs542.val_fld_2724 (Set.Subset.trans hmem hs)
  · intro W p I m Mem Z hm h_subset_hyp_44 _
    exact SchemesCurvesNs542.abs_le_lem_2164 hm
  · intro W p I m Mem Z M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 _ ih h_subset_hyp_44 hs
    exact SchemesCurvesNs542.val_fld_1954 M N μ hI (Set.Subset.trans hM hs) h_eq_hyp_9392 IsConvexMeasureExistsPred82 (ih h_subset_hyp_44 hs)
  · intro W p I m Mem Z U hU _ ih h_subset_hyp_44 hs
    exact SchemesCurvesNs542.localize U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' h_subset_hyp_44) (Set.preimage_mono hs)
  · intro W p N μ Mem Z hmem h_subset_hyp_44 hs
    exact SchemesCurvesNs130.val_fld_2724 (Set.Subset.trans hmem hs)
  · intro W p N μ Mem Z h_eq_hyp_9392 h_subset_hyp_44 _
    exact SchemesCurvesNs130.abs_le_lem_2164 h_eq_hyp_9392
  · intro W p N μ Mem Z U hU _ ih h_subset_hyp_44 hs
    exact SchemesCurvesNs130.val_fld_8 U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' h_subset_hyp_44) (Set.preimage_mono hs)
  · intro W p N μ Mem Z U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894 _ ih h_subset_hyp_44 hs
    refine SchemesCurvesNs130.core_arithmetic_prop_lem_28 U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 ?_ ?_
    · intro z hz CoreArithmeticNs598 matrix_eq_zero_lem_168 x hx
      exact h_step_hyp_13894 z hz CoreArithmeticNs598 matrix_eq_zero_lem_168 x fun hm => hx (hs hm)
    · intro z hz CoreArithmeticNs598 matrix_eq_zero_lem_168
      exact ih z hz CoreArithmeticNs598 matrix_eq_zero_lem_168 (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' h_subset_hyp_44)
        (Set.preimage_mono hs)

theorem schemes_curves_prop_of_ideal_scheme_lem_240 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem h_subset_hyp_44 : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ h_subset_hyp_44)
    (h : SchemesCurvesNs130 W p N μ Mem Z) :
    SchemesCurvesNs130 W p N μ h_subset_hyp_44 Z := by
  exact schemes_curves_subset_of_ideal_scheme_lem_16 h h_subset_hyp_44 hsub

end SchemesCurvesNs936
