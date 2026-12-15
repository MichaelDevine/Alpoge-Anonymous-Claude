import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

section Perm

variable {X : Scheme.{u}} {k : Type u} [Field k]

private def combinatoricsGraphDef_578 (f : ℕ → ℕ) (i : ℕ) : ℕ := if i = 0 then 0 else f (i - 1) + 1

private def injDef_36 (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i

private theorem inj_prop_lem_212 {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (combinatoricsGraphDef_578 f) := by
  intro i i' hii
  simp only [combinatoricsGraphDef_578] at hii
  by_cases h1 : i = 0
  · by_cases h2 : i' = 0
    · omega
    · rw [if_pos h1, if_neg h2] at hii
      omega
  · by_cases h2 : i' = 0
    · rw [if_neg h1, if_pos h2] at hii
      omega
    · rw [if_neg h1, if_neg h2] at hii
      have h3 : f (i - 1) = f (i' - 1) := by omega
      have h4 := hf h3
      omega

private theorem inj_exists_lem_40 : Function.Injective injDef_36 := by
  intro i i' hii
  simp only [injDef_36] at hii
  split_ifs at hii <;> omega

private theorem schemes_curves_eq_of_inj_lem_16 {α : Type*} {l l' : List α} (hp : l.Perm l') :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i : ℕ, l'[i]? = l[f i]? := by
  induction hp with
  | nil => exact ⟨id, Function.injective_id, fun i => by simp⟩
  | cons _b _hq ih =>
      obtain ⟨f, hfinj, h_step_hyp_58308⟩ := ih
      refine ⟨combinatoricsGraphDef_578 f, inj_prop_lem_212 hfinj, ?_⟩
      intro i
      simp only [combinatoricsGraphDef_578]
      by_cases h1 : i = 0
      · subst h1
        simp
      · rw [if_neg h1]
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
        simpa using h_step_hyp_58308 j
  | swap _u _v _t =>
      refine ⟨injDef_36, inj_exists_lem_40, ?_⟩
      intro i
      simp only [injDef_36]
      by_cases h1 : i = 0
      · subst h1
        simp
      · by_cases h2 : i = 1
        · subst h2
          simp
        · rw [if_neg h1, if_neg h2]
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩
          simp
  | trans h_step_hyp_29902 h_step_hyp_37454 ih₁ ih₂ =>
      obtain ⟨f₁, hf₁, hg₁⟩ := ih₁
      obtain ⟨f₂, hf₂, hg₂⟩ := ih₂
      refine ⟨fun i => f₁ (f₂ i), ?_, ?_⟩
      · intro i i' hii
        exact hf₂ (hf₁ hii)
      · intro i
        rw [hg₂ i]
        exact hg₁ (f₂ i)

theorem schemes_curves_prop_of_ideal_lem_270 (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E') (x : X)
    (hE : SchemesCurvesNs908 p E x) : SchemesCurvesNs908 p E' x := by
  obtain ⟨f, hfinj, h_step_hyp_58308⟩ := schemes_curves_eq_of_inj_lem_16 h
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.convex_measure_exists_lem_112
  have hflt : ∀ i, i < E'.length → f i < E.length := by
    intro i hi
    by_contra hcon
    have hnone : E[f i]? = none := List.getElem?_eq_none (by omega)
    have hg := h_step_hyp_58308 i
    rw [hnone, List.getElem?_eq_getElem hi] at hg
    exact Option.some_ne_none _ hg
  have h_eq_hyp_322 : ∀ (i : ℕ) (hi : i < E'.length), E'[i]'hi = E[f i]'(hflt i hi) := by
    intro i hi
    have hg := h_step_hyp_58308 i
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hflt i hi)] at hg
    exact Option.some.inj hg
  refine schemes_curves_prop_of_ideal_scheme_lem_246 ⟨U, hxU, m, c, fun i => a (f i), ?_, ?_, ?_⟩
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    exact hfinj (h1 (f i) (hflt i hi) (f j) (hflt j hj) t hti matrix_linear_eq_lem_4026)
  · intro i hi ha
    rw [h_eq_hyp_322 i hi]
    exact h2 (f i) (hflt i hi) ha
  · intro i hi t ht
    rw [h_eq_hyp_322 i hi]
    exact h3 (f i) (hflt i hi) t ht

theorem schemes_curves_prop_of_ideal_lem_20 (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (hE : SchemesCurvesNs108 p E) : SchemesCurvesNs108 p E' := by
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, hpos⟩ := (schemes_curves_prop_of_ideal_scheme_lem_582 p E).mp hE
  exact (schemes_curves_prop_of_ideal_scheme_lem_582 p E').mpr
    ⟨fun D hD => polynomial_rings_eq_of_mvpoly_poly_lem_560 D (h.mem_iff.mpr hD), fun x => schemes_curves_prop_of_ideal_lem_270 p h x (hpos x)⟩

private theorem schemes_curves_lt_lem_4 {α : Type*} {l l' : List α} (h_step_hyp_4030 : l.Perm l') :
    ∃ g : ℕ → ℕ,
      (∀ i, i < l'.length → g i < l.length) ∧
      (∀ i, i < l'.length → l[g i]? = l'[i]?) ∧
      (∀ i i', i < l'.length → i' < l'.length → g i = g i' → i = i') := by
  induction h_step_hyp_4030 with
  | nil =>
    refine ⟨id, fun i hi => ?_, fun i hi => ?_, fun i i' hi _ _ => ?_⟩
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
  | cons _x _hp ih =>
    obtain ⟨g, hg1, hg2, hg3⟩ := ih
    obtain ⟨G, h_ne_zero_hyp_1506, h_le_hyp_6126⟩ : ∃ G : ℕ → ℕ, G 0 = 0 ∧ ∀ j, G (j + 1) = g j + 1 := by
      refine ⟨fun i => if i = 0 then 0 else g (i - 1) + 1, by simp, fun j => ?_⟩
      simp
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [h_ne_zero_hyp_1506]
        simp only [List.length_cons]
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have h_ne_zero_hyp_298 := hg1 j (by simp only [List.length_cons] at hi; omega)
        rw [h_le_hyp_6126 j]
        simp only [List.length_cons]
        omega
    · by_cases h0 : i = 0
      · subst h0
        rw [h_ne_zero_hyp_1506, List.getElem?_cons_zero, List.getElem?_cons_zero]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [h_le_hyp_6126 j, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact hg2 j (by simp only [List.length_cons] at hi; omega)
    · by_cases h0 : i = 0
      · by_cases h_deriv_hyp_28 : i' = 0
        · rw [h0, h_deriv_hyp_28]
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [h0, h_ne_zero_hyp_1506, h_le_hyp_6126 j'] at he
          omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        by_cases h_deriv_hyp_28 : i' = 0
        · rw [h_deriv_hyp_28, h_ne_zero_hyp_1506, h_le_hyp_6126 j] at he
          omega
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [h_le_hyp_6126 j, h_le_hyp_6126 j'] at he
          have h_step_hyp_38906 := hg3 j j' (by simp only [List.length_cons] at hi; omega)
            (by simp only [List.length_cons] at hi'; omega) (by omega)
          omega
  | swap _a _b h_step_hyp_3896 =>
    obtain ⟨G, h_ne_zero_hyp_1506, val_fld_2938, h_le_hyp_6126⟩ :
        ∃ G : ℕ → ℕ, G 0 = 0 + 1 ∧ G (0 + 1) = 0 ∧ ∀ j, G (j + 1 + 1) = j + 1 + 1 := by
      refine ⟨fun i => if i = 0 then 1 else if i = 1 then 0 else i, by simp, by simp,
        fun j => ?_⟩
      simp
    have h_step_hyp_40434 : ∀ n, G (G n) = n := by
      intro n
      by_cases h0 : n = 0
      · subst h0
        rw [h_ne_zero_hyp_1506, val_fld_2938]
      · by_cases h1 : n = 0 + 1
        · subst h1
          rw [val_fld_2938, h_ne_zero_hyp_1506]
        · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
          rw [h_le_hyp_6126 j, h_le_hyp_6126 j]
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [h_ne_zero_hyp_1506]
        simp only [List.length_cons]
        omega
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [val_fld_2938]
          simp only [List.length_cons]
          omega
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          simp only [List.length_cons] at hi
          rw [h_le_hyp_6126 j]
          simp only [List.length_cons]
          omega
    · by_cases h0 : i = 0
      · subst h0
        rw [h_ne_zero_hyp_1506, List.getElem?_cons_succ, List.getElem?_cons_zero,
          List.getElem?_cons_zero]
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [val_fld_2938, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.getElem?_cons_zero]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          rw [h_le_hyp_6126 j, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ]
    · rw [← h_step_hyp_40434 i, he, h_step_hyp_40434 i']
  | trans h_step_hyp_6568 h_step_hyp_27100 ih₁ ih₂ =>
    obtain ⟨g₁, hA1, hA2, val_fld_2980⟩ := ih₁
    obtain ⟨g₂, hB1, val_fld_2436, val_fld_5392⟩ := ih₂
    refine ⟨fun i => g₁ (g₂ i), fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · exact hA1 (g₂ i) (hB1 i hi)
    · exact (hA2 (g₂ i) (hB1 i hi)).trans (val_fld_2436 i hi)
    · exact val_fld_5392 i i' hi hi' (val_fld_2980 (g₂ i) (g₂ i') (hB1 i hi) (hB1 i' hi') he)

theorem schemes_curves_prop_of_ideal_lem_312 (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) : SchemesCurvesBaseNs2 p Z E' := by
  obtain ⟨g, hg1, hg2, hg3⟩ := schemes_curves_lt_lem_4 h
  have heq : ∀ (i : ℕ) (hi : i < E'.length), E[g i]'(hg1 i hi) = E'[i]'hi := by
    intro i hi
    have hh := hg2 i hi
    rw [List.getElem?_eq_getElem (hg1 i hi), List.getElem?_eq_getElem hi] at hh
    exact Option.some.inj hh
  refine schemes_curves_prop_of_ideal_supp_lem_106 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := IsConvexMeasureExistsPred82 x hx
  refine ⟨U, hxU, m, c, fun i => a (g i), S, ?_, ?_, ?_, h4⟩
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    exact hg3 i j hi hj (h1 (g i) (hg1 i hi) (g j) (hg1 j hj) t hti matrix_linear_eq_lem_4026)
  · intro i hi hnone
    rw [← heq i hi]
    exact h2 (g i) (hg1 i hi) hnone
  · intro i hi t hti
    rw [← heq i hi]
    exact h3 (g i) (hg1 i hi) t hti

end Perm

section Pushforward

variable {P : Scheme.{u}}

private theorem schemes_curves_eq_of_scheme_lem_286 {A B : Scheme.{u}} (f : A ⟶ B) [QuasiCompact f]
    (V : B.affineOpens) :
    f.ker.ideal V = RingHom.ker (f.appLE (V : B.Opens) (f ⁻¹ᵁ (V : B.Opens)) le_rfl).hom := by
  simp only [Scheme.Hom.appLE_eq_app]
  simp

private theorem schemes_curves_eq_of_scheme_lem_182 {A B : Scheme.{u}} (f : A ⟶ B) (W : B.Opens)
    {V₁ V₂ : A.Opens} (h : V₁ = V₂) (e₁ : V₁ ≤ f ⁻¹ᵁ W) (e₂ : V₂ ≤ f ⁻¹ᵁ W) :
    RingHom.ker (f.appLE W V₁ e₁).hom = RingHom.ker (f.appLE W V₂ e₂).hom := by
  subst h
  rfl

theorem ideal_eq_lem_24 (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    {U : P.Opens} (hU : IsAffineOpen U) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, schemes_curves_prop_of_ideal_scheme_lem_30 H hU⟩) := by
  have h_step_hyp_49578 : QuasiCompact Z.subschemeι := inferInstance
  have h_step_hyp_25378 : QuasiCompact (Z.subschemeι ≫ H.subschemeι) := inferInstance
  have hopen : (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U
      = Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) :=
    Scheme.Hom.comp_preimage ..
  have hle : Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)
      ≤ (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U := le_of_eq hopen.symm
  have h1 : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      RingHom.ker ((Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle).hom :=
    (schemes_curves_eq_of_scheme_lem_286 (Z.subschemeι ≫ H.subschemeι) ⟨U, hU⟩).trans
      (schemes_curves_eq_of_scheme_lem_182 (Z.subschemeι ≫ H.subschemeι) U hopen le_rfl hle)
  have h2 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, schemes_curves_prop_of_ideal_scheme_lem_30 H hU⟩ =
      RingHom.ker (Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl).hom :=
    (congrArg (fun I : H.subscheme.IdealSheafData =>
        I.ideal ⟨H.subschemeι ⁻¹ᵁ U, schemes_curves_prop_of_ideal_scheme_lem_30 H hU⟩)
      (Scheme.IdealSheafData.ker_subschemeι Z)).symm.trans
      (schemes_curves_eq_of_scheme_lem_286 Z.subschemeι
        ⟨H.subschemeι ⁻¹ᵁ U, schemes_curves_prop_of_ideal_scheme_lem_30 H hU⟩)
  have hcomp : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl ≫
      Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl
      = (Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle := by
    simp only [Scheme.Hom.appLE_comp_appLE]
  rw [h1, h2, ← hcomp, CommRingCat.hom_comp]
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_comap, RingHom.comp_apply]

private theorem schemes_curves_eq_of_scheme_lem_1074 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (U : C.Opens) (x : Γ(C, U)) :
    ((f ≫ g).app U).hom x = (f.app (g ⁻¹ᵁ U)).hom ((g.app U).hom x) := rfl

private theorem schemes_curves_eq_zero_of_ideal_scheme_lem_16 {P : Scheme.{u}} (H : P.IdealSheafData)
    (U : P.affineOpens) (x : Γ(P, U.1)) (hx : x ∈ H.ideal U) :
    (H.subschemeι.app U.1).hom x = 0 := by
  have matrix_linear_exists_lem_288 : (H.subschemeι.app U.1).hom x
      = (H.subschemeObjIso U).inv.hom (Ideal.Quotient.mk (H.ideal U) x) :=
    congrArg (fun g => CommRingCat.Hom.hom g x) (Scheme.IdealSheafData.subschemeι_app H U)
  rw [matrix_linear_exists_lem_288, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

theorem schemes_curves_le_of_ideal_lem_102 (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData) :
    H ≤ (Z.subschemeι ≫ H.subschemeι).ker := by
  simp only [Scheme.Hom.ker]
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U x hx
  simp only [RingHom.mem_ker]
  rw [schemes_curves_eq_of_scheme_lem_1074 Z.subschemeι H.subschemeι U.1 x,
    schemes_curves_eq_zero_of_ideal_scheme_lem_16 H U x hx]
  exact map_zero _

variable {k : Type u} [Field k]

theorem schemes_curves_prop_of_ideal_lem_380 (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData) {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : SchemesCurvesNs632 p U n) (j₀ : Fin n) (S : Finset (Fin n))
    (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {j₀})
    (IsConvexMeasureExistsPred82 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, schemes_curves_prop_of_ideal_scheme_lem_30 H hU⟩ =
      Ideal.span
        ((fun j : Fin n =>
          (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 j)) ''
            (S : Set (Fin n)))) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.span (c.artinGaloisDef_50 '' ((insert j₀ S : Finset (Fin n)) : Set (Fin n))) := by
  classical
  have happ : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl = H.subschemeι.app U := by
    rw [Scheme.Hom.appLE_eq_app]
  have hsurj : Function.Surjective (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
    rw [happ]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩
  have hcomap : Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ⊥
      = H.ideal ⟨U, hU⟩ := by
    rw [happ, ← RingHom.ker_eq_comap_bot]
    exact Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
  have h_step_hyp_55026 : H.ideal ⟨U, hU⟩ = Ideal.span {c.artinGaloisDef_50 j₀} := by
    rw [c.ideal_eq_lem_158 hU H {j₀} hH, Finset.coe_singleton, Set.image_singleton]
  have key := ideal_eq_lem_24 H Z hU
  rw [IsConvexMeasureExistsPred82] at key
  have h_step_hyp_6472 : ((fun j : Fin n =>
        (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 j)) ''
          (S : Set (Fin n)))
      = (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.artinGaloisDef_50 '' (S : Set (Fin n))) :=
    (Set.image_image _ _ _).symm
  have mvpoly_poly_coeff_eq_lem_106 : Ideal.map (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin n))))
      = Ideal.span ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.artinGaloisDef_50 '' (S : Set (Fin n)))) :=
    Ideal.map_span _ _
  rw [key, h_step_hyp_6472, ← mvpoly_poly_coeff_eq_lem_106, Ideal.comap_map_of_surjective _ hsurj, hcomap, h_step_hyp_55026,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
  exact le_antisymm (sup_le le_sup_right le_sup_left) (sup_le le_sup_right le_sup_left)

end Pushforward

section ConvexMeasureNs240

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem schemes_curves_eq_lem_2780 (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] {U : X.Opens} (hU : IsAffineOpen U) (x : X)
    (hx : x ∈ U) {m m' : ℕ} (c : SchemesCurvesNs632 p U m) (c' : SchemesCurvesNs632 p U m') : m = m' := by
  let h_step_hyp_15118 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
  let h_step_hyp_40566 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let h_step_hyp_1390 : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have h_step_hyp_45466 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.mvpoly_poly_prop_lem
  have h_step_hyp_49928 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.mvpoly_poly_prop_lem
  have h_step_hyp_39278 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.mvpoly_poly_prop_lem_322 hU
  have h_step_hyp_17106 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.mvpoly_poly_prop_lem_322 hU
  have h_step_hyp_10112 : Nontrivial Γ(X, U) :=
    RingHom.domain_nontrivial (X.presheaf.germ U x hx).hom
  have h1 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m)) :=
    Module.finrank_eq_card_basis (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin m)) Γ(X, U))
  have h2 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m')) :=
    Module.finrank_eq_card_basis (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin m')) Γ(X, U))
  have h3 : Fintype.card (ULift.{u} (Fin m)) = Fintype.card (ULift.{u} (Fin m')) :=
    h1.symm.trans h2
  simpa using h3

end ConvexMeasureNs240

section h_step_hyp_17092

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem schemes_curves_eq_of_ideal_lem_180 (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData)
    [AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p)]
    {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : SchemesCurvesNs632 p U n) (j₁ : Fin n)
    (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {j₁})
    {V : H.subscheme.Opens} (_hV : IsAffineOpen V) {m' : ℕ}
    (c' : SchemesCurvesNs632 (H.subschemeι ≫ p) V m')
    (y : H.subscheme) (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    m' + 1 = n := by
  have h_mem_hyp_1954 : y ∈ (H.subschemeι ⁻¹ᵁ U) ⊓ V := ⟨hyU, hyV⟩
  obtain ⟨W, h_step_hyp_818, h_step_hyp_4652, h_le_hyp_9018⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp H.subscheme.isBasis_affineOpens h_mem_hyp_1954
  have hW : IsAffineOpen W := h_step_hyp_818
  have h_val_hyp_138 : W ≤ H.subschemeι ⁻¹ᵁ U := le_trans h_le_hyp_9018 inf_le_left
  have h_sum_hyp_116 : W ≤ V := le_trans h_le_hyp_9018 inf_le_right
  have key := schemes_curves_eq_lem_2780 (H.subschemeι ≫ p) hW y h_step_hyp_4652
    ((c.cardIdealDef hU H {j₁} hH).core_arithmetic_prop_of_inj_lem h_val_hyp_138) (c'.core_arithmetic_prop_of_inj_lem h_sum_hyp_116)
  have hcard : ({j₁} : Finset (Fin n)).card = 1 := Finset.card_singleton j₁
  have hlt : (j₁ : ℕ) < n := j₁.isLt
  omega

def IsIdealPropPred22 (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData) : Prop :=
  ∀ x ∈ (Z.subschemeι ≫ H.subschemeι).ker.support,
    ∃ (U : P.Opens) (hU : IsAffineOpen U) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n)
      (j₀ : Fin n) (convexMeasureDef_462 : ℕ → Option (Fin n)) (S : Finset (Fin n)),
      idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {j₀} ∧
      (∀ i, ∀ hi : i < N.length, convexMeasureDef_462 i = none → idealSchemeIdealDef_4 (N[i]'hi) U = ⊤) ∧
      (∀ i, ∀ hi : i < N.length, ∀ j : Fin n, convexMeasureDef_462 i = some j →
        idealSchemeIdealDef_4 (N[i]'hi) U = c.mvpolyPolyIdealDef_54 {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        convexMeasureDef_462 i = some j → convexMeasureDef_462 i' = some j → i = i') ∧
      Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, schemes_curves_prop_of_ideal_scheme_lem_30 H hU⟩ =
        Ideal.span
          ((fun j : Fin n =>
            (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 j)) ''
              (S : Set (Fin n)))

private theorem schemes_curves_eq_of_scheme_lem_668 {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, X₁.schemes_curves_eq_of_scheme_lem_1036 (g₁ ≫ g₂) g₃]

private theorem schemes_curves_eq_of_scheme_lem_846 {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (U : Y₁.Opens)
    {A B : X₁.Opens} (e : A ≤ f ⁻¹ᵁ U) (e' : B ≤ f ⁻¹ᵁ U) (hAB : A ≤ B) :
    f.appLE U A e = f.appLE U B e' ≫ X₁.presheaf.map (homOfLE hAB).op := by
  have h1 : f.appLE U A e = f.app U ≫ X₁.presheaf.map (homOfLE e).op := rfl
  have h2 : f.appLE U B e' = f.app U ≫ X₁.presheaf.map (homOfLE e').op := rfl
  rw [h1, h2]
  exact (schemes_curves_eq_of_scheme_lem_668 (f.app U) (homOfLE e').op (homOfLE hAB).op (homOfLE e).op).symm

private theorem schemes_curves_eq_of_scheme_lem_296 {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact X₁.schemes_curves_eq_of_scheme_lem_1036 _ _

private theorem schemes_curves_eq_of_scheme_lem_26 {X₁ Y₁ : Scheme.{u}} (V : X₁.Opens)
    (g : V.toScheme ⟶ Y₁) {W : V.toScheme.Opens} (e1 : W ≤ V.ι ⁻¹ᵁ V)
    (e2 : W ≤ g ⁻¹ᵁ (⊤ : Y₁.Opens)) (x : Γ(Y₁, ⊤)) :
    (V.ι.appLE V W e1).hom (V.topIso.hom.hom (g.appTop.hom x))
      = (g.appLE ⊤ W e2).hom x := by
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have ha : V.ι.appLE V W e1
      = V.topIso.inv ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [schemes_curves_eq_of_scheme_lem_846 V.ι V e1 htop le_top, schemes_curves_eq_of_scheme_lem_296 V htop]
  have hb : g.appLE (⊤ : Y₁.Opens) W e2
      = g.appTop ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    have h1 : g.appLE (⊤ : Y₁.Opens) W e2
        = g.appTop ≫ V.toScheme.presheaf.map (homOfLE e2).op := rfl
    rw [h1]
    exact congrArg (fun z => g.appTop ≫ z) (V.toScheme.schemes_curves_eq_of_scheme_lem_1036 _ _)
  rw [ha, hb]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [Iso.hom_inv_id_apply]

private theorem ideal_scheme_eq_lem_24 {Y : Scheme.{u}} [IsAffine Y] (J : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Y⟩ = J := by
  simp

private theorem schemes_curves_eq_of_scheme_lem_374 {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ} (c : SchemesCurvesNs632 q U m)
    {W : U.toScheme.Opens} (e1 : W ≤ U.ι ⁻¹ᵁ U)
    (e2 : W ≤ c.map ⁻¹ᵁ (⊤ : (schemeDef_144 K m).Opens)) (j : Fin m) :
    (U.ι.appLE U W e1).hom (c.artinGaloisDef_50 j)
      = (c.map.appLE ⊤ W e2).hom
          (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin m))) := by
  rw [SchemesCurvesNs632.schemes_curves_eq_lem_2450]
  exact schemes_curves_eq_of_scheme_lem_26 U c.map e1 e2 _

private theorem schemes_curves_eq_of_ideal_scheme_lem_210 {X₁ : Scheme.{u}} {K : Type u}
    [Field K] {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 q U m) (hU : IsAffineOpen U) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : I.ideal ⟨U, hU⟩ = Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m)))) :
    idealSchemeIdealDef_4 I U = c.mvpolyPolyIdealDef_54 S := by
  have h_step_hyp_8614 : IsAffine (schemeDef_144 K m) := inferInstance
  have h_step_hyp_46074 : (idealDef_246 K m S).ideal ⟨⊤, isAffineOpen_top (schemeDef_144 K m)⟩
      = Ideal.span ((fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i)) '' (S : Set (Fin m))) := by
    rw [ideal_scheme_eq_lem_48]
    exact ideal_scheme_eq_lem_24 _
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro W
  have htop : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by
    intro y _
    exact y.2
  have h_step_hyp_40694 : (W.1 : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := le_trans le_top htop
  have h_step_hyp_58006 : (W.1 : U.toScheme.Opens) ≤ c.map ⁻¹ᵁ (⊤ : (schemeDef_144 K m).Opens) := by
    intro y _
    trivial
  show (I.comap U.ι).ideal W = ((idealDef_246 K m S).comap c.map).ideal W
  rw [I.schemes_curves_eq_of_ideal_lem_278 U.ι ⟨U, hU⟩ W h_step_hyp_40694,
    (idealDef_246 K m S).schemes_curves_eq_of_ideal_lem_278 c.map
      ⟨⊤, isAffineOpen_top (schemeDef_144 K m)⟩ W h_step_hyp_58006,
    h, h_step_hyp_46074, Ideal.map_span, Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact schemes_curves_eq_of_scheme_lem_374 c h_step_hyp_40694 h_step_hyp_58006 j

theorem schemes_curves_prop_of_ideal_lem_378 (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData) (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    (h_step_hyp_17138 : IsIdealPropPred22 p H N Z) :
    SchemesCurvesBaseNs2 p (Z.subschemeι ≫ H.subschemeι).ker N := by
  refine schemes_curves_prop_of_ideal_supp_lem_106 ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, convexMeasureDef_462, S, h1, h2, h3, h4, h5⟩ := h_step_hyp_17138 x hx
  refine ⟨U, hxU, n, c, convexMeasureDef_462, insert j₀ S, ?_, h2, h3, ?_⟩
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    exact h4 i j hi hj t hti matrix_linear_eq_lem_4026
  · exact schemes_curves_eq_of_ideal_scheme_lem_210 c hU _ (insert j₀ S)
      (schemes_curves_prop_of_ideal_lem_380 p H Z hU c j₀ S h1 h5)

private theorem schemes_curves_ne_of_ideal_supp_lem_2 {Y : Scheme.{u}} (I : Y.IdealSheafData) {V : Y.Opens}
    (hV : IsAffineOpen V) {x : Y} (hxV : x ∈ V) (hx : x ∈ I.support) :
    I.ideal ⟨V, hV⟩ ≠ ⊤ := by
  obtain ⟨y, hy⟩ : ∃ y : I.subscheme, I.subschemeι.base y = x := by
    have hxs : x ∈ (I.support : Set Y) := hx
    have hxr : x ∈ Set.range I.subschemeι.base := by simpa using hxs
    exact hxr
  have hyV : y ∈ I.subschemeι ⁻¹ᵁ V := by
    show I.subschemeι.base y ∈ V
    rw [hy]
    exact hxV
  have hnt : Nontrivial Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V) :=
    RingHom.domain_nontrivial (I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ V) y hyV).hom
  intro htop
  have det_exists_lem_30 : RingHom.ker (I.subschemeι.app V).hom = I.ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.ker_subschemeι_app I ⟨V, hV⟩
  have h_mem_hyp_2744 : (1 : Γ(Y, V)) ∈ RingHom.ker (I.subschemeι.app V).hom := by
    rw [det_exists_lem_30, htop]
    exact Submodule.mem_top
  have witt_subspace_eq_zero_lem_174 : (1 : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V)) = 0 := by
    have h' := RingHom.mem_ker.mp h_mem_hyp_2744
    rwa [map_one] at h'
  exact one_ne_zero witt_subspace_eq_zero_lem_174

private theorem schemes_curves_eq_of_ideal_scheme_lem_964 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : idealSchemeIdealDef_4 I V = ⊤) :
    I.ideal ⟨V, hV⟩ = ⊤ := by
  have h_step_hyp_28078 : IsAffine V.toScheme := hV
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have key := I.schemes_curves_eq_of_ideal_lem_278 V.ι ⟨V, hV⟩ ⟨⊤, isAffineOpen_top V.toScheme⟩ htop
  rw [schemes_curves_eq_of_scheme_lem_296 V htop] at key
  have h' : I.comap V.ι = ⊤ := h
  rw [h'] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  rw [Ideal.eq_top_iff_one]
  have matrix_linear_le_lem_796 : (1 : Γ(V.toScheme, ⊤)) ∈ Ideal.map V.topIso.inv.hom (I.ideal ⟨V, hV⟩) := by
    rw [← key]
    exact Submodule.mem_top
  have hsurj : Function.Surjective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  have hinj : Function.Injective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  obtain ⟨a, haI, matrix_eq_lem_2288⟩ :=
    (Ideal.mem_map_iff_of_surjective _ hsurj).mp matrix_linear_le_lem_796
  have polynomial_rings_lt_lem_106 : a = 1 := hinj (by rw [matrix_eq_lem_2288, map_one])
  exact polynomial_rings_lt_lem_106 ▸ haI

private theorem schemes_curves_eq_of_ideal_scheme_lem_806 {Y : Scheme.{u}} (I : Y.IdealSheafData) {U V : Y.Opens}
    (hVU : V ≤ U) (h : idealSchemeIdealDef_4 I U = ⊤) : idealSchemeIdealDef_4 I V = ⊤ := by
  have e1 : I.comap V.ι = (I.comap U.ι).comap (Y.homOfLE hVU) := by
    rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
  have h' : I.comap U.ι = ⊤ := h
  show I.comap V.ι = ⊤
  rw [e1, h']
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_618 {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U V : X₁.Opens} (hVU : V ≤ U) {m : ℕ}
    (c : SchemesCurvesNs632 q U m) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : idealSchemeIdealDef_4 I U = c.mvpolyPolyIdealDef_54 S) :
    idealSchemeIdealDef_4 I V = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 S := by
  have h' : I.comap U.ι = (idealDef_246 K m S).comap c.map := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_962, h, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.matrix_linear_eq_of_submodule_matrix_lem,
    Scheme.IdealSheafData.comap_comp, ← h', ← Scheme.IdealSheafData.comap_comp,
    Scheme.homOfLE_ι]

private theorem mvpoly_poly_ideal_mem_lem_60 {σ : Type u} {K : Type u} [Field K]
    {j s : σ} (hjs : j ≠ s) (r : MvPolynomial σ K)
    (hr : MvPolynomial.X s * r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) :
    r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := by
  classical
  obtain ⟨ψ, h_step_hyp_14316, h_step_hyp_5668, h_step_hyp_25564⟩ : ∃ ψ : MvPolynomial σ K →+* MvPolynomial σ K,
      (∀ a : K, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        ψ (MvPolynomial.X j) = 0 ∧
        ∀ i : σ, i ≠ j → ψ (MvPolynomial.X i) = MvPolynomial.X i := by
    refine ⟨MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial σ K)
        (fun i : σ => if i = j then (0 : MvPolynomial σ K) else MvPolynomial.X i), ?_, ?_, ?_⟩
    · intro a
      simp
    · simp
    · intro i hi
      simp [hi]
  have h_mvpoly_poly_hyp_18 : (MvPolynomial.X j : MvPolynomial σ K)
      ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := Ideal.mem_span_singleton_self _
  have key : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})).comp ψ
      = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, h_step_hyp_14316]
    · intro i
      rw [RingHom.comp_apply]
      by_cases h : i = j
      · subst h
        rw [h_step_hyp_5668, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr h_mvpoly_poly_hyp_18).symm
      · rw [h_step_hyp_25564 i h]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
  have h0 : ψ (MvPolynomial.X s * r) = 0 := by
    rw [ht, map_mul, h_step_hyp_5668, zero_mul]
  rw [map_mul, h_step_hyp_25564 s (Ne.symm hjs)] at h0
  have hXs : (MvPolynomial.X s : MvPolynomial σ K) ≠ 0 := MvPolynomial.X_ne_zero _
  have h_step_hyp_11716 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hXs
    · exact h
  have h3 := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, h_step_hyp_11716, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm

private theorem schemes_curves_eq_of_mvpoly_poly_lem_44 {σ : Type u} {K : Type u} [Field K] {j s : σ} (hjs : j ≠ s)
    (a b : MvPolynomial σ K ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (mvpoly_poly_ideal_mem_lem_60 hjs (a' - b') h)

private theorem ideal_mem_lem_210 {CoreArithmeticInjNs2 A : Type u} [CommRing CoreArithmeticInjNs2] [CommRing A]
    {f : CoreArithmeticInjNs2 →+* A} (hf : f.Etale) (I : Ideal CoreArithmeticInjNs2) (w : CoreArithmeticInjNs2)
    (hw : ∀ a b : CoreArithmeticInjNs2 ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    ideal_prop_lem_28 hf I
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let h_step_hyp_23684 : Algebra (CoreArithmeticInjNs2 ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have h_step_hyp_21506 : Algebra.Etale (CoreArithmeticInjNs2 ⧸ I) (A ⧸ Ideal.map f I) := hg
  have h_step_hyp_16330 : Module.Flat (CoreArithmeticInjNs2 ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hreg : IsSMulRegular (CoreArithmeticInjNs2 ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have h_step_hyp_48888 : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hreg.of_flat
  have supp_deg_mem_lem : (Ideal.Quotient.mk I) w • (Ideal.Quotient.mk (Ideal.map f I)) x
      = (Ideal.Quotient.mk I) w • (0 : A ⧸ Ideal.map f I) := by
    rw [smul_zero]
    exact hy
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h_step_hyp_48888 supp_deg_mem_lem)

private theorem ideal_eq_of_scheme_lem_76 {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {V : X₁.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : SchemesCurvesNs632 q V m) {j s : Fin m} (hjs : j ≠ s)
    (hmem : c.artinGaloisDef_50 s ∈ Ideal.span {c.artinGaloisDef_50 j}) :
    Ideal.span {c.artinGaloisDef_50 j} = (⊤ : Ideal Γ(X₁, V)) := by
  classical
  have h_ideal_hyp_124 : Ideal.map c.idealDef_158
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
      = Ideal.span {c.artinGaloisDef_50 j} := by
    rw [Ideal.map_span, Set.image_singleton, c.mvpoly_poly_eq_lem_468]
  have h_step_hyp_53842 : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) K ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => schemes_curves_eq_of_mvpoly_poly_lem_44 h_step_hyp_53842 a b h
  have hx' : c.idealDef_158 (MvPolynomial.X (ULift.up s)) * 1
      ∈ Ideal.map c.idealDef_158
        (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}) := by
    rw [h_ideal_hyp_124, c.mvpoly_poly_eq_lem_468, mul_one]
    exact hmem
  have hfin := ideal_mem_lem_210 (c.schemes_curves_prop_lem_92 hV)
    (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
    (MvPolynomial.X (ULift.up s)) hu 1 hx'
  rw [h_ideal_hyp_124] at hfin
  exact (Ideal.eq_top_iff_one _).mpr hfin

theorem schemes_curves_prop_of_ideal_lem_216 [CharZero k] (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : SchemesCurvesNs108 p (H :: N))
    (h_ne_hyp_400 : SchemesCurvesBaseNs2 (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι))
    (h_step_hyp_17138 : IsIdealPropPred22 p H N Z) :
    SchemesCurvesBaseNs2 p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  classical
  refine schemes_curves_prop_of_ideal_supp_lem_106 ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, convexMeasureDef_462, S, h1, h2, h3, h4, h5⟩ := h_step_hyp_17138 x hx
  obtain ⟨-, h_le_hyp_1950⟩ := (schemes_curves_prop_of_ideal_scheme_lem_582 p (H :: N)).mp hN
  have h_step_hyp_6078 : ∀ i : ℕ, i < N.length → convexMeasureDef_462 i ≠ some j₀ := by
    intro i hi h_step_hyp_50166
    obtain ⟨U', h_eq_hyp_1782, m', c', a', h_inj_hyp_128, h_mem_hyp_3240, h_step_hyp_56400⟩ := (h_le_hyp_1950 x).convex_measure_exists_lem_112
    obtain ⟨V, h_step_hyp_15584, hxV, h_step_hyp_33630⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens
        (show x ∈ U ⊓ U' from ⟨hxU, h_eq_hyp_1782⟩)
    have hV : IsAffineOpen V := h_step_hyp_15584
    have hVU : V ≤ U := le_trans h_step_hyp_33630 inf_le_left
    have hVU' : V ≤ U' := le_trans h_step_hyp_33630 inf_le_right
    have h_step_hyp_54528 : idealSchemeIdealDef_4 (N[i]'hi) U = idealSchemeIdealDef_4 H U := by
      rw [h3 i hi j₀ h_step_hyp_50166, h1]
    have h_step_hyp_9612 : idealSchemeIdealDef_4 (N[i]'hi) V = idealSchemeIdealDef_4 H V :=
      schemes_curves_eq_of_ideal_scheme_lem_942 hVU h_step_hyp_54528
    have h_ne_zero_hyp_120 : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨V, hV⟩ ≠ ⊤ :=
      schemes_curves_ne_of_ideal_supp_lem_2 _ hV hxV hx
    have h_eq_hyp_2370 : H.ideal ⟨V, hV⟩ ≠ ⊤ := by
      intro htop
      have hle := schemes_curves_le_of_ideal_lem_102 H Z ⟨V, hV⟩
      rw [htop] at hle
      exact h_ne_zero_hyp_120 (top_le_iff.mp hle)
    have hlen0 : 0 < (H :: N).length := by simp
    have h_lt_hyp_1954 : i + 1 < (H :: N).length := by simpa using hi
    cases complex_analytic_eq_lem_858 : a' 0 with
    | none =>
      have h_step_hyp_55760 : idealSchemeIdealDef_4 H U' = ⊤ := by simpa using h_mem_hyp_3240 0 hlen0 complex_analytic_eq_lem_858
      exact h_eq_hyp_2370 (schemes_curves_eq_of_ideal_scheme_lem_964 H hV
        (schemes_curves_eq_of_ideal_scheme_lem_806 H hVU' h_step_hyp_55760))
    | some t₀ =>
      cases h_step_hyp_55864 : a' (i + 1) with
      | none =>
        have h_tendsto_hyp_50 : idealSchemeIdealDef_4 (N[i]'hi) U' = ⊤ := by
          simpa using h_mem_hyp_3240 (i + 1) h_lt_hyp_1954 h_step_hyp_55864
        have h_step_hyp_13262 : idealSchemeIdealDef_4 (N[i]'hi) V = ⊤ := schemes_curves_eq_of_ideal_scheme_lem_806 _ hVU' h_tendsto_hyp_50
        rw [h_step_hyp_9612] at h_step_hyp_13262
        exact h_eq_hyp_2370 (schemes_curves_eq_of_ideal_scheme_lem_964 H hV h_step_hyp_13262)
      | some t₁ =>
        have coeff_ne_zero_of_val_lem : t₀ ≠ t₁ := by
          intro h_step_hyp_8640
          have h_step_hyp_49946 := h_inj_hyp_128 0 hlen0 (i + 1) h_lt_hyp_1954 t₀ complex_analytic_eq_lem_858 (by rw [h_step_hyp_55864, h_step_hyp_8640])
          exact absurd h_step_hyp_49946 (by omega)
        have h_step_hyp_16268 : idealSchemeIdealDef_4 H U' = c'.mvpolyPolyIdealDef_54 {t₀} := by
          simpa using h_step_hyp_56400 0 hlen0 t₀ complex_analytic_eq_lem_858
        have h_step_hyp_21642 : idealSchemeIdealDef_4 (N[i]'hi) U' = c'.mvpolyPolyIdealDef_54 {t₁} := by
          simpa using h_step_hyp_56400 (i + 1) h_lt_hyp_1954 t₁ h_step_hyp_55864
        have h_step_hyp_7752 : idealSchemeIdealDef_4 H V = (c'.core_arithmetic_prop_of_inj_lem hVU').mvpolyPolyIdealDef_54 {t₀} :=
          schemes_curves_eq_of_ideal_scheme_lem_618 hVU' c' H {t₀} h_step_hyp_16268
        have h_step_hyp_12038 : idealSchemeIdealDef_4 H V = (c'.core_arithmetic_prop_of_inj_lem hVU').mvpolyPolyIdealDef_54 {t₁} := by
          rw [← h_step_hyp_9612]
          exact schemes_curves_eq_of_ideal_scheme_lem_618 hVU' c' (N[i]'hi) {t₁} h_step_hyp_21642
        have hA : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.core_arithmetic_prop_of_inj_lem hVU').artinGaloisDef_50 t₀} := by
          simpa using (c'.core_arithmetic_prop_of_inj_lem hVU').ideal_eq_lem_158 hV H {t₀} h_step_hyp_7752
        have hB : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.core_arithmetic_prop_of_inj_lem hVU').artinGaloisDef_50 t₁} := by
          simpa using (c'.core_arithmetic_prop_of_inj_lem hVU').ideal_eq_lem_158 hV H {t₁} h_step_hyp_12038
        have hmem : (c'.core_arithmetic_prop_of_inj_lem hVU').artinGaloisDef_50 t₁
            ∈ Ideal.span {(c'.core_arithmetic_prop_of_inj_lem hVU').artinGaloisDef_50 t₀} := by
          rw [← hA, hB]
          exact Ideal.mem_span_singleton_self _
        exact h_eq_hyp_2370 (hA.trans (ideal_eq_of_scheme_lem_76 hV (c'.core_arithmetic_prop_of_inj_lem hVU') coeff_ne_zero_of_val_lem hmem))
  obtain ⟨a, ha0, convex_measure_prop_lem_1812⟩ : ∃ a : ℕ → Option (Fin n), a 0 = some j₀ ∧ ∀ i, a (i + 1) = convexMeasureDef_462 i :=
    ⟨fun i => if i = 0 then some j₀ else convexMeasureDef_462 (i - 1), if_pos rfl, fun i => by
      show (if i + 1 = 0 then some j₀ else convexMeasureDef_462 (i + 1 - 1)) = convexMeasureDef_462 i
      rw [if_neg (by omega : ¬ (i + 1 = 0)), Nat.add_sub_cancel]⟩
  refine ⟨U, hxU, n, c, a, insert j₀ S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have heq : j₀ = t := by
          rw [ha0] at hti
          exact Option.some.inj hti
        rw [convex_measure_prop_lem_1812 j'] at matrix_linear_eq_lem_4026
        rw [← heq] at matrix_linear_eq_lem_4026
        exact absurd matrix_linear_eq_lem_4026 (h_step_hyp_6078 j' (by simpa using hj))
    | succ i' =>
      cases j with
      | zero =>
        have heq : j₀ = t := by
          rw [ha0] at matrix_linear_eq_lem_4026
          exact Option.some.inj matrix_linear_eq_lem_4026
        rw [convex_measure_prop_lem_1812 i'] at hti
        rw [← heq] at hti
        exact absurd hti (h_step_hyp_6078 i' (by simpa using hi))
      | succ j' =>
        rw [convex_measure_prop_lem_1812 i'] at hti
        rw [convex_measure_prop_lem_1812 j'] at matrix_linear_eq_lem_4026
        have hij := h4 i' j' (by simpa using hi) (by simpa using hj) t hti matrix_linear_eq_lem_4026
        omega
  · intro i hi hn
    cases i with
    | zero =>
      rw [ha0] at hn
      exact absurd hn (by simp)
    | succ i' =>
      rw [convex_measure_prop_lem_1812 i'] at hn
      have hi' : i' < N.length := by simpa using hi
      simpa using h2 i' hi' hn
  · intro i hi t ht
    cases i with
    | zero =>
      have heq : j₀ = t := by
        rw [ha0] at ht
        exact Option.some.inj ht
      rw [← heq]
      simpa using h1
    | succ i' =>
      rw [convex_measure_prop_lem_1812 i'] at ht
      have hi' : i' < N.length := by simpa using hi
      simpa using h3 i' hi' t ht
  · exact schemes_curves_eq_of_ideal_scheme_lem_210 c hU _ (insert j₀ S)
      (schemes_curves_prop_of_ideal_lem_380 p H Z hU c j₀ S h1 h5)

end h_step_hyp_17092

end SchemesCurvesNs936
