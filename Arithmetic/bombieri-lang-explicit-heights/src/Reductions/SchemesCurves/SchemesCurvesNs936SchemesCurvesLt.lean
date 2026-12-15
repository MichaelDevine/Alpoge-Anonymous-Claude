import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves536
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936Irred
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLtPart2
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

namespace SchemesCurvesNs362

theorem schemes_curves_lt_of_scheme_lem_18 (X : Scheme.{u}) (x : ↥X) (n : ℕ)
    (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x))
    (hfin : topologicalKrullDim ↥X ≠ ⊤) : n < schemeSchemeDef_8 X := by
  have hn' : ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := hn
  have hle : ((n : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X :=
    le_trans hn' (schemes_curves_le_of_scheme_lem_52 X x)
  rw [scheme_le_lem_16]
  by_cases hb : topologicalKrullDim ↥X = ⊥
  · rw [hb] at hle
    exact absurd (le_bot_iff.mp hle) WithBot.coe_ne_bot
  · obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [← he] at hle hfin ⊢
    have matrix_linear_eq_zero_lem_1192 : e ≠ ⊤ := by
      intro hcon
      apply hfin
      rw [hcon]
      simp
    lift e to ℕ using matrix_linear_eq_zero_lem_1192 with m
    rw [scheme_eq_lem_170]
    have hmm : ((m : ℕ∞)).toNat = m := by simp
    rw [hmm]
    have hnm : n ≤ m := by exact_mod_cast hle
    omega

theorem card_lt_lem_28 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J → J.card < schemeSchemeDef_8 T.scheme := by
  classical
  intro T hT J C hC
  have hC' : IsIrreducible C ∧ C ⊆ (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) ∧
      ∀ C' : Set ↥T.scheme, IsIrreducible C' → C ⊆ C' →
        C' ⊆ (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) → C' = C :=
    (supp_iff_of_ideal_scheme_lem_4 T.boundary J C).mp hC
  obtain ⟨hirr, hsub, -⟩ := hC'
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have h_mem_hyp_1918 : x ∈ (idealIdealDef_14 T.boundary J).support := hsub hxC
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [supp_iff_of_ideal_lem_14]
    intro htop
    rw [supp_iff_of_ideal_lem_14] at h_mem_hyp_1918
    have hle : T.boundary.get j ≤ idealIdealDef_14 T.boundary J := by
      rw [schemes_curves_mem_of_ideal_lem_32]
      exact le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) => T.boundary.get i) j hj
    have h1 := schemes_curves_le_of_ideal_lem_36 hle x
    rw [htop] at h1
    exact h_mem_hyp_1918 (top_le_iff.mp h1)
  obtain ⟨-, h_step_hyp_59650⟩ := (schemes_curves_prop_of_ideal_scheme_lem_582 T.schemesCurvesDef_52 T.boundary).mp hT.val_fld_1686
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := (h_step_hyp_59650 x).convex_measure_exists_lem_112
  obtain ⟨V, h_step_hyp_14024, hxV, hVU⟩ :=
    Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := h_step_hyp_14024
  have hex : ∀ j : Fin T.boundary.length, j ∈ J → ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    have coeff_ne_zero_of_val_lem : a (j : ℕ) ≠ none := by
      intro hj'
      have htop := hnone (j : ℕ) j.isLt hj'
      have hx' := hxj j hj
      rw [List.get_eq_getElem] at hx'
      exact Scheme.IdealSheafData.supp_prop_of_ideal_lem_6 _ htop hxU hx'
    exact Option.ne_none_iff_exists'.mp coeff_ne_zero_of_val_lem
  choose F h_step_hyp_40388 using hex
  have h_inj_hyp_232 : Function.Injective
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2) := by
    intro p q h
    have h1 : a (q.1 : ℕ) = some (F p.1 p.2) := by
      rw [h_step_hyp_40388 q.1 q.2]
      exact congrArg Option.some h.symm
    have h2 := hinj (p.1 : ℕ) p.1.isLt (q.1 : ℕ) q.1.isLt (F p.1 p.2) (h_step_hyp_40388 p.1 p.2) h1
    exact Subtype.ext (Fin.val_injective h2)
  have hcard : (J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)).card = J.card := by
    rw [Finset.card_image_of_injective _ h_inj_hyp_232, Finset.card_attach]
  have hmem : ∀ t ∈ J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2),
      (c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 t ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    intro t ht
    obtain ⟨p, -, matrix_linear_exists_lem_288⟩ := Finset.mem_image.mp ht
    have hat : a (p.1 : ℕ) = some t := by
      rw [h_step_hyp_40388 p.1 p.2]
      exact congrArg Option.some matrix_linear_exists_lem_288
    have hU' := hsome (p.1 : ℕ) p.1.isLt t hat
    have hV' := schemes_curves_eq_of_ideal_lem_314 hVU c _ {t} hU'
    have hx' := hxj p.1 p.2
    rw [List.get_eq_getElem] at hx'
    exact ideal_mem_of_supp_lem_6 hV
      (c.core_arithmetic_prop_of_inj_lem hVU) t _ hV' x hxV hx'
  have h_sum_hyp_116 := card_le_of_ideal_lem_2 hV (c.core_arithmetic_prop_of_inj_lem hVU) x hxV
    (J.attach.image (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)) hmem
  have hfin : topologicalKrullDim ↥T.scheme ≠ ⊤ := ne_of_lt hT.schemes_curves_lt_lem_116
  have hlt := schemes_curves_lt_of_scheme_lem_18 T.scheme x _ h_sum_hyp_116 hfin
  rwa [hcard] at hlt

theorem card_lt_lem_24 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (J : Finset (Fin T.boundary.length)) (matrix_eq_zero_lem_168 : (mvpoly_poly_ideal_eq_lem_2 T.boundary J).Nonempty) :
    J.card < schemeSchemeDef_8 T.scheme := by
  obtain ⟨C, hC⟩ := matrix_eq_zero_lem_168
  exact card_lt_lem_28 T hT J C hC

end SchemesCurvesNs362

end SchemesCurvesNs936
