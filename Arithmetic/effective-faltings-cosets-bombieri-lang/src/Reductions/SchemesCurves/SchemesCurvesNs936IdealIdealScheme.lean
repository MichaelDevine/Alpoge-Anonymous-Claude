import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart62
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.MatrixLinear.SchemesCurvesNs936SubmoduleIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

private noncomputable def idealIdealSchemeDef_30 {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData) :
    Y.IdealSheafData where
  ideal U := ⨆ i, (J i).ideal U
  map_ideal_basicOpen := by
    intro U f
    simp only [Ideal.map_iSup]
    exact iSup_congr fun i => (J i).map_ideal_basicOpen U f

private theorem schemes_curves_eq_of_ideal_scheme_lem_970 {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (idealIdealSchemeDef_30 J).ideal U = ⨆ i, (J i).ideal U := rfl

private theorem schemes_curves_le_of_ideal_scheme_lem_52 {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (⨆ i, J i).ideal U ≤ ⨆ i, (J i).ideal U := by
  have h : (⨆ i, J i) ≤ idealIdealSchemeDef_30 J := by
    refine iSup_le fun i => Scheme.IdealSheafData.le_def.mpr fun V => ?_
    rw [schemes_curves_eq_of_ideal_scheme_lem_970 J V]
    exact le_iSup (fun i' => (J i').ideal V) i
  have h2 := Scheme.IdealSheafData.le_def.mp h U
  rwa [schemes_curves_eq_of_ideal_scheme_lem_970 J U] at h2

private theorem schemes_curves_le_of_ideal_scheme_lem_34 {Y : Scheme.{u}} (F : Y.IdealSheafData)
    {A B : Y.IdealSheafData} (h : A ≤ B) : F * A ≤ F * B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  have e1 : (F * A).ideal U = F.ideal U * A.ideal U := rfl
  have e2 : (F * B).ideal U = F.ideal U * B.ideal U := rfl
  rw [e1, e2]
  exact Ideal.mul_mono le_rfl (Scheme.IdealSheafData.le_def.mp h U)

theorem schemes_curves_le_of_ideal_scheme_lem_158 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    idealIdealSchemeDef_8 k p P (⨆ i, J i) ≤ ⨆ i, idealIdealSchemeDef_8 k p P (J i) := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine le_trans (@ideal_mono_le_lem_2 k _ _ _ (schemesCurvesDef_540 k p U.1) (P.ideal U) _ _
    (schemes_curves_le_of_ideal_scheme_lem_52 J U)) ?_
  refine le_trans (@matrix_linear_le_of_ideal_lem_22 k _ _ _ (schemesCurvesDef_540 k p U.1) ι (P.ideal U)
    (fun i => (J i).ideal U)) ?_
  exact iSup_le fun i =>
    Scheme.IdealSheafData.le_def.mp (le_iSup (fun i' => idealIdealSchemeDef_8 k p P (J i')) i) U

theorem schemes_curves_le_of_ideal_scheme_lem_110 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r : ℕ)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    idealAbsDef_16 k p P r (⨆ i, J i) ≤ ⨆ i, idealAbsDef_16 k p P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      have h1 : idealAbsDef_16 k p P (r + 1) (⨆ i, J i)
          ≤ ⨆ i, idealIdealSchemeDef_8 k p P (idealAbsDef_16 k p P r (J i)) := by
        rw [schemes_curves_eq_of_ideal_scheme_lem_178]
        exact le_trans (mono_prop_of_ideal_scheme_lem k p P ih)
          (schemes_curves_le_of_ideal_scheme_lem_158 k p P
            (fun i => idealAbsDef_16 k p P r (J i)))
      refine h1.trans (iSup_le fun i => le_iSup_of_le i ?_)
      exact le_of_eq (schemes_curves_eq_of_ideal_scheme_lem_178 k p P r (J i)).symm

theorem schemes_curves_le_of_ideal_scheme_lem_108 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r n : ℕ)
    (J : ℕ → Y.IdealSheafData) :
    idealAbsDef_16 k p P r (⨆ l, ⨆ _ : l ≤ n, J l) ≤
      ⨆ l, ⨆ _ : l ≤ n, idealAbsDef_16 k p P r (J l) := by
  refine le_trans (schemes_curves_le_of_ideal_scheme_lem_110 k p P r
    (fun l => ⨆ _ : l ≤ n, J l)) ?_
  refine iSup_le fun l => ?_
  refine le_trans (schemes_curves_le_of_ideal_scheme_lem_110 k p P r (fun _ : l ≤ n => J l)) ?_
  exact iSup_le fun h => le_iSup_of_le l (le_iSup_of_le h le_rfl)

theorem schemes_curves_prop_of_ideal_scheme_lem_408
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z (H :: E)) (h_mem_hyp_2262 : H ≤ Z) (hπ : SchemesCurvesNs742 π Z)
    (m : ℕ) (K : ℕ → X.IdealSheafData) (hK : ∀ l ≤ m, K l ≤ Z ^ (m - l))
    (hest : ∀ n < m,
      idealAbsDef_28 k p n (K 0) ≤
        ⨆ l, ⨆ _ : l ≤ n, idealAbsDef_16 k p H (n - l) (K l))
    (K' : ℕ → X₁.IdealSheafData)
    (hK' : ∀ l ≤ m, idealIdealSchemeDef_24 π Z ^ (m - l) * K' l = (K l).comap π)
    (n : ℕ) (hn : n < m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
    idealAbsDef_28 k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - l) (K' l) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
  show idealAbsDef_28 k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - l) (K' l)
  have h_step_hyp_53988 : SchemesCurvesNs714 (idealIdealSchemeDef_24 π Z) := hπ.1
  have hK0 : K 0 ≤ Z ^ m := by simpa using hK 0 (Nat.zero_le m)
  have hA : ∀ l : ℕ, idealAbsDef_28 k p l (K 0) ≤ Z ^ (m - l) := fun l =>
    schemes_curves_le_of_ideal_scheme_lem_170 k p Z (K 0) (H :: E) h_step_hyp_59650 m hK0 l
  obtain ⟨L, h_step_hyp_32938⟩ : ∃ L : ℕ → X₁.IdealSheafData, ∀ l : ℕ,
      idealIdealSchemeDef_24 π Z ^ (m - l) * L l = (idealAbsDef_28 k p l (K 0)).comap π :=
    ⟨fun l => idealIdealDef_22 π Z (idealAbsDef_28 k p l (K 0)) (m - l) hπ (hA l),
      fun l => schemes_curves_eq_of_ideal_lem_138 π Z (idealAbsDef_28 k p l (K 0)) (m - l) hπ (hA l)⟩
  have h_le_hyp_4022 : L 0 = K' 0 := by
    refine SchemesCurvesNs714.schemes_curves_eq_of_ideal_lem_188 (h_step_hyp_53988.pow (m - 0)) ?_
    rw [h_step_hyp_32938 0, hK' 0 (Nat.zero_le m), schemes_curves_eq_of_ideal_scheme_lem_36]
  have core_arithmetic_exists_lem_630 : ∀ l, l ≤ n → L l ≤
      ⨆ j, ⨆ _ : j ≤ l,
        idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (l - j) (K' j) := by
    intro l hl
    have hlm : l < m := lt_of_le_of_lt hl hn
    have key : ∀ j, j ≤ l → (idealAbsDef_16 k p H (l - j) (K j)).comap π ≤
        idealIdealSchemeDef_24 π Z ^ (m - l) *
          idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (l - j) (K' j) := by
      intro j hj
      have hjm : j ≤ m := by omega
      have ha : l - j ≤ m - j := by omega
      have h3 := schemes_curves_prop_of_ideal_scheme_lem_266 k p π Z H E h_step_hyp_59650 h_mem_hyp_2262 hπ
        (K j) (m - j) (hK j hjm) (l - j) ha
      have h4 : K' j = idealIdealDef_22 π Z (K j) (m - j) hπ (hK j hjm) :=
        schemes_curves_eq_of_ideal_lem_38 π Z (K j) (m - j) hπ (hK j hjm) (K' j) (hK' j hjm)
      have h_eq_hyp_3802 : m - j - (l - j) = m - l := by omega
      rw [h4, ← h_eq_hyp_3802]
      exact h3
    refine SchemesCurvesNs714.schemes_curves_le_of_ideal_lem_114 (h_step_hyp_53988.pow (m - l)) ?_
    rw [h_step_hyp_32938 l]
    refine le_trans (Scheme.IdealSheafData.comap_mono π (hest l hlm)) ?_
    refine le_trans (le_of_eq (schemes_curves_le_of_ideal_scheme_lem_66 π l
      (fun j => idealAbsDef_16 k p H (l - j) (K j)))) ?_
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact le_trans (key j hj) (schemes_curves_le_of_ideal_scheme_lem_34 _
      (le_iSup_of_le j (le_iSup_of_le hj le_rfl)))
  have h_eq_hyp_1326 := schemes_curves_prop_of_ideal_scheme_lem_14
    k p π Z H E h_step_hyp_59650 h_mem_hyp_2262 hπ (K 0) m L (fun l _ => h_step_hyp_32938 l) n hn.le
  rw [h_le_hyp_4022] at h_eq_hyp_1326
  refine le_trans h_eq_hyp_1326 (iSup_le fun l => iSup_le fun hl => ?_)
  refine le_trans (mono_prop_of_ideal_scheme_lem_2 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (n - l)
    (core_arithmetic_exists_lem_630 l hl)) ?_
  refine le_trans (schemes_curves_le_of_ideal_scheme_lem_108 k (π ≫ p) (idealIdealSchemeDef_4 π Z H)
    (n - l) l
    (fun j => idealAbsDef_16 k (π ≫ p) (idealIdealSchemeDef_4 π Z H) (l - j) (K' j))) ?_
  refine iSup_le fun j => iSup_le fun hj => ?_
  rw [← schemes_curves_eq_of_ideal_scheme_lem_934]
  have h_step_hyp_20368 : n - l + (l - j) = n - j := by omega
  rw [h_step_hyp_20368]
  exact le_iSup_of_le j (le_iSup_of_le (le_trans hj hl) le_rfl)

end SchemesCurvesNs936
