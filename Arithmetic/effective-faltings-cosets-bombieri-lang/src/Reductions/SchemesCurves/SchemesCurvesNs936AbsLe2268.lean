import Mathlib
import Reductions.MatrixLinear.SchemesCurvesNs936Inj140
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffScheme
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyStruct218
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.MatrixLinear.IsRegularLocalRingIdealSubmoduleCard

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

private theorem abs_le_lem_2268 {a : ℕ∞} (h : ¬ ((2 : ℕ) : ℕ∞) ≤ a) : a ≤ 1 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact absurd le_top h
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have hm : ¬ (2 ≤ m) := fun hh => h (by exact_mod_cast hh)
    have hm1 : m ≤ 1 := by omega
    exact_mod_cast hm1

theorem ideal_prop_lem_48 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : SchemesCurvesNs632 p V n) (j : Fin n) (y : X) (hy : y ∈ V)
    (hmem : c.artinGaloisDef_50 j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal) :
    (X.presheaf.germ V y hy).hom (c.artinGaloisDef_50 j) ∉
      IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
  classical
  let h_step_hyp_3124 : Algebra (MvpolyPolyStruct218 k n) Γ(X, V) := c.algebra
  have h_step_hyp_21506 : Algebra.Etale (MvpolyPolyStruct218 k n) Γ(X, V) :=
    SchemesCurvesNs632.mvpoly_poly_prop_lem_136 c hV
  let h_step_hyp_37966 : Algebra Γ(X, V) (X.presheaf.stalk y) :=
    (X.presheaf.germ V y hy).hom.toAlgebra
  have hloc : IsLocalization (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (X.presheaf.stalk y) := hV.isLocalization_stalk ⟨y, hy⟩
  have hreg : IsRegularLocalRing (X.presheaf.stalk y) :=
    schemes_curves_prop_of_ideal_prime_lem_16 k n Γ(X, V)
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y)
  have h_step_hyp_46074 : ∀ i : Fin n, schemesCurvesDef_648 k n Γ(X, V) i = c.artinGaloisDef_50 i := fun i =>
    SchemesCurvesNs632.mvpoly_poly_eq_lem_468 c i
  have matrix_eq_zero_lem_168 : ∀ i ∈ ({j} : Finset (Fin n)),
      schemesCurvesDef_648 k n Γ(X, V) i ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, h_step_hyp_46074 j]
    exact hmem
  have h_mem_hyp_3576 : ∀ i ∈ ({j} : Finset (Fin n)),
      algebraMap Γ(X, V) (X.presheaf.stalk y) (schemesCurvesDef_648 k n Γ(X, V) i)
        ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, h_step_hyp_46074 j]
    exact (ideal_iff_of_scheme_lem_4 hV y hy (c.artinGaloisDef_50 j)).mpr hmem
  have hli := lin_indep_prop_of_ideal_prime_lem k n Γ(X, V)
    (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y) ({j} : Finset (Fin n)) matrix_eq_zero_lem_168 h_mem_hyp_3576
  have hnot := IsRegularLocalRing.ideal_prop_of_lin_indep_lem
    (fun i : {x : Fin n // x ∈ ({j} : Finset (Fin n))} =>
      algebraMap Γ(X, V) (X.presheaf.stalk y) (schemesCurvesDef_648 k n Γ(X, V) (i : Fin n)))
    (fun i => h_mem_hyp_3576 (i : Fin n) i.2) hli ⟨j, Finset.mem_singleton_self j⟩
  intro hcon
  have h2 : algebraMap Γ(X, V) (X.presheaf.stalk y) (schemesCurvesDef_648 k n Γ(X, V) j)
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
    rw [h_step_hyp_46074 j]
    exact hcon
  exact hnot h2

private theorem schemes_curves_le_of_ideal_lem_10 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : SchemesCurvesNs632 p V n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∈ S) (D : X.IdealSheafData)
    (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 S) (y : X) (hy : y ∈ V) :
    idealIdealDef_62 D y ≤ 1 := by
  classical
  by_cases core_arithmetic_eq_lem_9086 : y ∈ D.support
  · have h_step_hyp_46676 : (X.presheaf.germ V y hy).hom (c.artinGaloisDef_50 j) ∈ IsIdealPrimeAbsExistsPred4 D y := by
      refine schemes_curves_mem_of_ideal_lem_86 D y ⟨V, hV⟩ hy ?_
      rw [SchemesCurvesNs632.ideal_eq_lem_158 c hV D S hD]
      exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
    have hmax : IsIdealPrimeAbsExistsPred4 D y ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk y) :=
      (ideal_supp_iff_lem D y).mp core_arithmetic_eq_lem_9086
    have hmem : c.artinGaloisDef_50 j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
      (ideal_iff_of_scheme_lem_4 hV y hy (c.artinGaloisDef_50 j)).mp (hmax h_step_hyp_46676)
    refine abs_le_lem_2268 ?_
    intro h2
    rw [ideal_iff_lem_20] at h2
    exact ideal_prop_lem_48 p hV c j y hy hmem (h2 h_step_hyp_46676)
  · rw [(supp_iff_of_ideal_lem_4 D y).mpr core_arithmetic_eq_lem_9086]
    exact zero_le_one

theorem schemes_curves_le_of_ideal_lem_26 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : SchemesCurvesNs632 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {j}) (y : X) (hy : y ∈ V) :
    idealIdealDef_62 D y ≤ 1 :=
  schemes_curves_le_of_ideal_lem_10 p hV c {j} j (Finset.mem_singleton_self j) D hD y hy

theorem schemes_curves_eq_of_ideal_supp_lem_24 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : SchemesCurvesNs632 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {j}) (y : X) (hy : y ∈ V) (core_arithmetic_eq_lem_9086 : y ∈ D.support) :
    idealIdealDef_62 D y = 1 :=
  le_antisymm (schemes_curves_le_of_ideal_lem_10 p hV c {j} j (Finset.mem_singleton_self j) D hD y hy)
    ((supp_iff_of_ideal_lem_12 D y).mpr core_arithmetic_eq_lem_9086)

theorem schemes_curves_le_of_ideal_lem_62 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : SchemesCurvesNs632 p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 S)
    (y : X) (hy : y ∈ V) :
    idealIdealDef_62 D y ≤ 1 :=
  schemes_curves_le_of_ideal_lem_10 p hV c S j hj D hD y hy

theorem schemes_curves_eq_of_ideal_supp_lem_6 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : SchemesCurvesNs632 p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 S)
    (y : X) (hy : y ∈ V) (core_arithmetic_eq_lem_9086 : y ∈ D.support) :
    idealIdealDef_62 D y = 1 :=
  le_antisymm (schemes_curves_le_of_ideal_lem_10 p hV c S j hj D hD y hy)
    ((supp_iff_of_ideal_lem_12 D y).mpr core_arithmetic_eq_lem_9086)

end SchemesCurvesNs936
