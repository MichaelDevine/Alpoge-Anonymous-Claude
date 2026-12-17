import Mathlib
import Reductions.MvPolynomial.MvpolyFinrankSubmoduleInjective
import Reductions.Scheme.SchemeMvpolyIdealIff
import Reductions.MvPolynomial.MvpolyIdealLocalRing
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Submodule.FinrankSubmoduleLinIndepLe

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

private theorem aux_le_lem_9817 {a : ℕ∞} (h : ¬ ((2 : ℕ) : ℕ∞) ≤ a) : a ≤ 1 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact absurd le_top h
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have hm : ¬ (2 ≤ m) := fun hh => h (by exact_mod_cast hh)
    have hm1 : m ≤ 1 := by omega
    exact_mod_cast hm1

theorem local_ring_lem_10 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : AuxNs4495 p V n) (j : Fin n) (y : X) (hy : y ∈ V)
    (hmem : c.aux_sym_271 j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal) :
    (X.presheaf.germ V y hy).hom (c.aux_sym_271 j) ∉
      IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
  classical
  let h_step_2701 : Algebra (mvpolyDef_194 k n) Γ(X, V) := c.algebra
  have h_step_19020 : Algebra.Etale (mvpolyDef_194 k n) Γ(X, V) :=
    AuxNs4495.mvpoly_lem_101 c hV
  let h_step_33530 : Algebra Γ(X, V) (X.presheaf.stalk y) :=
    (X.presheaf.germ V y hy).hom.toAlgebra
  have hloc : IsLocalization (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (X.presheaf.stalk y) := hV.isLocalization_stalk ⟨y, hy⟩
  have hreg : IsRegularLocalRing (X.presheaf.stalk y) :=
    of_ideal_localization_lem_4 k n Γ(X, V)
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y)
  have h_step_40667 : ∀ i : Fin n, mvpolyAlgHomDef_22 k n Γ(X, V) i = c.aux_sym_271 i := fun i =>
    AuxNs4495.mvpoly_eq_lem_43 c i
  have aux_sym_5952 : ∀ i ∈ ({j} : Finset (Fin n)),
      mvpolyAlgHomDef_22 k n Γ(X, V) i ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, h_step_40667 j]
    exact hmem
  have h_step_46070 : ∀ i ∈ ({j} : Finset (Fin n)),
      algebraMap Γ(X, V) (X.presheaf.stalk y) (mvpolyAlgHomDef_22 k n Γ(X, V) i)
        ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, h_step_40667 j]
    exact (local_ring_iff_of_scheme_lem hV y hy (c.aux_sym_271 j)).mpr hmem
  have hli := lin_indep_local_ring_mem_of_ideal_lem k n Γ(X, V)
    (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y) ({j} : Finset (Fin n)) aux_sym_5952 h_step_46070
  have hnot := IsRegularLocalRing.local_ring_of_lin_indep_lem
    (fun i : {x : Fin n // x ∈ ({j} : Finset (Fin n))} =>
      algebraMap Γ(X, V) (X.presheaf.stalk y) (mvpolyAlgHomDef_22 k n Γ(X, V) (i : Fin n)))
    (fun i => h_step_46070 (i : Fin n) i.2) hli ⟨j, Finset.mem_singleton_self j⟩
  intro hcon
  have h2 : algebraMap Γ(X, V) (X.presheaf.stalk y) (mvpolyAlgHomDef_22 k n Γ(X, V) j)
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
    rw [h_step_40667 j]
    exact hcon
  exact hnot h2

private theorem le_of_sheaf_finset_lem {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : AuxNs4495 p V n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∈ S) (D : X.IdealSheafData)
    (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 S) (y : X) (hy : y ∈ V) :
    aux_sym_9990 D y ≤ 1 := by
  classical
  by_cases aux_sym_3988 : y ∈ D.support
  · have h_step_41252 : (X.presheaf.germ V y hy).hom (c.aux_sym_271 j) ∈ sheafIdealDef D y := by
      refine mem_of_sheaf_lem_7 D y ⟨V, hV⟩ hy ?_
      rw [AuxNs4495.ideal_eq_of_sheaf_finset_lem c hV D S hD]
      exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
    have hmax : sheafIdealDef D y ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk y) :=
      (local_ring_iff_of_sheaf_lem D y).mp aux_sym_3988
    have hmem : c.aux_sym_271 j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
      (local_ring_iff_of_scheme_lem hV y hy (c.aux_sym_271 j)).mp (hmax h_step_41252)
    refine aux_le_lem_9817 ?_
    intro h2
    rw [local_ring_iff_of_sheaf_lem_2] at h2
    exact local_ring_lem_10 p hV c j y hy hmem (h2 h_step_41252)
  · rw [(iff_of_sheaf_lem_6 D y).mpr aux_sym_3988]
    exact zero_le_one

theorem le_of_sheaf_lem_5 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : AuxNs4495 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 {j}) (y : X) (hy : y ∈ V) :
    aux_sym_9990 D y ≤ 1 :=
  le_of_sheaf_finset_lem p hV c {j} j (Finset.mem_singleton_self j) D hD y hy

theorem eq_of_sheaf_lem_38 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : AuxNs4495 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 {j}) (y : X) (hy : y ∈ V) (aux_sym_3988 : y ∈ D.support) :
    aux_sym_9990 D y = 1 :=
  le_antisymm (le_of_sheaf_finset_lem p hV c {j} j (Finset.mem_singleton_self j) D hD y hy)
    ((iff_of_sheaf_lem_11 D y).mpr aux_sym_3988)

theorem le_of_sheaf_finset_lem_2 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : AuxNs4495 p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 S)
    (y : X) (hy : y ∈ V) :
    aux_sym_9990 D y ≤ 1 :=
  le_of_sheaf_finset_lem p hV c S j hj D hD y hy

theorem eq_of_sheaf_finset_lem_2 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : AuxNs4495 p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 S)
    (y : X) (hy : y ∈ V) (aux_sym_3988 : y ∈ D.support) :
    aux_sym_9990 D y = 1 :=
  le_antisymm (le_of_sheaf_finset_lem p hV c S j hj D hD y hy)
    ((iff_of_sheaf_lem_11 D y).mpr aux_sym_3988)

end AuxNs6572
