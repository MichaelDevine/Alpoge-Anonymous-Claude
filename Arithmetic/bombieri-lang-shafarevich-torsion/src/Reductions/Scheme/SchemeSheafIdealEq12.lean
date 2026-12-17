import Mathlib
import Reductions.Scheme.SchemeSheafMvpolyEq8
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafListLe

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

private theorem eq_of_scheme_lem_297 {X : Scheme.{u}} (V : X.affineOpens)
    (q : PrimeSpectrum Γ(X, V.1)) :
    ∃ (y : ↥X) (hy : y ∈ V.1), V.2.primeIdealOf ⟨y, hy⟩ = q := by
  have hV : IsAffineOpen V.1 := V.2
  have hyV : hV.fromSpec.base q ∈ V.1 := by
    have hmem : hV.fromSpec.base q ∈ Set.range (hV.fromSpec.base) := Set.mem_range_self q
    rw [hV.range_fromSpec] at hmem
    exact hmem
  refine ⟨_, hyV, ?_⟩
  exact hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hyV⟩)

theorem eq_of_scheme_sheaf_lem_291 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (V : X.affineOpens) (h : ∀ y : ↥X, y ∈ V.1 → y ∉ Z.support) :
    Z.ideal V = ⊤ := by
  by_contra aux_sym_8036
  obtain ⟨m, hm, h_step_45809⟩ := Ideal.exists_le_maximal (Z.ideal V) aux_sym_8036
  have hmp : m.IsPrime := hm.isPrime
  obtain ⟨y, hyV, h_step_29398⟩ := eq_of_scheme_lem_297 V ⟨m, hmp⟩
  let _ : Algebra Γ(X, V.1) (X.presheaf.stalk y) :=
    (X.presheaf.germ V.1 y hyV).hom.toAlgebra
  have h_step_55128 := V.2.isLocalization_stalk (⟨y, hyV⟩ : V.1)
  rw [h_step_29398] at h_step_55128
  have hloc : IsLocalization m.primeCompl (X.presheaf.stalk y) := h_step_55128
  refine h _ hyV ?_
  rw [local_ring_iff_of_sheaf_lem, ideal_eq_of_sheaf_lem_2 Z y V hyV]
  refine le_trans (Ideal.map_mono h_step_45809) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ m f).mp hu hf

private theorem eq_of_scheme_sheaf_lem_101 {X : Scheme.{u}}
    (I : X.IdealSheafData) (y : ↥X) (hy : y ∉ I.support) :
    ∃ V : X.affineOpens, y ∈ V.1 ∧ I.ideal V = ⊤ := by
  obtain ⟨U, hyU, -⟩ :=
    Scheme.le_of_scheme_lem_33 (X := X) (x := y) (U := ⊤) trivial
  have hny := hy
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hyU,
    AlgebraicGeometry.Scheme.mem_zeroLocus_iff] at hny
  push Not at hny
  obtain ⟨s, hs, aux_sym_3988⟩ := hny
  refine ⟨X.affineBasicOpen s, aux_sym_3988, ?_⟩
  let _ : Algebra Γ(X, U.1) Γ(X, X.basicOpen s) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
  have hloc : IsLocalization.Away s Γ(X, X.basicOpen s) := U.2.isLocalization_basicOpen s
  have hunit : IsUnit (algebraMap Γ(X, U.1) Γ(X, X.basicOpen s) s) :=
    IsLocalization.map_units (M := Submonoid.powers s) Γ(X, X.basicOpen s)
      ⟨s, Submonoid.mem_powers s⟩
  have hmem : algebraMap Γ(X, U.1) Γ(X, X.basicOpen s) s ∈ I.ideal (X.affineBasicOpen s) := by
    rw [← I.map_ideal_basicOpen U s]
    exact Ideal.mem_map_of_mem _ hs
  exact Ideal.eq_top_of_isUnit_mem _ hmem hunit

theorem of_scheme_sheaf_lem_150 {X : Scheme.{u}}
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (h_step_26621 : ∀ x : ↥X, aux_sym_9990 I x ≤ (m : ℕ∞)) {x : ↥X} (hx : x ∈ Z.support) :
    x ∉ I₀.support := by
  intro hx0
  have aux_sym_5944 : sheafIdealDef Z x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (local_ring_iff_of_sheaf_lem Z x).mp hx
  have hI0 : sheafIdealDef I₀ x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (local_ring_iff_of_sheaf_lem I₀ x).mp hx0
  have h_step_29674 : sheafIdealDef I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ (m + 1) := by
    rw [hfac, eq_of_sheaf_lem_50, eq_of_sheaf_lem_35, pow_succ]
    exact Ideal.mul_mono (Ideal.pow_right_mono aux_sym_5944 m) hI0
  have h1 := (local_ring_iff_of_sheaf_lem_2 I x (m + 1)).mpr h_step_29674
  have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans h1 (h_step_26621 x)
  have h4 : m + 1 ≤ m := by exact_mod_cast h3
  omega

theorem of_scheme_sheaf_lem_263 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (h_step_26621 : ∀ x : ↥X, aux_sym_9990 I x ≤ (m : ℕ∞)) (h_step_43223 : AuxNs2537 k p I m) :
    AuxNs2537 k p I₀ m := by
  refine (iff_of_sheaf_lem k p I₀ m).mpr ?_
  intro i hi
  refine le_of_scheme_sheaf_lem_88 ?_
  intro y
  by_cases h_step_38787 : y ∈ Z.support
  · obtain ⟨V, hyV, hV⟩ := eq_of_scheme_sheaf_lem_101 I₀ y
      (of_scheme_sheaf_lem_150 Z I I₀ m hfac h_step_26621 h_step_38787)
    refine ⟨V, hyV, ?_⟩
    have htop : (I₀ ^ (m - i)).ideal V = ⊤ := by
      rw [Scheme.IdealSheafData.ideal_pow]
      show I₀.ideal V ^ (m - i) = ⊤
      rw [hV, ← Ideal.one_eq_top, one_pow]
    rw [htop]
    exact le_top
  · obtain ⟨V, hyV, hV⟩ := eq_of_scheme_sheaf_lem_101 Z y h_step_38787
    refine ⟨V, hyV, ?_⟩
    have h_step_35080 : I.ideal V = I₀.ideal V := by
      rw [hfac, Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show Z.ideal V ^ m * I₀.ideal V = I₀.ideal V
      rw [hV, ← Ideal.one_eq_top, one_pow, one_mul]
    have aux_sym_2511 : (schemeSheafDef_58 k p i I).ideal V
        = (schemeSheafDef_58 k p i I₀).ideal V := by
      rw [of_scheme_sheaf_lem_181, of_scheme_sheaf_lem_181, h_step_35080]
    have hb : ((schemeSheafDef_58 k p i I).ideal V) ^ m ≤ (I.ideal V) ^ (m - i) := by
      have aux_sym_989 := Scheme.IdealSheafData.le_def.mp ((iff_of_sheaf_lem k p I m).mp h_step_43223 i hi) V
      rwa [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow] at aux_sym_989
    rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
    show ((schemeSheafDef_58 k p i I₀).ideal V) ^ m ≤ (I₀.ideal V) ^ (m - i)
    rw [← h_step_35080, ← aux_sym_2511]
    exact hb

end AuxNs6572
