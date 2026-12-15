import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart62
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

private theorem ideal_exists_of_prime_scheme_lem {X : Scheme.{u}} (V : X.affineOpens)
    (q : PrimeSpectrum Γ(X, V.1)) :
    ∃ (y : ↥X) (hy : y ∈ V.1), V.2.primeIdealOf ⟨y, hy⟩ = q := by
  have hV : IsAffineOpen V.1 := V.2
  have hyV : hV.fromSpec.base q ∈ V.1 := by
    have hmem : hV.fromSpec.base q ∈ Set.range (hV.fromSpec.base) := Set.mem_range_self q
    rw [hV.range_fromSpec] at hmem
    exact hmem
  refine ⟨_, hyV, ?_⟩
  exact hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hyV⟩)

theorem schemes_curves_eq_of_ideal_supp_lem_38 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (V : X.affineOpens) (h : ∀ y : ↥X, y ∈ V.1 → y ∉ Z.support) :
    Z.ideal V = ⊤ := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨m, hm, h_step_hyp_51740⟩ := Ideal.exists_le_maximal (Z.ideal V) coeff_ne_zero_of_val_lem
  have hmp : m.IsPrime := hm.isPrime
  obtain ⟨y, hyV, h_step_hyp_33384⟩ := ideal_exists_of_prime_scheme_lem V ⟨m, hmp⟩
  let _ : Algebra Γ(X, V.1) (X.presheaf.stalk y) :=
    (X.presheaf.germ V.1 y hyV).hom.toAlgebra
  have h_step_hyp_62268 := V.2.isLocalization_stalk (⟨y, hyV⟩ : V.1)
  rw [h_step_hyp_33384] at h_step_hyp_62268
  have hloc : IsLocalization m.primeCompl (X.presheaf.stalk y) := h_step_hyp_62268
  refine h _ hyV ?_
  rw [ideal_supp_iff_lem, ideal_eq_lem_140 Z y V hyV]
  refine le_trans (Ideal.map_mono h_step_hyp_51740) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ m f).mp hu hf

private theorem schemes_curves_mem_of_ideal_supp_lem_4 {X : Scheme.{u}}
    (I : X.IdealSheafData) (y : ↥X) (hy : y ∉ I.support) :
    ∃ V : X.affineOpens, y ∈ V.1 ∧ I.ideal V = ⊤ := by
  obtain ⟨U, hyU, -⟩ :=
    Scheme.schemes_curves_le_of_scheme_lem_50 (X := X) (x := y) (U := ⊤) trivial
  have hny := hy
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hyU,
    AlgebraicGeometry.Scheme.mem_zeroLocus_iff] at hny
  push Not at hny
  obtain ⟨s, hs, core_arithmetic_eq_lem_9086⟩ := hny
  refine ⟨X.affineBasicOpen s, core_arithmetic_eq_lem_9086, ?_⟩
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

theorem supp_prop_of_ideal_lem_4 {X : Scheme.{u}}
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (h_step_hyp_30152 : ∀ x : ↥X, idealIdealDef_62 I x ≤ (m : ℕ∞)) {x : ↥X} (hx : x ∈ Z.support) :
    x ∉ I₀.support := by
  intro hx0
  have IsConvexMeasureExistsPred82 : IsIdealPrimeAbsExistsPred4 Z x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (ideal_supp_iff_lem Z x).mp hx
  have hI0 : IsIdealPrimeAbsExistsPred4 I₀ x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (ideal_supp_iff_lem I₀ x).mp hx0
  have h_ideal_le_hyp_12 : IsIdealPrimeAbsExistsPred4 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ (m + 1) := by
    rw [hfac, schemes_curves_eq_of_ideal_lem_438, schemes_curves_eq_of_ideal_lem_284, pow_succ]
    exact Ideal.mul_mono (Ideal.pow_right_mono IsConvexMeasureExistsPred82 m) hI0
  have h1 := (ideal_iff_lem_20 I x (m + 1)).mpr h_ideal_le_hyp_12
  have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans h1 (h_step_hyp_30152 x)
  have h4 : m + 1 ≤ m := by exact_mod_cast h3
  omega

theorem schemes_curves_prop_of_ideal_scheme_lem_516 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (h_step_hyp_30152 : ∀ x : ↥X, idealIdealDef_62 I x ≤ (m : ℕ∞)) (h_step_hyp_48842 : SchemesCurvesNs350 k p I m) :
    SchemesCurvesNs350 k p I₀ m := by
  refine (schemes_curves_iff_of_ideal_lem_2 k p I₀ m).mpr ?_
  intro i hi
  refine schemes_curves_le_of_ideal_scheme_lem_164 ?_
  intro y
  by_cases h_step_hyp_43908 : y ∈ Z.support
  · obtain ⟨V, hyV, hV⟩ := schemes_curves_mem_of_ideal_supp_lem_4 I₀ y
      (supp_prop_of_ideal_lem_4 Z I I₀ m hfac h_step_hyp_30152 h_step_hyp_43908)
    refine ⟨V, hyV, ?_⟩
    have htop : (I₀ ^ (m - i)).ideal V = ⊤ := by
      rw [Scheme.IdealSheafData.ideal_pow]
      show I₀.ideal V ^ (m - i) = ⊤
      rw [hV, ← Ideal.one_eq_top, one_pow]
    rw [htop]
    exact le_top
  · obtain ⟨V, hyV, hV⟩ := schemes_curves_mem_of_ideal_supp_lem_4 Z y h_step_hyp_43908
    refine ⟨V, hyV, ?_⟩
    have h_eq_hyp_6096 : I.ideal V = I₀.ideal V := by
      rw [hfac, Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show Z.ideal V ^ m * I₀.ideal V = I₀.ideal V
      rw [hV, ← Ideal.one_eq_top, one_pow, one_mul]
    have diff_deriv_eq_lem_12 : (idealAbsDef_28 k p i I).ideal V
        = (idealAbsDef_28 k p i I₀).ideal V := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_632, schemes_curves_eq_of_ideal_scheme_lem_632, h_eq_hyp_6096]
    have hb : ((idealAbsDef_28 k p i I).ideal V) ^ m ≤ (I.ideal V) ^ (m - i) := by
      have polynomial_rings_eq_lem_496 := Scheme.IdealSheafData.le_def.mp ((schemes_curves_iff_of_ideal_lem_2 k p I m).mp h_step_hyp_48842 i hi) V
      rwa [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow] at polynomial_rings_eq_lem_496
    rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
    show ((idealAbsDef_28 k p i I₀).ideal V) ^ m ≤ (I₀.ideal V) ^ (m - i)
    rw [← h_eq_hyp_6096, ← diff_deriv_eq_lem_12]
    exact hb

end SchemesCurvesNs936
