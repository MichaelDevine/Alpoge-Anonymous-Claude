import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936CoordScheme198
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.CombinatoricsGraph.WittSubspaceNs48LeibnizSumMem726
import Reductions.SchemesCurves.SchemesCurvesNs936StabilitySchemesCurvesMem
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_mem_of_ideal_submodule_lem_2 {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) (hM : IsLocalization M S) (A B : Ideal R)
    (hA : Submodule.FG A)
    (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B) :
    ∃ u : R, u ∈ M ∧ ∀ a ∈ A, u * a ∈ B := by
  classical
  have := hM
  obtain ⟨G, hG⟩ := hA
  have key : ∀ a : R, ∃ u : R, u ∈ M ∧ (a ∈ A → u * a ∈ B) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
        hAB (Ideal.mem_map_of_mem _ ha)
      rw [IsLocalization.mem_map_algebraMap_iff (M := M) (S := S)] at h1
      obtain ⟨⟨b, s⟩, h_zmod_eq_hyp_14⟩ := h1
      rw [← map_mul] at h_zmod_eq_hyp_14
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp h_zmod_eq_hyp_14
      refine ⟨(c : R) * (s : R), M.mul_mem c.2 s.2, fun _ => ?_⟩
      have h_eq_hyp_5490 : (c : R) * (s : R) * a = (c : R) * (b : R) := by linear_combination hc
      rw [h_eq_hyp_5490]
      exact Ideal.mul_mem_left B _ b.2
    · exact ⟨1, M.one_mem, fun hmem => absurd hmem ha⟩
  choose u h_mem_hyp_1978 huB using key
  refine ⟨∏ g ∈ G, u g, (Submonoid.prod_mem M fun g _ => h_mem_hyp_1978 g), ?_⟩
  intro a ha
  rw [← hG] at ha
  induction ha using Submodule.span_induction with
  | mem z hz =>
      have h_step_hyp_24340 : z ∈ G := Finset.mem_coe.mp hz
      have h_mem_hyp_1534 : z ∈ A := by rw [← hG]; exact Submodule.subset_span hz
      rw [← Finset.mul_prod_erase G u h_step_hyp_24340]
      have core_arithmetic_eq_of_has_deriv_lem_2 : u z * (∏ g ∈ G.erase z, u g) * z
          = (∏ g ∈ G.erase z, u g) * (u z * z) := by ring
      rw [core_arithmetic_eq_of_has_deriv_lem_2]
      exact Ideal.mul_mem_left B _ (huB z h_mem_hyp_1534)
  | zero => rw [mul_zero]; exact B.zero_mem
  | add y z _ _ hy hz => rw [mul_add]; exact B.add_mem hy hz
  | smul c y _ hy =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left B c hy

private theorem ideal_le_lem_96 {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (w : R) (hw : IsUnit (φ w)) (A B : Ideal R)
    (hAB : ∀ a ∈ A, w * a ∈ B) :
    Ideal.map φ A ≤ Ideal.map φ B := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  obtain ⟨t, ht⟩ := hw.exists_right_inv
  have h1 : φ (w * a) ∈ Ideal.map φ B := Ideal.mem_map_of_mem φ (hAB a ha)
  have h4 : t * φ (w * a) ∈ Ideal.map φ B := Ideal.mul_mem_left _ _ h1
  rw [map_mul, ← mul_assoc, mul_comm t (φ w), ht, one_mul] at h4
  exact Ideal.mem_comap.mpr h4

theorem schemes_curves_mem_of_ideal_scheme_lem_44 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : IsIdealPrimeAbsExistsPred4 I x = IsIdealPrimeAbsExistsPred4 J x) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ y : X, y ∈ W → IsIdealPrimeAbsExistsPred4 I y = IsIdealPrimeAbsExistsPred4 J y := by
  obtain ⟨U, hxU, hU⟩ := Scheme.schemes_curves_mem_of_scheme_lem_38 x
  have h_step_hyp_37136 : IsAffineOpen U := hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let h_step_hyp_37966 : Algebra Γ(X, U) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have halg : (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) = (X.presheaf.germ U x hxU).hom := rfl
  have hloc : IsLocalization (h_step_hyp_37136.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      ↑(X.presheaf.stalk x) := h_step_hyp_37136.isLocalization_stalk ⟨x, hxU⟩
  have h_step_hyp_57948 : Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (I.ideal ⟨U, hU⟩)
      = Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (J.ideal ⟨U, hU⟩) := by
    have h1 := ideal_eq_lem_140 I x ⟨U, hU⟩ hxU
    have h2 := ideal_eq_lem_140 J x ⟨U, hU⟩ hxU
    rw [h1, h2] at h
    rw [halg]
    exact h
  obtain ⟨u₁, h_step_hyp_33456, hu₁⟩ := schemes_curves_mem_of_ideal_submodule_lem_2 _ hloc (I.ideal ⟨U, hU⟩)
    (J.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq h_step_hyp_57948)
  obtain ⟨tensorLiouvilleDef_56, h_step_hyp_31216, hu₂⟩ := schemes_curves_mem_of_ideal_submodule_lem_2 _ hloc (J.ideal ⟨U, hU⟩)
    (I.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq h_step_hyp_57948.symm)
  have hmb : ∀ (z : ↥X) (hz : z ∈ U),
      z ∈ X.basicOpen (u₁ * tensorLiouvilleDef_56) ↔ IsUnit ((X.presheaf.germ U z hz).hom (u₁ * tensorLiouvilleDef_56)) := by
    intro z hz
    exact X.mem_basicOpen (u₁ * tensorLiouvilleDef_56) z hz
  have h_step_hyp_41714 : IsUnit ((X.presheaf.germ U x hxU).hom (u₁ * tensorLiouvilleDef_56)) := by
    have hmem : u₁ * tensorLiouvilleDef_56 ∈ (h_step_hyp_37136.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl :=
      Submonoid.mul_mem _ h_step_hyp_33456 h_step_hyp_31216
    have matrix_linear_le_lem_796 := IsLocalization.map_units
      (M := (h_step_hyp_37136.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
      (S := ↑(X.presheaf.stalk x)) ⟨u₁ * tensorLiouvilleDef_56, hmem⟩
    rw [halg] at matrix_linear_le_lem_796
    exact matrix_linear_le_lem_796
  refine ⟨X.basicOpen (u₁ * tensorLiouvilleDef_56), (hmb x hxU).mpr h_step_hyp_41714, ?_⟩
  intro y hy
  have hyU : y ∈ U := X.basicOpen_le (u₁ * tensorLiouvilleDef_56) hy
  have h_step_hyp_61708 : IsUnit ((X.presheaf.germ U y hyU).hom (u₁ * tensorLiouvilleDef_56)) := (hmb y hyU).mp hy
  have hv1 : ∀ a ∈ I.ideal ⟨U, hU⟩, u₁ * tensorLiouvilleDef_56 * a ∈ J.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * tensorLiouvilleDef_56 * a = tensorLiouvilleDef_56 * (u₁ * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₁ a ha)
  have matrix_linear_eq_lem_4296 : ∀ a ∈ J.ideal ⟨U, hU⟩, u₁ * tensorLiouvilleDef_56 * a ∈ I.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * tensorLiouvilleDef_56 * a = u₁ * (tensorLiouvilleDef_56 * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₂ a ha)
  rw [ideal_eq_lem_140 I y ⟨U, hU⟩ hyU, ideal_eq_lem_140 J y ⟨U, hU⟩ hyU]
  exact le_antisymm
    (ideal_le_lem_96 (X.presheaf.germ U y hyU).hom (u₁ * tensorLiouvilleDef_56) h_step_hyp_61708 _ _ hv1)
    (ideal_le_lem_96 (X.presheaf.germ U y hyU).hom (u₁ * tensorLiouvilleDef_56) h_step_hyp_61708 _ _ matrix_linear_eq_lem_4296)

private theorem schemes_curves_prop_of_ideal_prime_lem_14 {R : Type*} [CommRing R] {m : Ideal R} [m.IsPrime]
    {x : R} (hx : x ∈ m.primeCompl) : x ∉ m := hx

private theorem schemes_curves_mem_of_ideal_prime_lem_2 {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] (m : Ideal R) [hmp : m.IsPrime] [IsLocalization m.primeCompl S]
    {A B : Ideal R} (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B)
    {a : R} (ha : a ∈ A) : ∃ t : R, t ∉ m ∧ t * a ∈ B := by
  have hmem : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
    hAB (Ideal.mem_map_of_mem _ ha)
  obtain ⟨⟨b, s⟩, hbs⟩ := (IsLocalization.mem_map_algebraMap_iff m.primeCompl S).mp hmem
  have h_step_hyp_30472 : algebraMap R S (a * (s : R)) = algebraMap R S (b : R) := by
    rw [map_mul]
    exact hbs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl S).mp h_step_hyp_30472
  have norm_le_lem_26 : (c : R) ∉ m := schemes_curves_prop_of_ideal_prime_lem_14 c.2
  have det_eq_lem_132 : (s : R) ∉ m := schemes_curves_prop_of_ideal_prime_lem_14 s.2
  refine ⟨(c : R) * (s : R), ?_, ?_⟩
  · intro hcs
    rcases hmp.mem_or_mem hcs with h1 | h1
    · exact norm_le_lem_26 h1
    · exact det_eq_lem_132 h1
  · have h_zmod_eq_hyp_14 : ((c : R) * (s : R)) * a = (c : R) * (b : R) := by
      rw [← hc]
      ring
    rw [h_zmod_eq_hyp_14]
    exact Ideal.mul_mem_left _ _ b.2

private theorem schemes_curves_le_of_ideal_lem_32 {R : Type*} [CommRing R] {A B : Ideal R}
    (h : ∀ m : Ideal R, m.IsMaximal → ∀ a ∈ A, ∃ t : R, t ∉ m ∧ t * a ∈ B) : A ≤ B := by
  intro a ha
  by_contra hab
  obtain ⟨C, h_poly_hyp_52⟩ : ∃ C : Ideal R, ∀ r : R, r ∈ C ↔ r * a ∈ B := by
    refine ⟨{ carrier := {r : R | r * a ∈ B}
              add_mem' := ?_
              zero_mem' := ?_
              smul_mem' := ?_ }, fun r => Iff.rfl⟩
    · intro x y hx hy
      show (x + y) * a ∈ B
      rw [add_mul]
      exact B.add_mem hx hy
    · show (0 : R) * a ∈ B
      rw [zero_mul]
      exact B.zero_mem
    · intro c x hx
      show (c • x) * a ∈ B
      rw [smul_eq_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ hx
  have h_ne_hyp_66 : C ≠ ⊤ := by
    intro h_ne_hyp_124
    have h1 : (1 : R) ∈ C := by
      rw [h_ne_hyp_124]
      exact Submodule.mem_top
    have h2 := (h_poly_hyp_52 1).mp h1
    rw [one_mul] at h2
    exact hab h2
  obtain ⟨m, hm, prop_fld_2190⟩ := Ideal.exists_le_maximal C h_ne_hyp_66
  obtain ⟨t, htm, h_step_hyp_23630⟩ := h m hm a ha
  exact htm (prop_fld_2190 ((h_poly_hyp_52 t).mpr h_step_hyp_23630))

private theorem schemes_curves_le_of_ideal_scheme_lem_178 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → IsIdealPrimeAbsExistsPred4 A x ≤ IsIdealPrimeAbsExistsPred4 B x) :
    A.ideal W ≤ B.ideal W := by
  refine schemes_curves_le_of_ideal_lem_32 ?_
  intro m hm a ha
  have hmp : m.IsPrime := hm.isPrime
  set y : PrimeSpectrum Γ(Y, W.1) := ⟨m, hmp⟩ with h_step_hyp_12596
  set x : ↥Y := W.2.fromSpec.base y with h_step_hyp_6264
  have hy : x ∈ W.1 := by
    have hmem : x ∈ Set.range (W.2.fromSpec.base) := ⟨y, rfl⟩
    rw [W.2.range_fromSpec] at hmem
    exact hmem
  let coeff_dvd_of_mvpoly_poly_lem_8 : Algebra Γ(Y, W.1) ↑(Y.presheaf.stalk x) :=
    (Y.presheaf.germ W.1 x hy).hom.toAlgebra
  have hloc : IsLocalization m.primeCompl ↑(Y.presheaf.stalk x) :=
    W.2.isLocalization_stalk' y hy
  refine schemes_curves_mem_of_ideal_prime_lem_2 (↑(Y.presheaf.stalk x)) m ?_ ha
  have halg : (algebraMap Γ(Y, W.1) ↑(Y.presheaf.stalk x))
      = (Y.presheaf.germ W.1 x hy).hom := rfl
  rw [halg, ← ideal_eq_lem_140 A x W hy, ← ideal_eq_lem_140 B x W hy]
  exact h x hy

private theorem schemes_curves_eq_of_ideal_scheme_lem_588 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → IsIdealPrimeAbsExistsPred4 A x = IsIdealPrimeAbsExistsPred4 B x) :
    A.ideal W = B.ideal W :=
  le_antisymm (schemes_curves_le_of_ideal_scheme_lem_178 A B W fun x hx => le_of_eq (h x hx))
    (schemes_curves_le_of_ideal_scheme_lem_178 B A W fun x hx => le_of_eq (h x hx).symm)

theorem schemes_curves_eq_of_ideal_scheme_lem_554 {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens)
    (h : ∀ y : X, y ∈ U → IsIdealPrimeAbsExistsPred4 I y = IsIdealPrimeAbsExistsPred4 J y) :
    idealSchemeIdealDef_4 I U = idealSchemeIdealDef_4 J U := by
  have key : ∀ V : U.toScheme.affineOpens,
      (idealSchemeIdealDef_4 I U).ideal V = (idealSchemeIdealDef_4 J U).ideal V := by
    intro V
    have h_step_hyp_50912 : IsAffineOpen (U.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion U.ι
    have hWU : (U.ι ''ᵁ V.1) ≤ U := by
      intro z hz
      have hz' : z ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := hz
      obtain ⟨v, -, rfl⟩ := hz'
      exact v.2
    have e : V.1 ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) := by
      intro v core_arithmetic_eq_lem_15176
      have h2 : U.ι.base v ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact h2
    have hIJ : I.ideal ⟨U.ι ''ᵁ V.1, h_step_hyp_50912⟩ = J.ideal ⟨U.ι ''ᵁ V.1, h_step_hyp_50912⟩ := by
      refine schemes_curves_eq_of_ideal_scheme_lem_588 I J ⟨U.ι ''ᵁ V.1, h_step_hyp_50912⟩ ?_
      intro z hz
      exact h z (hWU hz)
    show (I.comap U.ι).ideal V = (J.comap U.ι).ideal V
    rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I U.ι ⟨U.ι ''ᵁ V.1, h_step_hyp_50912⟩ V e,
      Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J U.ι ⟨U.ι ''ᵁ V.1, h_step_hyp_50912⟩ V e, hIJ]
  have h1 : ∀ V : U.toScheme.affineOpens,
      (idealSchemeIdealDef_4 I U).ideal V ≤ (idealSchemeIdealDef_4 J U).ideal V := fun V => le_of_eq (key V)
  have h2 : ∀ V : U.toScheme.affineOpens,
      (idealSchemeIdealDef_4 J U).ideal V ≤ (idealSchemeIdealDef_4 I U).ideal V := fun V => le_of_eq (key V).symm
  exact le_antisymm h1 h2

theorem schemes_curves_mem_of_ideal_scheme_lem_46 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : IsIdealPrimeAbsExistsPred4 I x = IsIdealPrimeAbsExistsPred4 J x) :
    ∃ W : X.Opens, x ∈ W ∧ (∀ y : X, y ∈ W → IsIdealPrimeAbsExistsPred4 I y = IsIdealPrimeAbsExistsPred4 J y) ∧
      idealSchemeIdealDef_4 I W = idealSchemeIdealDef_4 J W := by
  obtain ⟨W, hxW, hW⟩ := schemes_curves_mem_of_ideal_scheme_lem_44 I J x h
  exact ⟨W, hxW, hW, schemes_curves_eq_of_ideal_scheme_lem_554 I J W hW⟩

end SchemesCurvesNs936
