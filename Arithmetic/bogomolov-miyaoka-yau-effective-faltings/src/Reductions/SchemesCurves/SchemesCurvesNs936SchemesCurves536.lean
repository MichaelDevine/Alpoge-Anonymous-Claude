import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

private theorem schemes_curves_prop_lem_536 (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    Nontrivial Γ(X, U) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hs
  have := hs
  have h1 : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [Subsingleton.elim (1 : Γ(X, U)) 0]
    exact Ideal.zero_mem _
  exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private theorem ideal_le_of_supp_lem_2 (I : X.IdealSheafData)
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (hxI : x ∈ I.support) :
    I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := ⟨U, hU⟩) hx).mp hxI
  rw [Scheme.mem_zeroLocus_iff] at h1
  intro f hf
  rw [← ideal_iff_of_scheme_lem_4 hU x hx f, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact h1 f hf ((X.mem_basicOpen f x hx).mpr hu)

private theorem inj_prop_lem_228 (hU : IsAffineOpen U) (c : SchemesCurvesNs632 p U m)
    (x : X) (hx : x ∈ U) : Function.Injective c.artinGaloisDef_50 := by
  let inst : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.mvpoly_poly_prop_lem_136 hU
  have : Nontrivial Γ(X, U) := schemes_curves_prop_lem_536 hU x hx
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := inferInstance
  have := Module.Flat.isTorsionFree (R := MvPolynomial (ULift.{u} (Fin m)) k) (M := Γ(X, U))
  have h_inj_hyp_24 : Function.Injective
      (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hinj : Function.Injective ⇑c.idealDef_158 := h_inj_hyp_24
  intro a b hab
  have h1 : (MvPolynomial.X (ULift.up a) : MvPolynomial (ULift.{u} (Fin m)) k)
      = MvPolynomial.X (ULift.up b) := by
    apply hinj
    rw [SchemesCurvesNs632.mvpoly_poly_eq_lem_468, SchemesCurvesNs632.mvpoly_poly_eq_lem_468, hab]
  have h2 : (ULift.up a : ULift.{u} (Fin m)) = ULift.up b := MvPolynomial.X_injective h1
  exact congrArg ULift.down h2

theorem card_le_of_ideal_lem_2 (hU : IsAffineOpen U) (c : SchemesCurvesNs632 p U m)
    (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (matrix_eq_zero_lem_168 : ∀ j ∈ J, c.artinGaloisDef_50 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  classical
  obtain ⟨d, f, -, hf2, -, hd⟩ :=
    ideal_exists_lem_46 hU c x hx J
      (fun j hj => (ideal_iff_of_scheme_lem_4 hU x hx (c.artinGaloisDef_50 j)).mpr (matrix_eq_zero_lem_168 j hj))
  rw [← hd]
  rcases Finset.eq_empty_or_nonempty J with rfl | h_ideal_ne_zero_hyp
  · simp only [Finset.card_empty]
    exact_mod_cast Nat.zero_le d
  · obtain ⟨j₀, prop_fld_236⟩ := h_ideal_ne_zero_hyp
    obtain ⟨i₀, -⟩ := hf2 j₀ prop_fld_236
    have hch : ∀ j : Fin m, ∃ i : Fin d, j ∈ J → f i = c.artinGaloisDef_50 j := by
      intro j
      by_cases hj : j ∈ J
      · obtain ⟨i, hi⟩ := hf2 j hj
        exact ⟨i, fun _ => hi⟩
      · exact ⟨i₀, fun h => absurd h hj⟩
    choose g hg using hch
    have mvpoly_poly_coeff_eq_lem_106 : ∀ a ∈ J, g a ∈ (Finset.univ : Finset (Fin d)) := fun a _ => Finset.mem_univ _
    have h_step_hyp_49278 : Set.InjOn g (J : Set (Fin m)) := by
      intro a ha b hb hab
      have h1 : c.artinGaloisDef_50 a = c.artinGaloisDef_50 b := by
        rw [← hg a (Finset.mem_coe.mp ha), ← hg b (Finset.mem_coe.mp hb), hab]
      exact inj_prop_lem_228 hU c x hx h1
    have hcard : J.card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_card_of_injOn g mvpoly_poly_coeff_eq_lem_106 h_step_hyp_49278
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact_mod_cast hcard

theorem card_le_of_ideal_lem_4 (hU : IsAffineOpen U)
    (c : SchemesCurvesNs632 p U m) (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (matrix_eq_zero_lem_168 : ∀ j ∈ J, X.presheaf.germ U x hx (c.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) :=
  card_le_of_ideal_lem_2 hU c x hx J
    (fun j hj => (ideal_iff_of_scheme_lem_4 hU x hx (c.artinGaloisDef_50 j)).mp (matrix_eq_zero_lem_168 j hj))

theorem ideal_mem_of_supp_lem_6
    (hU : IsAffineOpen U) (c : SchemesCurvesNs632 p U m)
    (j : Fin m) (D : X.IdealSheafData) (hD : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j})
    (x : X) (hx : x ∈ U) (hxD : x ∈ D.support) :
    c.artinGaloisDef_50 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : D.ideal ⟨U, hU⟩ = Ideal.span (c.artinGaloisDef_50 '' ((({j} : Finset (Fin m))) : Set (Fin m))) :=
    SchemesCurvesNs632.ideal_eq_lem_158 c hU D {j} hD
  have h2 : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    ideal_le_of_supp_lem_2 D hU hx hxD
  refine h2 ?_
  rw [h1]
  exact Ideal.subset_span ⟨j, by simp, rfl⟩

end SchemesCurvesNs936
