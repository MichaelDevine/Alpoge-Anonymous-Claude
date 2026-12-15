import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_mem_of_ideal_lem_94 {k : Type u} [Field k] {B : Type u} [CommRing B]
    [Algebra k B] (I : Ideal B) (y₁ y₂ f a b : B) (δ₁ δ₂ : Derivation k B B)
    (hf : f ∈ I) (hy₁ : y₁ = a * f) (hy₂ : y₂ = b * f)
    (h_eq_hyp_3380 : δ₁ y₁ = 1) (h_eq_hyp_8098 : δ₁ y₂ = 0) (artin_galois_ne_zero_lem_184 : δ₂ y₁ = 0) (h_step_hyp_51572 : δ₂ y₂ = 1) :
    (1 : B) ∈ I := by
  have h_ideal_eq_zero_hyp : (Ideal.Quotient.mk I) f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have key : ∀ (δ : Derivation k B B) (c : B),
      (Ideal.Quotient.mk I) (δ (c * f)) =
        (Ideal.Quotient.mk I) c * (Ideal.Quotient.mk I) (δ f) := by
    intro δ c
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, h_ideal_eq_zero_hyp,
      zero_mul, add_zero]
  have h_ideal_eq_hyp_38 : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f) = 1 := by
    rw [← key δ₁ a, ← hy₁, h_eq_hyp_3380, map_one]
  have h_ideal_eq_zero_hyp_2 : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f) = 0 := by
    rw [← key δ₂ a, ← hy₁, artin_galois_ne_zero_lem_184, map_zero]
  have h_ideal_eq_zero_hyp_4 : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f) = 0 := by
    rw [← key δ₁ b, ← hy₂, h_eq_hyp_8098, map_zero]
  have h_ideal_eq_hyp_8 : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f) = 1 := by
    rw [← key δ₂ b, ← hy₂, h_step_hyp_51572, map_one]
  have matrix_linear_le_lem_796 : (1 : B ⧸ I) = 0 := by
    calc (1 : B ⧸ I)
        = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f)) := by
          rw [h_ideal_eq_hyp_38, h_ideal_eq_hyp_8, one_mul]
      _ = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f)) := by ring
      _ = 0 := by rw [h_ideal_eq_zero_hyp_2, h_ideal_eq_zero_hyp_4, mul_zero]
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  rw [map_one]
  exact matrix_linear_le_lem_796

private theorem schemes_curves_prop_of_mvpoly_poly_lem_12 {k : Type u} [Field k] {m : ℕ} {B : Type u} [CommRing B]
    [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) B] [Algebra k B]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) B]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) B]
    (I : Ideal B) (h : B) (hI : I = Ideal.span ({h} : Set B))
    (j₁ j₂ : Fin m) (coeff_ne_zero_of_val_lem : j₁ ≠ j₂)
    (hm1 : SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin m)) B (ULift.up j₁) ∈ I)
    (matrix_linear_eq_zero_lem_508 : SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin m)) B (ULift.up j₂) ∈ I) :
    (1 : B) ∈ I := by
  have hh : h ∈ I := by
    rw [hI]; exact Ideal.mem_span_singleton_self h
  rw [hI] at hm1 matrix_linear_eq_zero_lem_508
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hm1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp matrix_linear_eq_zero_lem_508
  have hne' : (ULift.up j₁ : ULift.{u} (Fin m)) ≠ ULift.up j₂ := fun hc =>
    coeff_ne_zero_of_val_lem (congrArg ULift.down hc)
  exact schemes_curves_mem_of_ideal_lem_94 I _ _ h a b
    (SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) B (ULift.up j₂))
    hh ha.symm hb.symm
    (SchemesCurvesNs228.schemes_curves_eq_lem_2056 k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (SchemesCurvesNs228.schemes_curves_eq_zero_lem_90 k (ULift.{u} (Fin m)) B _ _ hne')
    (SchemesCurvesNs228.schemes_curves_eq_zero_lem_90 k (ULift.{u} (Fin m)) B _ _ hne'.symm)
    (SchemesCurvesNs228.schemes_curves_eq_lem_2056 k (ULift.{u} (Fin m)) B (ULift.up j₂))

private theorem schemes_curves_eq_of_ideal_scheme_lem_570 {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : D.ideal W₁ = ⊥) : D.ideal W₂ = ⊥ := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

private theorem ideal_exists_of_scheme_lem_2 {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : ∃ f, D.ideal W₂ = Ideal.span ({f} : Set Γ(X, (W₂ : X.Opens)))) :
    ∃ f, D.ideal W₁ = Ideal.span ({f} : Set Γ(X, (W₁ : X.Opens))) := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

theorem schemes_curves_exists_of_ideal_supp_lem_2 {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : IsIdealSchemePropPred2 p D) (x : X) (hx : x ∈ D.support) :
    ∃ (U : X.Opens) (m : ℕ) (c : SchemesCurvesNs632 p U m) (j : Fin m),
      x ∈ U ∧ idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 ({j} : Finset (Fin m)) := by
  rw [schemes_curves_iff_of_ideal_scheme_lem_28] at hD
  obtain ⟨h_step_hyp_53988, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hD
  have : AlgebraicGeometry.Smooth (D.subschemeι ≫ p) := polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨U, m, c, S, hxU, hU, h_step_hyp_40914⟩ := schemes_curves_exists_of_ideal_supp_lem_4 p D x hx
  have h_ideal_norm_ideal_le_hyp_10 : D.ideal ⟨U, hU⟩ = Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m))) :=
    c.ideal_eq_lem_158 hU D S h_step_hyp_40914
  obtain ⟨V, f, hxV, h_step_hyp_60728, h_step_hyp_4658⟩ := h_step_hyp_53988 x
  obtain ⟨g, g', hgg', hxg⟩ := exists_basicOpen_le_affine_inter hU V.2 x ⟨hxU, hxV⟩
  have h_step_hyp_50912 : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have h_ideal_hyp_24 : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
      (D.ideal ⟨U, hU⟩) = D.ideal ⟨X.basicOpen g, h_step_hyp_50912⟩ :=
    D.map_ideal_basicOpen ⟨U, hU⟩ g
  have h_mem_hyp_2074 : D.ideal ⟨X.basicOpen g, h_step_hyp_50912⟩ =
      Ideal.span ((fun j : Fin m =>
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.artinGaloisDef_50 j)) ''
          (S : Set (Fin m))) := by
    rw [← h_ideal_hyp_24, h_ideal_norm_ideal_le_hyp_10, Ideal.map_span, ← Set.image_comp]
    rfl
  have h_mem_hyp_984 : x ∈ X.basicOpen g' := hgg' ▸ hxg
  have mvpoly_poly_coeff_eq_lem_106 := D.map_ideal_basicOpen V g'
  rw [h_step_hyp_4658, Ideal.map_span, Set.image_singleton] at mvpoly_poly_coeff_eq_lem_106
  have h_nonempty_hyp_44 : S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty S with rfl | coeff_ne_zero_of_val_lem
    · exfalso
      have h0 : D.ideal ⟨X.basicOpen g, h_step_hyp_50912⟩ = ⊥ := by
        rw [h_mem_hyp_2074]; simp
      have h_deriv_hyp_28 : D.ideal (X.affineBasicOpen g') = ⊥ :=
        schemes_curves_eq_of_ideal_scheme_lem_570 D ⟨X.basicOpen g, h_step_hyp_50912⟩ (X.affineBasicOpen g') hgg' h0
      have hfzero := Ideal.span_singleton_eq_bot.mp (mvpoly_poly_coeff_eq_lem_106.trans h_deriv_hyp_28)
      have h_step_hyp_43316 : IsLocalization.Away g' Γ(X, X.basicOpen g') :=
        V.2.isLocalization_basicOpen g'
      have matrix_eq_lem_2288 : algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f = 0 := hfzero
      obtain ⟨cc, hcc⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers g')
          Γ(X, X.basicOpen g')).mp (show
            algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f =
              algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') 0 by
            rw [matrix_eq_lem_2288, map_zero])
      have hz : (cc : Γ(X, (V : X.Opens))) = 0 :=
        (mem_nonZeroDivisors_iff.mp h_step_hyp_60728).2 _ (by rw [hcc, mul_zero])
      have hunit : IsUnit (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g')
          (cc : Γ(X, (V : X.Opens)))) :=
        IsLocalization.map_units Γ(X, X.basicOpen g') cc
      rw [hz, map_zero] at hunit
      have matrix_linear_le_lem_662 : (0 : Γ(X, X.basicOpen g')) = 1 := isUnit_zero_iff.mp hunit
      have h_step_hyp_48100 : (0 : X.presheaf.stalk x) = 1 := by
        have hq := congrArg (X.presheaf.germ (X.basicOpen g') x h_mem_hyp_984).hom matrix_linear_le_lem_662
        rwa [map_zero, map_one] at hq
      exact zero_ne_one h_step_hyp_48100
    · exact coeff_ne_zero_of_val_lem
  have h_card_hyp_100 : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨h, hI⟩ : ∃ h, D.ideal ⟨X.basicOpen g, h_step_hyp_50912⟩ =
        Ideal.span ({h} : Set Γ(X, X.basicOpen g)) :=
      ideal_exists_of_scheme_lem_2 D ⟨X.basicOpen g, h_step_hyp_50912⟩ (X.affineBasicOpen g') hgg'
        ⟨_, mvpoly_poly_coeff_eq_lem_106.symm⟩
    let h_step_hyp_60366 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
      (((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.idealDef_158).toAlgebra
    let h_step_hyp_10618 : Algebra k Γ(X, X.basicOpen g) :=
      ((((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.idealDef_158).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)).toAlgebra
    have h_step_hyp_8108 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => by
        rw [MvPolynomial.algebraMap_eq]
        rfl
    let h_step_hyp_43924 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
    have h_step_hyp_31386 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
      c.mvpoly_poly_prop_lem_322 hU
    have h_step_hyp_55244 : IsScalarTower (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h_prime_hyp_12 : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
    have h_step_hyp_46462 : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
    have h_step_hyp_46794 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g)
    have h_step_hyp_46074 : ∀ j : Fin m,
        SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j) =
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.artinGaloisDef_50 j) := by
      intro j
      rw [SchemesCurvesNs228.schemes_curves_eq_lem_2450]
      show (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
          (c.idealDef_158 (MvPolynomial.X (ULift.up j))) = _
      rw [c.mvpoly_poly_eq_lem_468]
    have hm1 : SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₁) ∈
        D.ideal ⟨X.basicOpen g, h_step_hyp_50912⟩ := by
      rw [h_step_hyp_46074, h_mem_hyp_2074]
      exact Ideal.subset_span ⟨j₁, hj₁, rfl⟩
    have matrix_linear_eq_zero_lem_508 : SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₂) ∈
        D.ideal ⟨X.basicOpen g, h_step_hyp_50912⟩ := by
      rw [h_step_hyp_46074, h_mem_hyp_2074]
      exact Ideal.subset_span ⟨j₂, hj₂, rfl⟩
    have matrix_linear_le_lem_796 : (1 : Γ(X, X.basicOpen g)) ∈ D.ideal ⟨X.basicOpen g, h_step_hyp_50912⟩ :=
      schemes_curves_prop_of_mvpoly_poly_lem_12 (D.ideal ⟨X.basicOpen g, h_step_hyp_50912⟩) h hI j₁ j₂ coeff_ne_zero_of_val_lem hm1 matrix_linear_eq_zero_lem_508
    have htop : D.ideal ⟨X.basicOpen g, h_step_hyp_50912⟩ = ⊤ := (Ideal.eq_top_iff_one _).mpr matrix_linear_le_lem_796
    have hle := ideal_le_of_supp_lem D h_step_hyp_50912 hxg hx
    rw [htop] at hle
    exact (h_step_hyp_50912.primeIdealOf ⟨x, hxg⟩).isPrime.ne_top (top_le_iff.mp hle)
  obtain ⟨j, hj⟩ :=
    Finset.card_eq_one.mp
      (le_antisymm (Finset.card_le_one.mpr h_card_hyp_100) (Finset.card_pos.mpr h_nonempty_hyp_44))
  exact ⟨U, m, c, j, hxU, by rw [h_step_hyp_40914, hj]⟩

theorem schemes_curves_prop_of_ideal_scheme_lem_358 {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : IsIdealSchemePropPred2 p D) :
    SchemesCurvesNs108 p [D] := by
  rw [schemes_curves_prop_of_ideal_scheme_lem_582]
  refine ⟨?_, fun x => ?_⟩
  · intro D' hD'
    simp only [List.mem_singleton] at hD'
    subst hD'
    exact hD
  · by_cases hx : x ∈ D.support
    · obtain ⟨U, m, c, j, hxU, h_step_hyp_40914⟩ :=
        schemes_curves_exists_of_ideal_supp_lem_2 p D hD x hx
      refine ⟨U, hxU, m, c, fun _ => some j, ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        simp only [List.length_singleton] at hi hi'
        omega
      · intro i hi hnone
        simp at hnone
      · intro i hi t ht
        have matrix_linear_eq_lem_4026 : t = j := (Option.some.inj ht).symm
        subst matrix_linear_eq_lem_4026
        have matrix_linear_eq_zero_lem_1390 : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst matrix_linear_eq_zero_lem_1390
        simpa using h_step_hyp_40914
    · obtain ⟨U, m, hxU, hUW, h_step_hyp_37136, hc⟩ :=
        schemes_curves_exists_of_scheme_lem_24 p x
          (⟨((D.support : Set X))ᶜ, D.support.2.isOpen_compl⟩ : X.Opens) hx
      obtain ⟨c⟩ := hc
      have hbot : (D.comap U.ι).support = ⊥ := by
        rw [Scheme.IdealSheafData.support_comap]
        refine le_antisymm ?_ bot_le
        intro y hy
        have h1 : U.ι.base y ∈ D.support := hy
        have h2 : U.ι.base y ∈ (U : Set ↥X) := by
          rw [← Scheme.Opens.range_ι U]
          exact Set.mem_range_self y
        exact absurd h1 (hUW h2)
      have htop : idealSchemeIdealDef_4 D U = ⊤ := by
        rw [schemes_curves_eq_of_ideal_scheme_lem_962]
        exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hbot
      refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
      · intro i hi i' hi' t ht _
        simp at ht
      · intro i hi _
        have matrix_linear_eq_zero_lem_1390 : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst matrix_linear_eq_zero_lem_1390
        simpa using htop
      · intro i hi t ht
        simp at ht

end SchemesCurvesNs936
