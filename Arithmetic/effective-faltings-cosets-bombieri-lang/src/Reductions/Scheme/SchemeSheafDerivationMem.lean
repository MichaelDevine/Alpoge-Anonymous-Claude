import Mathlib
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem mem_of_derivation_ideal_lem_18 {k : Type u} [Field k] {B : Type u} [CommRing B]
    [Algebra k B] (I : Ideal B) (y₁ y₂ f a b : B) (δ₁ δ₂ : Derivation k B B)
    (hf : f ∈ I) (hy₁ : y₁ = a * f) (hy₂ : y₂ = b * f)
    (h_step_19138 : δ₁ y₁ = 1) (h_step_46467 : δ₁ y₂ = 0) (aux_sym_2964 : δ₂ y₁ = 0) (h_step_45669 : δ₂ y₂ = 1) :
    (1 : B) ∈ I := by
  have h_step_6657 : (Ideal.Quotient.mk I) f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have key : ∀ (δ : Derivation k B B) (c : B),
      (Ideal.Quotient.mk I) (δ (c * f)) =
        (Ideal.Quotient.mk I) c * (Ideal.Quotient.mk I) (δ f) := by
    intro δ c
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, h_step_6657,
      zero_mul, add_zero]
  have h_step_42879 : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f) = 1 := by
    rw [← key δ₁ a, ← hy₁, h_step_19138, map_one]
  have h_step_9500 : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f) = 0 := by
    rw [← key δ₂ a, ← hy₁, aux_sym_2964, map_zero]
  have h_step_30990 : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f) = 0 := by
    rw [← key δ₁ b, ← hy₂, h_step_46467, map_zero]
  have h_step_6294 : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f) = 1 := by
    rw [← key δ₂ b, ← hy₂, h_step_45669, map_one]
  have aux_sym_3753 : (1 : B ⧸ I) = 0 := by
    calc (1 : B ⧸ I)
        = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f)) := by
          rw [h_step_42879, h_step_6294, one_mul]
      _ = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f)) := by ring
      _ = 0 := by rw [h_step_9500, h_step_30990, mul_zero]
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  rw [map_one]
  exact aux_sym_3753

private theorem mem_of_mvpoly_ideal_lem {k : Type u} [Field k] {m : ℕ} {B : Type u} [CommRing B]
    [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) B] [Algebra k B]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) B]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) B]
    (I : Ideal B) (h : B) (hI : I = Ideal.span ({h} : Set B))
    (j₁ j₂ : Fin m) (aux_sym_8036 : j₁ ≠ j₂)
    (hm1 : AuxNs1605.aux_sym_271 k (ULift.{u} (Fin m)) B (ULift.up j₁) ∈ I)
    (aux_sym_3668 : AuxNs1605.aux_sym_271 k (ULift.{u} (Fin m)) B (ULift.up j₂) ∈ I) :
    (1 : B) ∈ I := by
  have hh : h ∈ I := by
    rw [hI]; exact Ideal.mem_span_singleton_self h
  rw [hI] at hm1 aux_sym_3668
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hm1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp aux_sym_3668
  have hne' : (ULift.up j₁ : ULift.{u} (Fin m)) ≠ ULift.up j₂ := fun hc =>
    aux_sym_8036 (congrArg ULift.down hc)
  exact mem_of_derivation_ideal_lem_18 I _ _ h a b
    (AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) B (ULift.up j₂))
    hh ha.symm hb.symm
    (AuxNs1605.aux_eq_lem_8308 k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (AuxNs1605.aux_eq_zero_lem_1106 k (ULift.{u} (Fin m)) B _ _ hne')
    (AuxNs1605.aux_eq_zero_lem_1106 k (ULift.{u} (Fin m)) B _ _ hne'.symm)
    (AuxNs1605.aux_eq_lem_8308 k (ULift.{u} (Fin m)) B (ULift.up j₂))

private theorem eq_of_scheme_sheaf_lem_195 {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : D.ideal W₁ = ⊥) : D.ideal W₂ = ⊥ := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

private theorem ideal_eq_of_scheme_sheaf_lem_5 {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : ∃ f, D.ideal W₂ = Ideal.span ({f} : Set Γ(X, (W₂ : X.Opens)))) :
    ∃ f, D.ideal W₁ = Ideal.span ({f} : Set Γ(X, (W₁ : X.Opens))) := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

theorem finset_eq_of_scheme_sheaf_lem {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : schemeSheafDef_14 p D) (x : X) (hx : x ∈ D.support) :
    ∃ (U : X.Opens) (m : ℕ) (c : AuxNs4495 p U m) (j : Fin m),
      x ∈ U ∧ schemeSheafComapDef_13 D U = c.finsetDef_119 ({j} : Finset (Fin m)) := by
  rw [iff_of_scheme_sheaf_lem_36] at hD
  obtain ⟨h_step_47782, aux_sym_4595⟩ := hD
  have : AlgebraicGeometry.Smooth (D.subschemeι ≫ p) := aux_sym_4595
  obtain ⟨U, m, c, S, hxU, hU, h_step_36136⟩ := finset_eq_of_scheme_sheaf_lem_2 p D x hx
  have h_step_30888 : D.ideal ⟨U, hU⟩ = Ideal.span (c.aux_sym_271 '' (S : Set (Fin m))) :=
    c.ideal_eq_of_sheaf_finset_lem hU D S h_step_36136
  obtain ⟨V, f, hxV, h_step_53745, h_step_4081⟩ := h_step_47782 x
  obtain ⟨g, g', hgg', hxg⟩ := exists_basicOpen_le_affine_inter hU V.2 x ⟨hxU, hxV⟩
  have h_step_45073 : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have h_step_7908 : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
      (D.ideal ⟨U, hU⟩) = D.ideal ⟨X.basicOpen g, h_step_45073⟩ :=
    D.map_ideal_basicOpen ⟨U, hU⟩ g
  have h_step_26873 : D.ideal ⟨X.basicOpen g, h_step_45073⟩ =
      Ideal.span ((fun j : Fin m =>
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.aux_sym_271 j)) ''
          (S : Set (Fin m))) := by
    rw [← h_step_7908, h_step_30888, Ideal.map_span, ← Set.image_comp]
    rfl
  have h_step_12197 : x ∈ X.basicOpen g' := hgg' ▸ hxg
  have aux_sym_5060 := D.map_ideal_basicOpen V g'
  rw [h_step_4081, Ideal.map_span, Set.image_singleton] at aux_sym_5060
  have h_step_50788 : S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty S with rfl | aux_sym_8036
    · exfalso
      have h0 : D.ideal ⟨X.basicOpen g, h_step_45073⟩ = ⊥ := by
        rw [h_step_26873]; simp
      have h_step_51736 : D.ideal (X.affineBasicOpen g') = ⊥ :=
        eq_of_scheme_sheaf_lem_195 D ⟨X.basicOpen g, h_step_45073⟩ (X.affineBasicOpen g') hgg' h0
      have hfzero := Ideal.span_singleton_eq_bot.mp (aux_sym_5060.trans h_step_51736)
      have h_step_38251 : IsLocalization.Away g' Γ(X, X.basicOpen g') :=
        V.2.isLocalization_basicOpen g'
      have aux_sym_8343 : algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f = 0 := hfzero
      obtain ⟨cc, hcc⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers g')
          Γ(X, X.basicOpen g')).mp (show
            algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f =
              algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') 0 by
            rw [aux_sym_8343, map_zero])
      have hz : (cc : Γ(X, (V : X.Opens))) = 0 :=
        (mem_nonZeroDivisors_iff.mp h_step_53745).2 _ (by rw [hcc, mul_zero])
      have hunit : IsUnit (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g')
          (cc : Γ(X, (V : X.Opens)))) :=
        IsLocalization.map_units Γ(X, X.basicOpen g') cc
      rw [hz, map_zero] at hunit
      have aux_sym_3145 : (0 : Γ(X, X.basicOpen g')) = 1 := isUnit_zero_iff.mp hunit
      have h_step_42554 : (0 : X.presheaf.stalk x) = 1 := by
        have hq := congrArg (X.presheaf.germ (X.basicOpen g') x h_step_12197).hom aux_sym_3145
        rwa [map_zero, map_one] at hq
      exact zero_ne_one h_step_42554
    · exact aux_sym_8036
  have h_step_32069 : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂
    by_contra aux_sym_8036
    obtain ⟨h, hI⟩ : ∃ h, D.ideal ⟨X.basicOpen g, h_step_45073⟩ =
        Ideal.span ({h} : Set Γ(X, X.basicOpen g)) :=
      ideal_eq_of_scheme_sheaf_lem_5 D ⟨X.basicOpen g, h_step_45073⟩ (X.affineBasicOpen g') hgg'
        ⟨_, aux_sym_5060.symm⟩
    let h_step_53423 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
      (((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.ringHomDef_81).toAlgebra
    let h_step_9335 : Algebra k Γ(X, X.basicOpen g) :=
      ((((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.ringHomDef_81).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)).toAlgebra
    have h_step_7126 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => by
        rw [MvPolynomial.algebraMap_eq]
        rfl
    let h_step_38804 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
    have h_step_27683 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
      c.mvpoly_lem_263 hU
    have h_step_48922 : IsScalarTower (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h_step_26072 : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
    have h_step_41035 : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
    have h_step_41345 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g)
    have h_step_40667 : ∀ j : Fin m,
        AuxNs1605.aux_sym_271 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j) =
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.aux_sym_271 j) := by
      intro j
      rw [AuxNs1605.aux_lem_19845]
      show (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
          (c.ringHomDef_81 (MvPolynomial.X (ULift.up j))) = _
      rw [c.mvpoly_eq_lem_43]
    have hm1 : AuxNs1605.aux_sym_271 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₁) ∈
        D.ideal ⟨X.basicOpen g, h_step_45073⟩ := by
      rw [h_step_40667, h_step_26873]
      exact Ideal.subset_span ⟨j₁, hj₁, rfl⟩
    have aux_sym_3668 : AuxNs1605.aux_sym_271 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₂) ∈
        D.ideal ⟨X.basicOpen g, h_step_45073⟩ := by
      rw [h_step_40667, h_step_26873]
      exact Ideal.subset_span ⟨j₂, hj₂, rfl⟩
    have aux_sym_3753 : (1 : Γ(X, X.basicOpen g)) ∈ D.ideal ⟨X.basicOpen g, h_step_45073⟩ :=
      mem_of_mvpoly_ideal_lem (D.ideal ⟨X.basicOpen g, h_step_45073⟩) h hI j₁ j₂ aux_sym_8036 hm1 aux_sym_3668
    have htop : D.ideal ⟨X.basicOpen g, h_step_45073⟩ = ⊤ := (Ideal.eq_top_iff_one _).mpr aux_sym_3753
    have hle := le_of_scheme_sheaf_lem_61 D h_step_45073 hxg hx
    rw [htop] at hle
    exact (h_step_45073.primeIdealOf ⟨x, hxg⟩).isPrime.ne_top (top_le_iff.mp hle)
  obtain ⟨j, hj⟩ :=
    Finset.card_eq_one.mp
      (le_antisymm (Finset.card_le_one.mpr h_step_32069) (Finset.card_pos.mpr h_step_50788))
  exact ⟨U, m, c, j, hxU, by rw [h_step_36136, hj]⟩

theorem of_scheme_sheaf_lem_179 {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : schemeSheafDef_14 p D) :
    AuxNs918 p [D] := by
  rw [iff_of_scheme_sheaf_lem_39]
  refine ⟨?_, fun x => ?_⟩
  · intro D' hD'
    simp only [List.mem_singleton] at hD'
    subst hD'
    exact hD
  · by_cases hx : x ∈ D.support
    · obtain ⟨U, m, c, j, hxU, h_step_36136⟩ :=
        finset_eq_of_scheme_sheaf_lem p D hD x hx
      refine ⟨U, hxU, m, c, fun _ => some j, ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        simp only [List.length_singleton] at hi hi'
        omega
      · intro i hi hnone
        simp at hnone
      · intro i hi t ht
        have aux_sym_3332 : t = j := (Option.some.inj ht).symm
        subst aux_sym_3332
        have aux_sym_8999 : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst aux_sym_8999
        simpa using h_step_36136
    · obtain ⟨U, m, hxU, hUW, h_step_32797, hc⟩ :=
        le_of_scheme_lem_46 p x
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
      have htop : schemeSheafComapDef_13 D U = ⊤ := by
        rw [comap_eq_of_scheme_sheaf_lem_196]
        exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hbot
      refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
      · intro i hi i' hi' t ht _
        simp at ht
      · intro i hi _
        have aux_sym_8999 : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst aux_sym_8999
        simpa using htop
      · intro i hi t ht
        simp at ht

end AuxNs6572
