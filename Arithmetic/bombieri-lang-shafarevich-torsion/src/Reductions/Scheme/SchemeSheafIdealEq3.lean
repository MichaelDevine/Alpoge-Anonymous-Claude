import Mathlib
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafMvpoly2
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafIdealEq9
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafIdeal23
import Reductions.Scheme.SchemeSheafSubmoduleSurjective
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq8
import Reductions.Derivation.DerivationMvpolySubmoduleEq
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafIdealBijective
import Reductions.Derivation.DerivationSubmoduleIdeal3
import Reductions.Scheme.SchemeSheafKaehler
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

private theorem eq_of_scheme_sheaf_lem_78 {Y : Scheme.{u}} (A B : Y.IdealSheafData) (V : Y.affineOpens) :
    (A * B).ideal V = A.ideal V * B.ideal V := rfl

private theorem eq_of_scheme_sheaf_lem_389 {Y : Scheme.{u}} (A : Y.IdealSheafData) (n : ℕ)
    (V : Y.affineOpens) : (A ^ n).ideal V = A.ideal V ^ n :=
  congrFun (Scheme.IdealSheafData.ideal_pow A n) V

private theorem sheaf_eq_of_scheme_lem {Y : Scheme.{u}} (V : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal V = ⊤ := by simp

private theorem sheaf_eq_of_scheme_lem_2 {Y : Scheme.{u}} (V : Y.Opens) :
    schemeSheafComapDef_13 (⊤ : Y.IdealSheafData) V = ⊤ := Scheme.IdealSheafData.comap_top _

private theorem le_of_scheme_sheaf_lem_42 {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A ≤ B)
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := h V

private theorem ideal_eq_lem_41 {R S : Type u} [CommRing R] [CommRing S] {F G : Type u}
    [FunLike F R S] [RingHomClass F R S] [FunLike G R S] [RingHomClass G R S]
    (f : F) (g : G) (h : ∀ x, f x = g x) (I : Ideal R) :
    Ideal.map f I = Ideal.map g I := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, h x]
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ← h x]
    exact Ideal.mem_map_of_mem _ hx

private theorem eq_of_scheme_sheaf_lem_108 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {Y : Scheme.{u}} {q q' : Y ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType q] [LocallyOfFiniteType q'] (h : q = q') (P : Y.IdealSheafData) (r : ℕ)
    (I : Y.IdealSheafData) :
    schemeSheafDef_30 k q P r I = schemeSheafDef_30 k q' P r I := by
  subst h
  rfl

theorem comap_le_of_scheme_sheaf_lem_12 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x₁ : ↥X₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ W)
    (a : ℕ) (P K : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((schemeSheafDef_30 k p P a K).comap π).ideal V =
        (schemeSheafDef_30 k (π ≫ p) (P.comap π) a (K.comap π)).ideal V := by
  obtain ⟨⟨V, h_step_24819⟩, hxV, hVU⟩ :
      ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W := by
    apply AlgebraicGeometry.Scheme.le_of_scheme_lem_33
    exact hx₁
  refine ⟨⟨V, h_step_24819⟩, hxV, hVU, ?_⟩
  have : IsOpenImmersion (π ∣_ W) := inferInstance
  have : LocallyOfFiniteType (W.ι ≫ p) := inferInstance
  have : LocallyOfFiniteType ((π ∣_ W) ≫ (W.ι ≫ p)) := inferInstance
  have : LocallyOfFiniteType ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) := inferInstance
  have hq : (π ∣_ W) ≫ (W.ι ≫ p) = (π ⁻¹ᵁ W).ι ≫ (π ≫ p) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hP : (P.comap W.ι).comap (π ∣_ W) = (P.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have hKc : (K.comap W.ι).comap (π ∣_ W) = (K.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e1 : ((schemeSheafDef_30 k p P a K).comap π).comap (π ⁻¹ᵁ W).ι
      = ((schemeSheafDef_30 k p P a K).comap W.ι).comap (π ∣_ W) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e2 : ((schemeSheafDef_30 k p P a K).comap W.ι).comap (π ∣_ W)
      = (schemeSheafDef_30 k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W) := by
    rw [comap_of_sheaf_lem_6 k p W.ι P K a]
  have aux_sym_7858 : (schemeSheafDef_30 k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W)
      = schemeSheafDef_30 k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
          ((K.comap W.ι).comap (π ∣_ W)) :=
    comap_of_sheaf_lem_6 k (W.ι ≫ p) (π ∣_ W) (P.comap W.ι)
      (K.comap W.ι) a
  have aux_sym_755 : schemeSheafDef_30 k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
        ((K.comap W.ι).comap (π ∣_ W))
      = schemeSheafDef_30 k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) := by
    rw [hP, hKc]
    exact eq_of_scheme_sheaf_lem_108 k hq _ _ _
  have aux_sym_6595 : (schemeSheafDef_30 k (π ≫ p) (P.comap π) a (K.comap π)).comap (π ⁻¹ᵁ W).ι
      = schemeSheafDef_30 k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) :=
    comap_of_sheaf_lem_6 k (π ≫ p) (π ⁻¹ᵁ W).ι (P.comap π) (K.comap π) a
  have h_step_7688 : schemeSheafComapDef_13 ((schemeSheafDef_30 k p P a K).comap π) (π ⁻¹ᵁ W)
      = schemeSheafComapDef_13 (schemeSheafDef_30 k (π ≫ p) (P.comap π) a (K.comap π)) (π ⁻¹ᵁ W) :=
    e1.trans (e2.trans (aux_sym_7858.trans (aux_sym_755.trans aux_sym_6595.symm)))
  exact eq_of_scheme_sheaf_lem_309 _ _ ⟨V, h_step_24819⟩ (AuxNs6572.eq_of_scheme_sheaf_lem_325 hVU h_step_7688)

theorem of_scheme_sheaf_lem_10 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (schemeSheafComapDef_18 π Z H)]
    (h_step_52795 : AuxNs3933 p Z (H :: E)) (h_step_29535 : H ≤ Z) (hπ : AuxNs5124 π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      ((schemeSheafDef_30 k p H a K).comap π).ideal V ≤
        (schemeSheafComapDef_21 π Z ^ (c - a) *
            schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) a
              (sheafComapDef_6 π Z K c hπ hK)).ideal V := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
  obtain ⟨aux_sym_7338, h_step_43544, m, c0, S, aH, aux_sym_8030, h_step_1054, h_step_11308, h_step_40605, -, -, -, -⟩ :=
    h_step_52795.finset_option_lt_of_scheme_lem_2 hx₁
  obtain ⟨⟨U, h_step_32797⟩, hxU, h_step_50281⟩ :
      ∃ V : X.affineOpens, π.base x₁ ∈ V.1 ∧ V.1 ≤ aux_sym_7338 := by
    apply AlgebraicGeometry.Scheme.le_of_scheme_lem_33
    exact h_step_43544
  let c1 : AuxNs4495 p U m := c0.aux_decl_105 h_step_50281
  have aux_sym_1266 : schemeSheafComapDef_13 Z U = c1.finsetDef_119 S :=
    eq_of_sheaf_finset_lem_3 h_step_50281 c0 Z S h_step_1054
  have h_step_44283 : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hsS, h_step_49559⟩ := mem_of_scheme_sheaf_lem_11 π c1 S hπ aux_sym_1266 x₁ h_step_44283
  let aux_sym_9577 : AuxNs2135 π c1 S s := schemeSheafFinsetDef_5 π c1 S hπ aux_sym_1266 s hsS
  have h_step_48924 : x₁ ∈ aux_sym_9577.domain := h_step_49559
  obtain ⟨aux_sym_1489, h_step_30568, h_step_28860, h_step_34505⟩ := aux_sym_9577.aux_le_lem_1489 x₁ h_step_48924
  let B : AuxNs2135 π c1 S s := aux_sym_9577.aux_sym_50 aux_sym_1489 h_step_30568
  have hdom : B.domain = aux_sym_1489 := AuxNs2135.aux_eq_lem_14993 aux_sym_9577 aux_sym_1489 h_step_30568
  have h_step_51200 : IsAffineOpen B.domain := by rw [hdom]; exact h_step_28860
  have h_step_27773 : x₁ ∈ B.domain := by rw [hdom]; exact h_step_34505
  have h_step_31911 : schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) B.domain = B.aux_sym_7565.finsetDef_119 {s} :=
    B.eq_of_sheaf_lem_3 Z hsS aux_sym_1266
  have h_step_28985 : (schemeSheafComapDef_21 π Z).ideal ⟨B.domain, h_step_51200⟩
      = Ideal.span {B.aux_sym_7565.aux_sym_271 s} := by
    have h := AuxNs4495.ideal_eq_of_sheaf_finset_lem B.aux_sym_7565 h_step_51200 (schemeSheafComapDef_21 π Z) {s} h_step_31911
    simpa using h
  refine ⟨⟨B.domain, h_step_51200⟩, h_step_27773, ?_⟩
  have aux_sym_5222 : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) B.domain = ⊤ →
      ((schemeSheafDef_30 k p H a K).comap π).ideal ⟨B.domain, h_step_51200⟩ ≤
        (schemeSheafComapDef_21 π Z ^ (c - a) *
            schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) a
              (sheafComapDef_6 π Z K c hπ hK)).ideal ⟨B.domain, h_step_51200⟩ := by
    intro hST
    have h_step_16504 : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) B.domain
        = schemeSheafComapDef_13 (⊤ : X₁.IdealSheafData) B.domain := by
      rw [hST, sheaf_eq_of_scheme_lem_2]
    have h_step_13081 : (schemeSheafDef_9 π Z H).ideal ⟨B.domain, h_step_51200⟩ = ⊤ :=
      (eq_of_scheme_sheaf_lem_309 _ _ ⟨B.domain, h_step_51200⟩ h_step_16504).trans (sheaf_eq_of_scheme_lem _)
    have h1 : (schemeSheafDef_30 k p H a K).ideal ⟨U, h_step_32797⟩ ≤
        (schemeSheafDef_58 k p a K).ideal ⟨U, h_step_32797⟩ :=
      le_of_scheme_sheaf_lem_42 (le_of_scheme_sheaf_lem_80 k p H a K) _
    have h2 : ((schemeSheafDef_30 k p H a K).comap π).ideal ⟨B.domain, h_step_51200⟩ ≤
        ((schemeSheafDef_58 k p a K).comap π).ideal ⟨B.domain, h_step_51200⟩ := by
      rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (schemeSheafDef_30 k p H a K) π
          ⟨U, h_step_32797⟩ ⟨B.domain, h_step_51200⟩ B.fld_2425,
        Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (schemeSheafDef_58 k p a K) π
          ⟨U, h_step_32797⟩ ⟨B.domain, h_step_51200⟩ B.fld_2425]
      exact Ideal.map_mono h1
    have h3 := of_scheme_sheaf_lem_293 k p π Z (H :: E) h_step_52795 hπ
      K c hK a ha
    refine le_trans h2 (le_trans (le_of_scheme_sheaf_lem_42 h3 ⟨B.domain, h_step_51200⟩) (le_of_eq ?_))
    rw [eq_of_scheme_sheaf_lem_78, eq_of_scheme_sheaf_lem_78, of_scheme_sheaf_lem_153, of_scheme_sheaf_lem_181,
      h_step_13081, ideal_eq_lem_58]
  cases h_step_52633 : aH with
  | none =>
      have h_step_5967 : schemeSheafComapDef_13 H U = ⊤ := eq_of_scheme_sheaf_lem_278 H h_step_50281 (h_step_11308 h_step_52633)
      exact aux_sym_5222 (B.eq_of_sheaf_lem_60 Z H h_step_5967)
  | some t =>
      have h_step_5967 : schemeSheafComapDef_13 H U = c1.finsetDef_119 {t} :=
        eq_of_sheaf_finset_lem_3 h_step_50281 c0 H {t} (h_step_40605 t h_step_52633)
      by_cases aux_sym_1270 : t = s
      · subst aux_sym_1270
        exact aux_sym_5222 (B.eq_of_sheaf_lem_29 Z H hsS aux_sym_1266 h_step_5967)
      · have htS : t ∈ S :=
          mem_of_scheme_sheaf_lem_10 h_step_32797 c1 Z H S t h_step_29535 h_step_5967 aux_sym_1266 (π.base x₁) hxU hx₁
        have h_step_49917 : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) B.domain = B.aux_sym_7565.finsetDef_119 {t} :=
          B.eq_of_sheaf_lem_14 Z H hsS aux_sym_1266 t htS aux_sym_1270 h_step_5967
        have h_step_14153 : H.ideal ⟨U, h_step_32797⟩ = Ideal.span {c1.aux_sym_271 t} := by
          have h := AuxNs4495.ideal_eq_of_sheaf_finset_lem c1 h_step_32797 H {t} h_step_5967
          simpa using h
        have h_step_20105 : (schemeSheafDef_9 π Z H).ideal ⟨B.domain, h_step_51200⟩
            = Ideal.span {B.aux_sym_7565.aux_sym_271 t} := by
          have h := AuxNs4495.ideal_eq_of_sheaf_finset_lem B.aux_sym_7565 h_step_51200 (schemeSheafDef_9 π Z H) {t} h_step_49917
          simpa using h
        let aux_sym_1971 : Algebra k Γ(X, U) := schemeDef_172 k p U
        let aux_sym_5550 : Algebra k Γ(X₁, B.domain) := schemeDef_172 k (π ≫ p) B.domain
        have hcomm : ∀ r : k,
            (π.appLE U B.domain B.fld_2425).hom (schemeRingHomDef_31 k p U r)
              = schemeRingHomDef_31 k (π ≫ p) B.domain r :=
          eq_of_scheme_lem_78 k p π U B.domain B.fld_2425
        let φ : Γ(X, U) →ₐ[k] Γ(X₁, B.domain) :=
          { toRingHom := (π.appLE U B.domain B.fld_2425).hom
            commutes' := hcomm }
        have hφ : ∀ x, φ x = (π.appLE U B.domain B.fld_2425).hom x := fun _ => rfl
        have h_step_7642 : ∀ I : Ideal Γ(X, U),
            Ideal.map φ I = Ideal.map (π.appLE U B.domain B.fld_2425).hom I :=
          fun I => ideal_eq_lem_41 φ (π.appLE U B.domain B.fld_2425).hom hφ I
        have h_step_50712 : ∀ i : ULift.{u} (Fin m),
            @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i
              = c1.aux_sym_271 i.down :=
          fun i => AuxNs4495.aux_eq_lem_10288 c1 i.down
        have h_step_52471 : ∀ i : ULift.{u} (Fin m),
            @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.aux_sym_7565.algebra i
              = B.aux_sym_7565.aux_sym_271 i.down :=
          fun i => AuxNs4495.aux_eq_lem_10288 B.aux_sym_7565 i.down
        have h_step_25208 : @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
            (ULift.up t) = c1.aux_sym_271 t := AuxNs4495.aux_eq_lem_10288 c1 t
        have h_step_12094 : @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.aux_sym_7565.algebra (ULift.up t) = B.aux_sym_7565.aux_sym_271 t :=
          AuxNs4495.aux_eq_lem_10288 B.aux_sym_7565 t
        have h_step_21826 : @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.aux_sym_7565.algebra (ULift.up s) = B.aux_sym_7565.aux_sym_271 s :=
          AuxNs4495.aux_eq_lem_10288 B.aux_sym_7565 s
        have aux_sym_7472 : ∀ i ∈ finsetDef_65 m S, i ≠ (ULift.up s : ULift.{u} (Fin m)) →
            φ (@AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              (@AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.aux_sym_7565.algebra i) *
                (@AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.aux_sym_7565.algebra (ULift.up s)) := by
          intro i hi aux_sym_8036
          rw [h_step_50712 i, h_step_52471 i, h_step_52471 (ULift.up s), hφ]
          exact B.aux_lem_7075 i.down (mem_of_finset_lem_40 hi)
            (fun h => aux_sym_8036 (congrArg ULift.up h))
        have aux_sym_6294 : φ (@AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
              (ULift.up s))
            = @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.aux_sym_7565.algebra
              (ULift.up s) := by
          rw [h_step_50712 (ULift.up s), h_step_52471 (ULift.up s), hφ]
          exact B.aux_eq_lem_12226
        have hout : ∀ i ∉ finsetDef_65 m S,
            φ (@AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.aux_sym_7565.algebra i := by
          intro i hi
          rw [h_step_50712 i, h_step_52471 i, hφ]
          exact B.aux_eq_lem_10953 i.down (fun h => hi (mem_of_finset_lem_92 h))
        have hnzd : (@AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.aux_sym_7565.algebra (ULift.up s)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
          rw [h_step_21826]
          exact aux_mem_lem_652 h_step_51200 B.aux_sym_7565 s
        have aux_sym_5952 : Ideal.map φ (K.ideal ⟨U, h_step_32797⟩) ≤
            Ideal.span {(@AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.aux_sym_7565.algebra (ULift.up s)) ^ c} *
              (sheafComapDef_6 π Z K c hπ hK).ideal ⟨B.domain, h_step_51200⟩ := by
          rw [h_step_21826, h_step_7642]
          refine le_of_eq ?_
          rw [← Ideal.span_singleton_pow, ← h_step_28985, ← eq_of_scheme_sheaf_lem_389, ← eq_of_scheme_sheaf_lem_78,
            comap_eq_of_sheaf_lem_7 π Z K c hπ hK]
          exact (Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 K π ⟨U, h_step_32797⟩
            ⟨B.domain, h_step_51200⟩ B.fld_2425).symm
        have key := @AuxNs1605.ideal_le_lem_31 k _ (ULift.{u} (Fin m))
          (Classical.decEq (ULift.{u} (Fin m)))
          Γ(X, U) _ (schemeDef_172 k p U) c1.algebra c1.aux_lem_406
          (c1.mvpoly_lem_263 h_step_32797)
          Γ(X₁, B.domain) _ (schemeDef_172 k (π ≫ p) B.domain) B.aux_sym_7565.algebra
          B.aux_sym_7565.aux_lem_406 (B.aux_sym_7565.mvpoly_lem_263 h_step_51200)
          φ (finsetDef_65 m S) (ULift.up s) _
          aux_sym_7472 aux_sym_6294 hout (mem_of_finset_lem_92 hsS) hnzd (ULift.up t) (mem_of_finset_lem_92 htS)
          (fun h => aux_sym_1270 (congrArg ULift.down h))
          (K.ideal ⟨U, h_step_32797⟩) ((sheafComapDef_6 π Z K c hπ hK).ideal ⟨B.domain, h_step_51200⟩)
          c aux_sym_5952 a ha
        rw [h_step_25208, h_step_21826, h_step_12094, h_step_7642] at key
        rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (schemeSheafDef_30 k p H a K) π
            ⟨U, h_step_32797⟩ ⟨B.domain, h_step_51200⟩ B.fld_2425,
          of_scheme_sheaf_lem_153, h_step_14153, eq_of_scheme_sheaf_lem_78, eq_of_scheme_sheaf_lem_389, h_step_28985,
          of_scheme_sheaf_lem_153, h_step_20105, Ideal.span_singleton_pow]
        exact key

theorem of_scheme_sheaf_lem_139 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (schemeSheafComapDef_18 π Z H)]
    (h_step_52795 : AuxNs3933 p Z (H :: E)) (h_step_29535 : H ≤ Z) (hπ : AuxNs5124 π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
    (schemeSheafDef_30 k p H a K).comap π ≤
      schemeSheafComapDef_21 π Z ^ (c - a) *
        schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) a
          (sheafComapDef_6 π Z K c hπ hK) := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
  refine le_of_scheme_sheaf_lem_88 ?_
  intro y
  by_cases hy : π.base y ∈ Z.support
  · exact of_scheme_sheaf_lem_10 k p π Z H E h_step_52795 h_step_29535 hπ K c hK a ha
      y hy
  · have : IsIso (π ∣_ Z.support.compl) :=
      of_scheme_sheaf_lem_254 hπ Z.support.compl (fun x hx => hx)
    have h_step_4077 : y ∈ π ⁻¹ᵁ Z.support.compl := hy
    obtain ⟨V, hyV, hVW, heq⟩ :=
      comap_le_of_scheme_sheaf_lem_12 k p π Z.support.compl y h_step_4077 a H K
    have h_step_32650 : schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) V.1
        = schemeSheafComapDef_13 (⊤ : X₁.IdealSheafData) V.1 := by
      rw [eq_of_scheme_sheaf_lem_377 π Z V.1 hVW, sheaf_eq_of_scheme_lem_2]
    have h_step_41553 : (schemeSheafComapDef_21 π Z).ideal V = ⊤ :=
      (eq_of_scheme_sheaf_lem_309 _ _ V h_step_32650).trans (sheaf_eq_of_scheme_lem _)
    have h_step_19105 : (schemeSheafDef_9 π Z H).ideal V = (H.comap π).ideal V :=
      eq_of_scheme_sheaf_lem_309 _ _ V
        (comap_eq_of_scheme_sheaf_lem_162 π Z H V.1 hVW)
    have h_step_12231 : (sheafComapDef_6 π Z K c hπ hK).ideal V = (K.comap π).ideal V := by
      have h := congrArg (fun A : X₁.IdealSheafData => A.ideal V)
        (comap_eq_of_sheaf_lem_7 π Z K c hπ hK)
      simp only [eq_of_scheme_sheaf_lem_78, eq_of_scheme_sheaf_lem_389, h_step_41553] at h
      rw [← Ideal.one_eq_top, one_pow, one_mul] at h
      exact h
    have h_step_26588 : (schemeSheafComapDef_21 π Z ^ (c - a) *
          schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) a
            (sheafComapDef_6 π Z K c hπ hK)).ideal V
        = (schemeSheafDef_30 k (π ≫ p) (H.comap π) a (K.comap π)).ideal V := by
      rw [eq_of_scheme_sheaf_lem_78, eq_of_scheme_sheaf_lem_389, h_step_41553, ← Ideal.one_eq_top, one_pow, one_mul,
        of_scheme_sheaf_lem_153, of_scheme_sheaf_lem_153, h_step_19105, h_step_12231]
    exact ⟨V, hyV, le_of_eq (heq.trans h_step_26588.symm)⟩

theorem of_scheme_sheaf_lem_132 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (schemeSheafComapDef_18 π Z H)]
    (h_step_52795 : AuxNs3933 p Z (H :: E)) (h_step_29535 : H ≤ Z) (hπ : AuxNs5124 π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (h_step_10613 : schemeSheafDef_30 k p H a K ≤ Z ^ (c - a)) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
    sheafComapDef_6 π Z (schemeSheafDef_30 k p H a K) (c - a) hπ h_step_10613 ≤
      schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) a
        (sheafComapDef_6 π Z K c hπ hK) := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
  have h_step_20001 : AuxNs5008 (schemeSheafComapDef_21 π Z) := hπ.1
  refine (h_step_20001.pow (c - a)).le_of_sheaf_lem_25 ?_
  rw [comap_eq_of_sheaf_lem_7 π Z (schemeSheafDef_30 k p H a K) (c - a) hπ h_step_10613]
  exact of_scheme_sheaf_lem_139 k p π Z H E h_step_52795 h_step_29535 hπ K c hK
    a ha

end AuxNs6572
