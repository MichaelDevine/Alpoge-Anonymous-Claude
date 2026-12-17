import Mathlib
import Reductions.Scheme.SchemeSheafComapEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafMvpoly2
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Derivation.DerivationMvpolyLinearMapEq
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

private theorem eq_of_scheme_lem_263 {X : Scheme.{u}} {A B : (X.Opens)ᵒᵖ} (f g : A ⟶ B) :
    X.presheaf.map f = X.presheaf.map g := by
  have h : f = g := Quiver.Hom.unop_inj (Subsingleton.elim f.unop g.unop)
  rw [h]

private theorem eq_of_scheme_lem_318 {X : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C D : (X.Opens)ᵒᵖ} (f : R ⟶ X.presheaf.obj A)
    (g : A ⟶ B) (g' : B ⟶ D) (e : A ⟶ C) (e' : C ⟶ D) :
    (f ≫ X.presheaf.map g) ≫ X.presheaf.map g' = f ≫ X.presheaf.map e ≫ X.presheaf.map e' := by
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, eq_of_scheme_lem_263 (g ≫ g') (e ≫ e')]

private theorem le_of_scheme_sheaf_lem_20 {Y : Scheme.{u}} {A B C D : Y.IdealSheafData}
    (h1 : A ≤ B) (h2 : C ≤ D) : A * C ≤ B * D := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_mono (Scheme.IdealSheafData.le_def.mp h1 U)
    (Scheme.IdealSheafData.le_def.mp h2 U)

private theorem le_of_sheaf_lem_24 {Y : Scheme.{u}} (A B : Y.IdealSheafData) :
    A * B ≤ A := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem le_of_scheme_sheaf_lem_100 {Y : Scheme.{u}} (A : Y.IdealSheafData) {i j : ℕ}
    (h : j ≤ i) : A ^ i ≤ A ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  calc A ^ (j + d) = A ^ j * A ^ d := by rw [pow_add]
    _ ≤ A ^ j := le_of_sheaf_lem_24                  _ _

private theorem bijective_of_scheme_lem_4 {Y : Scheme.{u}} (V : Y.Opens)
    (e : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Function.Bijective (V.ι.appLE V ⊤ e).hom := by
  have h : V.ι.appLE V ⊤ e = V.topIso.inv := by
    simp
    exact eq_of_scheme_lem_263 _ _
  rw [h]
  exact ConcreteCategory.bijective_of_isIso _

private theorem eq_of_scheme_sheaf_lem_352 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (V : Y.affineOpens) (h : A.comap (V : Y.Opens).ι = B.comap (V : Y.Opens).ι) :
    A.ideal V = B.ideal V := by
  have : IsAffine (V : Y.Opens).toScheme := V.2
  have e : (⊤ : (V : Y.Opens).toScheme.Opens) ≤ (V : Y.Opens).ι ⁻¹ᵁ (V : Y.Opens) := by simp
  have h1 := A.comap_eq_of_sheaf_lem_13 (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  have h2 := B.comap_eq_of_sheaf_lem_13 (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h, h2] at h1
  have hbij := bijective_of_scheme_lem_4 (V : Y.Opens) e
  have hbot : Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom
      (⊥ : Ideal Γ((V : Y.Opens).toScheme, ⊤)) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hbij.1
  have h3 := congrArg (Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom) h1
  rw [Ideal.comap_map_of_surjective _ hbij.2, Ideal.comap_map_of_surjective _ hbij.2, hbot,
    sup_bot_eq, sup_bot_eq] at h3
  exact h3.symm

private theorem le_of_scheme_lem_81 {X : Scheme.{u}} (x : ↥X) (W : X.Opens)
    (hx : x ∈ W) : ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ W := by
  obtain ⟨U, hU, hxU, hUW⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hx
  exact ⟨⟨U, hU⟩, hxU, hUW⟩

private theorem mem_of_scheme_ideal_lem_5 {Y : Scheme.{u}} (U : Y.affineOpens)
    (f : Γ(Y, U.1)) (J : Ideal Γ(Y, U.1)) (x : Γ(Y, U.1))
    (hx : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
      J.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom) :
    ∃ n : ℕ, f ^ n * x ∈ J := by
  have := U.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen f)) =
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hx
  obtain ⟨⟨⟨y, hy⟩, ⟨m, hm⟩⟩, hxy⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hx
  simp only at hxy
  rw [← map_mul] at hxy
  obtain ⟨⟨c, hc⟩, hcc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hxy
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hc
  refine ⟨b + a, ?_⟩
  simp only at hcc
  have h2 : f ^ (b + a) * x = f ^ b * y := by rw [← hcc]; ring
  rw [h2]
  exact J.mul_mem_left _ hy

theorem le_of_scheme_sheaf_lem_88 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ y : ↥Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧ A.ideal U ≤ B.ideal U) :
    A ≤ B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine of_affine_open_cover (P := fun W : Y.affineOpens => A.ideal W ≤ B.ideal W)
    (fun y : ↥Y => (h y).choose) ?_ U ?_ ?_ ?_
  · rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, (h y).choose_spec.1⟩
  · intro W f hW
    rw [← A.map_ideal_basicOpen W f, ← B.map_ideal_basicOpen W f]
    exact Ideal.map_mono hW
  · intro W s h_step_26873 hs x hxA
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (B.ideal W) (s : Set Γ(Y, W.1)) h_step_26873 x ?_
    rintro ⟨f, hf⟩
    have hmem : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
        (B.ideal W).map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := by
      rw [B.map_ideal_basicOpen W f]
      refine hs ⟨f, Finset.mem_coe.mp hf⟩ ?_
      rw [← A.map_ideal_basicOpen W f]
      exact Ideal.mem_map_of_mem _ hxA
    obtain ⟨n, hn⟩ := mem_of_scheme_ideal_lem_5 W f (B.ideal W) x hmem
    exact ⟨n, by simpa [smul_eq_mul] using hn⟩
  · intro y
    exact (h y).choose_spec.2

theorem le_of_scheme_sheaf_lem_52 (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (n : ℕ) :
    schemeSheafDef_53 k q (F ^ (n + 1) * J) ≤ F ^ n * schemeSheafDef_53 k q J := by
  refine le_trans (le_of_scheme_sheaf_lem_5 k q (F ^ (n + 1)) J) (sup_le ?_ ?_)
  · exact le_of_scheme_sheaf_lem_20 (le_of_scheme_sheaf_lem_100 F (Nat.le_succ n)) le_rfl
  · calc J * schemeSheafDef_53 k q (F ^ (n + 1))
        ≤ J * (F ^ n * schemeSheafDef_53 k q F) :=
          le_of_scheme_sheaf_lem_20 le_rfl (le_of_scheme_sheaf_lem_55 k q F n)
      _ = F ^ n * (J * schemeSheafDef_53 k q F) := mul_left_comm _ _ _
      _ ≤ F ^ n * schemeSheafDef_53 k q J :=
          le_of_scheme_sheaf_lem_20 le_rfl
            (le_trans (le_of_sheaf_lem_24 J (schemeSheafDef_53 k q F))
              (le_of_scheme_sheaf_lem_98 k q J))

theorem le_of_scheme_sheaf_lem_78 (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (m j : ℕ) (hj : j ≤ m) :
    schemeSheafDef_58 k q j (F ^ m * J) ≤ F ^ (m - j) * schemeSheafDef_58 k q j J := by
  revert hj
  induction j with
  | zero =>
    intro _
    rw [eq_of_scheme_sheaf_lem_14, eq_of_scheme_sheaf_lem_14, Nat.sub_zero]
  | succ j ih =>
    intro hj
    have hj' : j ≤ m := Nat.le_of_succ_le hj
    have h1 : m - j = (m - (j + 1)) + 1 := by omega
    rw [eq_of_scheme_sheaf_lem_148, eq_of_scheme_sheaf_lem_148]
    refine le_trans (mono_of_scheme_lem k q (ih hj')) ?_
    rw [h1]
    exact le_of_scheme_sheaf_lem_52 k q F (schemeSheafDef_58 k q j J) (m - (j + 1))

private theorem eq_of_scheme_sheaf_lem_167 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (q q' : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    [LocallyOfFiniteType q'] (hq : q = q') (r : ℕ) (I : X.IdealSheafData) :
    schemeSheafDef_58 k q r I = schemeSheafDef_58 k q' r I := by
  subst hq
  rfl

theorem comap_le_of_scheme_sheaf_lem_21 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ W)
    (j : ℕ) (I : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((schemeSheafDef_58 k p j I).comap π).ideal V =
        (schemeSheafDef_58 k (π ≫ p) j (I.comap π)).ideal V := by
  obtain ⟨V, hxV, hVW⟩ := le_of_scheme_lem_81 x (π ⁻¹ᵁ W) hx
  refine ⟨V, hxV, hVW, ?_⟩
  have hfac : (V : X₁.Opens).ι ≫ π
      = X₁.homOfLE hVW ≫ (AlgebraicGeometry.morphismRestrict π W ≫ W.ι) := by
    rw [morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have : IsOpenImmersion ((V : X₁.Opens).ι ≫ π) := by rw [hfac]; infer_instance
  have : AlgebraicGeometry.Smooth ((V : X₁.Opens).ι ≫ π) := inferInstance
  have hcomp : ∀ A : X.IdealSheafData,
      A.comap ((V : X₁.Opens).ι ≫ π) = (A.comap π).comap (V : X₁.Opens).ι := by
    intro A
    simp [Scheme.IdealSheafData.comap_comp]
  have h_step_45794 : ((V : X₁.Opens).ι ≫ π) ≫ p = (V : X₁.Opens).ι ≫ (π ≫ p) := Category.assoc _ _ _
  have h1 := comap_eq_of_scheme_sheaf_lem_13 k p ((V : X₁.Opens).ι ≫ π) j I
  have h2 := comap_eq_of_scheme_sheaf_lem_13 k (π ≫ p) (V : X₁.Opens).ι j (I.comap π)
  rw [hcomp I] at h1
  rw [eq_of_scheme_sheaf_lem_167 k (((V : X₁.Opens).ι ≫ π) ≫ p)
      ((V : X₁.Opens).ι ≫ (π ≫ p)) h_step_45794 j ((I.comap π).comap (V : X₁.Opens).ι)] at h1
  have key : ((schemeSheafDef_58 k p j I).comap π).comap (V : X₁.Opens).ι
      = (schemeSheafDef_58 k (π ≫ p) j (I.comap π)).comap (V : X₁.Opens).ι := by
    rw [← hcomp (schemeSheafDef_58 k p j I), ← h1]
    exact h2
  exact eq_of_scheme_sheaf_lem_352 V key

theorem of_scheme_sheaf_lem_293 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) (hj : j ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 aux_sym_5944 hπ
    (schemeSheafDef_58 k p j I).comap π ≤
      schemeSheafComapDef_21 π Z ^ (m - j) *
        schemeSheafDef_58 k (π ≫ p) j (sheafComapDef_6 π Z I m hπ hI) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 aux_sym_5944 hπ
  refine le_of_scheme_sheaf_lem_88 ?_
  intro x
  by_cases hxs : π.base x ∈ Z.support
  · obtain ⟨U, hxU, n, c, a, S, -, -, -, hZU⟩ := aux_sym_5944.aux_lem_7012 hxs
    obtain ⟨U₀, h_step_43544, h_step_18178⟩ := le_of_scheme_lem_81 (π.base x) U hxU
    have hle : (U₀ : X.Opens) ≤ U := h_step_18178
    set c₀ := c.aux_decl_105 hle with hc₀
    have h_step_43691 : schemeSheafComapDef_13 Z (U₀ : X.Opens) = c₀.finsetDef_119 S := by
      rw [hc₀]
      exact eq_of_sheaf_finset_lem_3 hle c Z S hZU
    have hx' : x ∈ π ⁻¹ᵁ (U₀ : X.Opens) := h_step_43544
    obtain ⟨s, hs, hxB⟩ := mem_of_scheme_sheaf_lem_11 π c₀ S hπ h_step_43691 x hx'
    set aux_sym_7990 := schemeSheafFinsetDef_5 π c₀ S hπ h_step_43691 s hs with hBc
    obtain ⟨V, hxV, h_step_30568⟩ := le_of_scheme_lem_81 x aux_sym_7990.domain hxB
    refine ⟨V, hxV, ?_⟩
    have h_step_9109 : (V : X₁.Opens) ≤ aux_sym_7990.domain := h_step_30568
    have hVU : (V : X₁.Opens) ≤ π ⁻¹ᵁ (U₀ : X.Opens) := le_trans h_step_9109 aux_sym_7990.fld_2425
    set aux_sym_3048 := aux_sym_7990.aux_sym_7565.aux_decl_105 h_step_9109 with h_step_5169
    have h_step_41329 : ∀ i : Fin n,
        aux_sym_3048.aux_sym_271 i = (X₁.presheaf.map (homOfLE h_step_9109).op).hom (aux_sym_7990.aux_sym_7565.aux_sym_271 i) := by
      intro i
      rw [h_step_5169]
      exact AuxNs4495.eq_of_scheme_lem_239 aux_sym_7990.aux_sym_7565 h_step_9109 i
    have hE : (schemeSheafComapDef_21 π Z).ideal V = Ideal.span {aux_sym_3048.aux_sym_271 s} := by
      have h1 : schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) (V : X₁.Opens) = aux_sym_3048.finsetDef_119 {s} := by
        rw [h_step_5169]
        exact eq_of_sheaf_finset_lem_3 h_step_9109 aux_sym_7990.aux_sym_7565 (schemeSheafComapDef_21 π Z) {s}
          (aux_sym_7990.eq_of_sheaf_lem_3 Z hs h_step_43691)
      have h2 := AuxNs4495.ideal_eq_of_sheaf_finset_lem aux_sym_3048 V.2 (schemeSheafComapDef_21 π Z) {s} h1
      simpa using h2
    have h_step_41926 : ∀ (t : ℕ) (C : X₁.IdealSheafData),
        (schemeSheafComapDef_21 π Z ^ t * C).ideal V = Ideal.span {aux_sym_3048.aux_sym_271 s ^ t} * C.ideal V := by
      intro t C
      rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show (schemeSheafComapDef_21 π Z).ideal V ^ t * C.ideal V
        = Ideal.span {aux_sym_3048.aux_sym_271 s ^ t} * C.ideal V
      rw [hE, Ideal.span_singleton_pow]
    let aux_sym_1971 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, (U₀ : X.Opens)) := c₀.algebra
    let h_step_55734 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X₁, (V : X₁.Opens)) := aux_sym_3048.algebra
    let h_step_24557 : Algebra k Γ(X, (U₀ : X.Opens)) := schemeDef_172 k p (U₀ : X.Opens)
    let aux_sym_9048 : Algebra k Γ(X₁, (V : X₁.Opens)) := schemeDef_172 k (π ≫ p) (V : X₁.Opens)
    have h_step_42345 := c₀.aux_lem_406
    have h_step_6130 := aux_sym_3048.aux_lem_406
    have h_step_43391 := c₀.mvpoly_lem_263 U₀.2
    have h_step_12586 := aux_sym_3048.mvpoly_lem_263 V.2
    let h_step_17154 : Γ(X, (U₀ : X.Opens)) →ₐ[k] Γ(X₁, (V : X₁.Opens)) :=
      { (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom with
        commutes' := fun a => eq_of_scheme_lem_78 k p π _ _ hVU a }
    have hφ : ∀ y : Γ(X, (U₀ : X.Opens)), h_step_17154 y
        = (X₁.presheaf.map (homOfLE h_step_9109).op).hom
            ((π.appLE (U₀ : X.Opens) aux_sym_7990.domain aux_sym_7990.fld_2425).hom y) := by
      intro y
      show (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom y = _
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    have aux_sym_5060 : ∀ J : Ideal Γ(X, (U₀ : X.Opens)),
        Ideal.map h_step_17154 J
          = Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom J := fun J => rfl
    have h_step_50712 : ∀ i : ULift.{u} (Fin n),
        @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ aux_sym_1971 i
          = c₀.aux_sym_271 i.down := by
      rintro ⟨i⟩
      exact c₀.aux_eq_lem_10288 i
    have h_step_55809 : ∀ i : ULift.{u} (Fin n),
        @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_55734 i
          = aux_sym_3048.aux_sym_271 i.down := by
      rintro ⟨i⟩
      exact aux_sym_3048.aux_eq_lem_10288 i
    have h_step_21653 :
        @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_55734
          (ULift.up s) = aux_sym_3048.aux_sym_271 s := aux_sym_3048.aux_eq_lem_10288 s
    have aux_sym_7472 : ∀ i ∈ finsetDef_65 n S, i ≠ (ULift.up s : ULift.{u} (Fin n)) →
        h_step_17154 (@AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ aux_sym_1971 i)
          = @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_55734 i *
            @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_55734
              (ULift.up s) := by
      intro i hi his
      have h_step_55452 : i.down ≠ s := fun hh => his (ULift.ext i (ULift.up s) hh)
      have hmem : i.down ∈ S := mem_of_finset_lem_40 hi
      rw [h_step_50712 i, h_step_55809 i, h_step_21653]
      rw [hφ, aux_sym_7990.aux_lem_7075 i.down hmem h_step_55452, map_mul, h_step_41329, h_step_41329]
    have aux_sym_9897 : h_step_17154 (@AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ aux_sym_1971
          (ULift.up s))
        = @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_55734
            (ULift.up s) := by
      rw [h_step_50712 (ULift.up s), h_step_21653]
      rw [hφ, aux_sym_7990.aux_eq_lem_12226, h_step_41329]
    have hout : ∀ i ∉ finsetDef_65 n S,
        h_step_17154 (@AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ aux_sym_1971 i)
          = @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_55734 i := by
      intro i hi
      have aux_sym_8526 : i.down ∉ S := fun hh => hi ((iff_of_finset_lem_9 S i).mpr hh)
      rw [h_step_50712 i, h_step_55809 i]
      rw [hφ, aux_sym_7990.aux_eq_lem_10953 i.down aux_sym_8526, h_step_41329]
    have h_step_53037 : (ULift.up s : ULift.{u} (Fin n)) ∈ finsetDef_65 n S := mem_of_finset_lem_92 hs
    have hnzd : @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_55734
        (ULift.up s) ∈ nonZeroDivisors Γ(X₁, (V : X₁.Opens)) := by
      rw [h_step_21653]
      exact aux_mem_lem_652 V.2 aux_sym_3048 s
    have aux_sym_5952 : Ideal.map h_step_17154 (I.ideal U₀) ≤
        Ideal.span {(@AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_55734
          (ULift.up s)) ^ m} * (sheafComapDef_6 π Z I m hπ hI).ideal V := by
      have h1 : Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom (I.ideal U₀)
          ≤ (I.comap π).ideal V :=
        I.comap_le_of_sheaf_lem_3 π U₀ V hVU
      rw [← comap_eq_of_sheaf_lem_7 π Z I m hπ hI,
        h_step_41926 m (sheafComapDef_6 π Z I m hπ hI)] at h1
      rw [h_step_21653, aux_sym_5060]
      exact h1
    have h_step_35653 := AuxNs1605.ideal_le_lem_3 k (ULift.{u} (Fin n))
      Γ(X, (U₀ : X.Opens)) Γ(X₁, (V : X₁.Opens)) h_step_17154 (finsetDef_65 n S) (ULift.up s)
      aux_sym_7472 aux_sym_9897 hout h_step_53037 hnzd (I.ideal U₀) ((sheafComapDef_6 π Z I m hπ hI).ideal V) m aux_sym_5952 j hj
    rw [h_step_21653] at h_step_35653
    rw [(schemeSheafDef_58 k p j I).comap_eq_of_sheaf_lem_13 π U₀ V hVU,
      of_scheme_sheaf_lem_181,
      h_step_41926 (m - j) (schemeSheafDef_58 k (π ≫ p) j (sheafComapDef_6 π Z I m hπ hI)),
      of_scheme_sheaf_lem_181, ← aux_sym_5060]
    exact h_step_35653
  · have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
      aux_lem_20851 X X₁ π Z hπ
    have hx : x ∈ π ⁻¹ᵁ Z.support.compl := by exact hxs
    obtain ⟨V, hxV, hVW, heq⟩ :=
      comap_le_of_scheme_sheaf_lem_21 k p π Z.support.compl x hx j I
    refine ⟨V, hxV, ?_⟩
    rw [heq]
    have h2 := le_of_scheme_sheaf_lem_78 k (π ≫ p) (schemeSheafComapDef_21 π Z)
      (sheafComapDef_6 π Z I m hπ hI) m j hj
    rw [comap_eq_of_sheaf_lem_7 π Z I m hπ hI] at h2
    exact Scheme.IdealSheafData.le_def.mp h2 V

theorem le_of_scheme_sheaf_lem_91 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I : X.IdealSheafData) (E : List X.IdealSheafData) (aux_sym_5944 : AuxNs3933 p Z E) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) :
    schemeSheafDef_58 k p j I ≤ Z ^ (m - j) :=
  le_of_scheme_sheaf_lem_56 p Z (schemeSheafDef_58 k p j I) E aux_sym_5944 (m - j)
    (Set.Subset.trans (subset_of_scheme_sheaf_lem_15 Z I m hI)
      (subset_of_scheme_sheaf_lem_4 k p I j m))

end AuxNs6572
