import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmodule4
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Derivation.DerivationIdealRingHomMem
import Reductions.Derivation.DerivationKaehlerMvpolyMem2
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafSubmoduleMem4

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem local_ring_mem_of_ring_hom_lem_2 {R K : Type*} [CommRing R] [IsLocalRing R] [CommRing K]
    (f : R →+* K) (hK : IsField K) [IsLocalHom f] {a b : R} (h : f a = f b) :
    a - b ∈ IsLocalRing.maximalIdeal R := by
  have : Nontrivial K := ⟨hK.exists_pair_ne⟩
  have h0 : f (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' : IsUnit (f (a - b)) := hu.map f
  rw [h0] at hu'
  exact zero_ne_one (isUnit_zero_iff.mp hu')

section AuxNs6103

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem aux_eq_lem_12626 (c : AuxNs4495 p U m) (j : Fin m) :
    U.topIso.hom.hom (c.auxDef_10867 j) = c.aux_sym_271 j :=
  rfl

private theorem eq_of_scheme_lem_140 {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.eq_of_scheme_lem_463 ..

private theorem local_ring_mem_of_scheme_lem_2 {X₁ : Scheme.{u}} (V : X₁.Opens) (y : ↥X₁)
    (hy : y ∈ V) (htop : schemeDef_256 V y hy ∈ (⊤ : (V.toScheme).Opens)) (s : Γ(X₁, V))
    (hs : (X₁.presheaf.germ V y hy).hom s ∈ IsLocalRing.maximalIdeal ↑(X₁.presheaf.stalk y)) :
    (V.toScheme.presheaf.germ ⊤ (schemeDef_256 V y hy) htop).hom (V.topIso.inv.hom s) ∈
      IsLocalRing.maximalIdeal ↑(V.toScheme.presheaf.stalk (schemeDef_256 V y hy)) := by
  have e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V := fun z _ => z.2
  have hy' : schemeDef_256 V y hy ∈ V.ι ⁻¹ᵁ V := hy
  have h_step_13830 : ¬ IsUnit ((X₁.presheaf.germ V y hy).hom s) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs
    exact hs
  have happ : V.topIso.inv = V.ι.app V ≫ V.toScheme.presheaf.map (homOfLE e).op :=
    (eq_of_scheme_lem_140 V e).symm
  have h1 : V.topIso.inv ≫ V.toScheme.presheaf.germ ⊤ (schemeDef_256 V y hy) htop
      = V.ι.app V ≫ V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (schemeDef_256 V y hy) hy' := by
    rw [happ, Category.assoc, TopCat.Presheaf.germ_res]
  have h2 : (V.toScheme.presheaf.germ ⊤ (schemeDef_256 V y hy) htop).hom (V.topIso.inv.hom s)
      = (V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (schemeDef_256 V y hy) hy').hom
          ((V.ι.app V).hom s) := by
    have h := congrArg
      (fun f : Γ(X₁, V) ⟶ V.toScheme.presheaf.stalk (schemeDef_256 V y hy) =>
        CommRingCat.Hom.hom f s) h1
    exact h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h2]
  intro hu
  apply h_step_13830
  have hmem : schemeDef_256 V y hy ∈ V.ι ⁻¹ᵁ (X₁.basicOpen s) := by
    rw [Scheme.preimage_basicOpen]
    exact (V.toScheme.mem_basicOpen ((V.ι.app V).hom s) (schemeDef_256 V y hy) hy').2 hu
  exact (X₁.mem_basicOpen s y hy).1 hmem

theorem of_local_ring_lem_10 {n : ℕ} (c₁ c₂ : AuxNs4495 p U n) (j : Fin n)
    (x : X) (hx : x ∈ U)
    (h_step_40667 : ∀ i : Fin n, i ≠ j → c₁.aux_sym_271 i = c₂.aux_sym_271 i)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x)) :
    auxDef_828 c₁ c₂ x hx := by
  refine of_local_ring_lem_12 c₁ c₂ x hx ?_
  intro i
  by_cases hij : i = j
  · rw [hij]
    have e1 : U.topIso.inv.hom (c₁.aux_sym_271 j) = c₁.auxDef_10867 j :=
      Iso.hom_inv_id_apply U.topIso (c₁.auxDef_10867 j)
    have e2 : U.topIso.inv.hom (c₂.aux_sym_271 j) = c₂.auxDef_10867 j :=
      Iso.hom_inv_id_apply U.topIso (c₂.auxDef_10867 j)
    have h1 := local_ring_mem_of_scheme_lem_2 U x hx (by trivial) (c₁.aux_sym_271 j) hg₁
    have h2 := local_ring_mem_of_scheme_lem_2 U x hx (by trivial) (c₂.aux_sym_271 j) hg₂
    rw [e1] at h1
    rw [e2] at h2
    rw [map_sub]
    exact Submodule.sub_mem _ h1 h2
  · have hc := h_step_40667 i hij
    have h' : U.topIso.inv.hom (U.topIso.hom.hom (c₁.auxDef_10867 i))
        = U.topIso.inv.hom (U.topIso.hom.hom (c₂.auxDef_10867 i)) :=
      congrArg (fun z => U.topIso.inv.hom z) hc
    have h'' : c₁.auxDef_10867 i = c₂.auxDef_10867 i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.auxDef_10867 i)).symm.trans
        (h'.trans (Iso.hom_inv_id_apply U.topIso (c₂.auxDef_10867 i)))
    rw [h'', sub_self, map_zero]
    exact Submodule.zero_mem _

theorem eq_of_finset_lem_35 {n : ℕ} (hU : IsAffineOpen U) (c₁ c₂ : AuxNs4495 p U n)
    (S : Finset (Fin n)) (h : ∀ i ∈ S, c₁.aux_sym_271 i = c₂.aux_sym_271 i) :
    c₁.finsetDef_119 S = c₂.finsetDef_119 S := by
  have h_step_32797 : IsAffine U.toScheme := hU
  have hcf : ∀ i ∈ S,
      (c₁.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n)))
        = (c₂.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n))) := by
    intro i hi
    have h1 := congrArg (fun z : Γ(X, U) => U.topIso.inv.hom z) (h i hi)
    have key : c₁.auxDef_10867 i = c₂.auxDef_10867 i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.auxDef_10867 i)).symm.trans
        (h1.trans (Iso.hom_inv_id_apply U.topIso (c₂.auxDef_10867 i)))
    exact key
  rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.comap_eq_of_scheme_finset_lem_2, scheme_sheaf_of_finset_lem,
    Scheme.IdealSheafData.comap_eq_of_ideal_lem, Scheme.IdealSheafData.comap_eq_of_ideal_lem,
    Ideal.map_span, Ideal.map_span]
  refine congrArg Scheme.IdealSheafData.ofIdealTop (congrArg Ideal.span ?_)
  refine Set.image_congr ?_
  rintro _ ⟨i, hi, rfl⟩
  exact hcf i (Finset.mem_coe.mp hi)

end AuxNs6103

private theorem local_ring_mem_of_ring_hom_lem_3 {A C : Type*} [CommRing A] [CommRing C]
    [IsLocalRing A] [Nontrivial C] (σ : A →+* C) {a : A} (ha : σ a = 0) :
    a ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : IsUnit (σ a) := hu.map σ
  rw [ha] at h1
  exact zero_ne_one (isUnit_zero_iff.mp h1)

private theorem eq_of_scheme_lem_522 {X W : Scheme.{u}} (f g : W ⟶ X) (hfg : f = g)
    (z : ↥W) (x : ↥X) (hf : f.base z = x) (hg : g.base z = x) :
    eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap z := by
  subst hfg
  rfl

private theorem ideal_eq_of_scheme_sheaf_lem_6 {X W : Scheme.{u}} (f : W ⟶ X) (I : X.IdealSheafData)
    (z : ↥W) (x : ↥X) (hfz : f.base z = x) :
    Ideal.map ((f.stalkMap z).hom) (sheafIdealDef I (f.base z))
      = Ideal.map ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm)
          ≫ f.stalkMap z).hom) (sheafIdealDef I x) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]

private theorem eq_of_scheme_lem_120 {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W) (x : ↥X)
    (hfz : f.base z = x) (U : X.Opens) (hxU : x ∈ U) (V : W.Opens) (hzV : z ∈ V)
    (e : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom
        ((X.presheaf.germ U x hxU).hom s)
      = (W.presheaf.germ V z hzV).hom ((f.appLE U V e).hom s) := by
  subst hfz
  have key : X.presheaf.germ U (f.base z) hxU ≫ f.stalkMap z
      = f.appLE U V e ≫ W.presheaf.germ V z hzV := by
    rw [Scheme.Hom.appLE, Category.assoc, W.presheaf.germ_res (homOfLE e) z hzV]
    simp
  have h2 := congrArg (fun t : Γ(X, U) ⟶ W.presheaf.stalk z => CommRingCat.Hom.hom t s) key
  rw [eqToHom_refl, Category.id_comp]
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h2

private theorem local_ring_mem_of_scheme_lem {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W)
    (x : ↥X) (hfz : f.base z = x) {a : ↥(X.presheaf.stalk x)}
    (ha : a ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk x)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom a
      ∈ IsLocalRing.maximalIdeal ↥(W.presheaf.stalk z) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro hu
  exact ha (isUnit_of_map_unit ((f.stalkMap z).hom) a hu)

private theorem eq_of_scheme_lem_322 {X W : Scheme.{u}} (U : X.Opens) (f : W ⟶ X)
    (g : W ⟶ U.toScheme) (hfg : f = g ≫ U.ι) (e : (⊤ : W.Opens) ≤ f ⁻¹ᵁ U)
    (t : Γ(U.toScheme, ⊤)) :
    (f.appLE U ⊤ e).hom (U.topIso.hom.hom t) = (g.appTop).hom t := by
  subst hfg
  have e₀ : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.2
  have e' : (⊤ : W.Opens) ≤ g ⁻¹ᵁ (⊤ : (U.toScheme).Opens) := fun z _ => trivial
  have hcomp : (g ≫ U.ι).appLE U ⊤ e = U.ι.appLE U ⊤ e₀ ≫ g.appLE ⊤ ⊤ e' :=
    (Scheme.Hom.appLE_comp_appLE ..).symm
  have aux_sym_5649 : W.presheaf.map (homOfLE e').op
      = W.presheaf.map (𝟙 (Opposite.op (⊤ : W.Opens))) :=
    AlgebraicGeometry.Scheme.eq_of_scheme_lem_463 ..
  have h_step_21528 : W.presheaf.map (homOfLE e').op = 𝟙 Γ(W, ⊤) := by
    rw [aux_sym_5649, CategoryTheory.Functor.map_id]
  have happ : g.appLE (⊤ : (U.toScheme).Opens) (⊤ : W.Opens) e' = g.appTop := by
    show g.app ⊤ ≫ W.presheaf.map (homOfLE e').op = g.appTop
    rw [h_step_21528]
    exact Category.comp_id _
  rw [hcomp, eq_of_scheme_lem_140 U e₀, happ]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact congrArg ((g.appTop).hom) (Iso.hom_inv_id_apply U.topIso t)

private theorem ideal_le_of_mvpoly_local_ring_lem (aux_sym_2730 : Type u) [Field aux_sym_2730] {ι : Type u} {R : Type u}
    [CommRing R] {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    [Algebra aux_sym_2730 R] [Algebra (MvPolynomial ι aux_sym_2730) R] [IsScalarTower aux_sym_2730 (MvPolynomial ι aux_sym_2730) R]
    [Algebra.FormallyEtale (MvPolynomial ι aux_sym_2730) R]
    (φ φ' : R →+* B) (j : ι) (b : R)
    (hcong : ∀ f : R, φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ c : aux_sym_2730, φ (algebraMap (MvPolynomial ι aux_sym_2730) R (MvPolynomial.C c))
      = φ' (algebraMap (MvPolynomial ι aux_sym_2730) R (MvPolynomial.C c)))
    (aux_sym_8036 : ∀ i : ι, i ≠ j → φ (AuxNs1605.aux_sym_271 aux_sym_2730 ι R i)
      = φ' (AuxNs1605.aux_sym_271 aux_sym_2730 ι R i))
    (hj : φ (AuxNs1605.aux_sym_271 aux_sym_2730 ι R j) + φ b
      = φ' (AuxNs1605.aux_sym_271 aux_sym_2730 ι R j)) :
    (∀ M J : Ideal R, b ∈ M → M * idealDef_67 aux_sym_2730 J ≤ J → Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ aux_sym_1819 : Ideal B, φ b ∈ aux_sym_1819 → ∀ f : R, φ f - φ' f ∈ aux_sym_1819) := by
  classical
  have hD1 : (AuxNs1605.derivationDef_29 aux_sym_2730 ι R j) (AuxNs1605.aux_sym_271 aux_sym_2730 ι R j) = 1 :=
    AuxNs1605.aux_eq_lem_8308 aux_sym_2730 ι R j
  have hD0 : ∀ i : ι, i ≠ j →
      (AuxNs1605.derivationDef_29 aux_sym_2730 ι R j) (AuxNs1605.aux_sym_271 aux_sym_2730 ι R i) = 0 :=
    fun i hi => AuxNs1605.aux_eq_zero_lem_1106 aux_sym_2730 ι R j i (Ne.symm hi)
  have h_step_7549 : ∀ c : aux_sym_2730, (AuxNs1605.derivationDef_29 aux_sym_2730 ι R j)
      (algebraMap (MvPolynomial ι aux_sym_2730) R (MvPolynomial.C c)) = 0 := by
    intro c
    have aux_sym_5060 : algebraMap (MvPolynomial ι aux_sym_2730) R (MvPolynomial.C c) = algebraMap aux_sym_2730 R c := by
      rw [IsScalarTower.algebraMap_apply aux_sym_2730 (MvPolynomial ι aux_sym_2730) R c]
      simp [MvPolynomial.algebraMap_eq]
    rw [aux_sym_5060]
    exact Derivation.map_algebraMap _ c
  have h_step_18435 : ∀ (i : ι) (N : ℕ), 1 ≤ N →
      AuxNs272.derivationRingHomAlgHomDef_16 φ (AuxNs1605.derivationDef_29 aux_sym_2730 ι R j) (φ b) N
          (algebraMap (MvPolynomial ι aux_sym_2730) R (MvPolynomial.X i)) -
        φ' (algebraMap (MvPolynomial ι aux_sym_2730) R (MvPolynomial.X i))
          ∈ IsLocalRing.maximalIdeal B ^ N := by
    intro i N hN
    have aux_sym_8282 : algebraMap (MvPolynomial ι aux_sym_2730) R (MvPolynomial.X i)
        = AuxNs1605.aux_sym_271 aux_sym_2730 ι R i := rfl
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · have hN1 : N = 1 := by omega
      subst hN1
      rw [aux_sym_8282, eq_of_derivation_ring_hom_lem_13,   pow_one]
      rcases eq_or_ne i j with hij | hij
      · subst hij
        have hsub : φ (AuxNs1605.aux_sym_271 aux_sym_2730 ι R i)
            - φ' (AuxNs1605.aux_sym_271 aux_sym_2730 ι R i) = -(φ b) := by
          rw [← hj]; ring
        rw [hsub]
        exact Submodule.neg_mem _ hβ
      · rw [aux_sym_8036 i hij, sub_self]
        exact Submodule.zero_mem _
    · rcases eq_or_ne i j with hij | hij
      · subst hij
        rw [aux_sym_8282, eq_of_derivation_ring_hom_lem_8 φ _ (φ b) N h2 _
            (by rw [hD1]; simp), hD1, map_one, one_mul, hj, sub_self]
        exact Submodule.zero_mem _
      · rw [aux_sym_8282, eq_of_derivation_ring_hom_lem_8 φ _ (φ b) N h2 _
            (by rw [hD0 i hij]; simp), hD0 i hij, map_zero, zero_mul, add_zero,
          aux_sym_8036 i hij, sub_self]
        exact Submodule.zero_mem _
  have hrep := mvpoly_of_derivation_local_ring_lem (k := aux_sym_2730) (ι := ι) φ φ'
    (AuxNs1605.derivationDef_29 aux_sym_2730 ι R j) (φ b) hβ hconst h_step_7549 h_step_18435
  have : Algebra.FormallyUnramified (MvPolynomial ι aux_sym_2730) R := inferInstance
  refine ⟨fun M J h_step_43635 h_step_19980 => ?_, fun aux_sym_1819 h_step_32617 f => ?_⟩
  · exact ideal_le_of_derivation_local_ring_lem (MvPolynomial ι aux_sym_2730) φ φ'
      (AuxNs1605.derivationDef_29 aux_sym_2730 ι R j) (φ b) b J hcong hβ hrep rfl
      (mem_of_derivation_ideal_lem_17 aux_sym_2730 M J (AuxNs1605.derivationDef_29 aux_sym_2730 ι R j) b h_step_19980 h_step_43635)
  · exact mem_of_derivation_ideal_lem_10 (MvPolynomial ι aux_sym_2730) φ φ'
      (AuxNs1605.derivationDef_29 aux_sym_2730 ι R j) (φ b) hcong hβ hrep aux_sym_1819 h_step_32617 f

private theorem ideal_le_of_scheme_local_ring_lem (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : AuxNs4495 p U n) (j : Fin n)
    (x : X) (hx : x ∈ U) [Algebra k ↥(X.presheaf.stalk x)]
    (halg : ∀ a : k, algebraMap k ↥(X.presheaf.stalk x) a = schemeRingHomDef_8 k p x a)
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : ↥(X.presheaf.stalk x) →+* B) (b : ↥(X.presheaf.stalk x))
    (hcong : ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ a : k, φ (schemeRingHomDef_8 k p x a) = φ' (schemeRingHomDef_8 k p x a))
    (aux_sym_8036 : ∀ i : Fin n, i ≠ j → φ ((X.presheaf.germ U x hx).hom (c.aux_sym_271 i))
      = φ' ((X.presheaf.germ U x hx).hom (c.aux_sym_271 i)))
    (hj : φ ((X.presheaf.germ U x hx).hom (c.aux_sym_271 j)) + φ b
      = φ' ((X.presheaf.germ U x hx).hom (c.aux_sym_271 j))) :
    (∀ M J : Ideal ↥(X.presheaf.stalk x), b ∈ M → M * idealDef_67 k J ≤ J →
        Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ aux_sym_1819 : Ideal B, φ b ∈ aux_sym_1819 → ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ aux_sym_1819) := by
  classical
  let h_step_44977 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x) :=
    RingHom.toAlgebra ((X.presheaf.germ U x hx).hom.comp c.ringHomDef_81)
  have h_step_44874 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [MvPolynomial.algebraMap_eq, halg a]
    show schemeRingHomDef_8 k p x a
      = (X.presheaf.germ U x hx).hom (c.ringHomDef_81 (MvPolynomial.C a))
    rw [AuxNs4495.mvpoly_eq_lem_214, eq_of_scheme_lem_80]
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    let h_step_34324 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
    let h_step_52316 : Algebra Γ(X, U) ↥(X.presheaf.stalk x) :=
      (X.presheaf.germ U x hx).hom.toAlgebra
    have : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
        ↥(X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
      c.mvpoly_lem_263 hU
    have : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    have : Algebra.FormallyEtale Γ(X, U) ↥(X.presheaf.stalk x) :=
      Algebra.FormallyEtale.of_isLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    exact Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
      ↥(X.presheaf.stalk x)
  have hcd : ∀ i : Fin n,
      AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) (ULift.up i)
        = (X.presheaf.germ U x hx).hom (c.aux_sym_271 i) := by
    intro i
    show (X.presheaf.germ U x hx).hom (c.ringHomDef_81 (MvPolynomial.X (ULift.up i))) = _
    rw [AuxNs4495.mvpoly_eq_lem_43]
  have hconst' : ∀ a : k,
      φ (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a))
        = φ' (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a)) := by
    intro a
    have hA : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
        (MvPolynomial.C a) = schemeRingHomDef_8 k p x a := by
      show (X.presheaf.germ U x hx).hom (c.ringHomDef_81 (MvPolynomial.C a)) = _
      rw [AuxNs4495.mvpoly_eq_lem_214, eq_of_scheme_lem_80]
    rw [hA, hconst a]
  have hne' : ∀ i : ULift.{u} (Fin n), i ≠ ULift.up j →
      φ (AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i)
        = φ' (AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i) := by
    rintro ⟨i⟩ hi
    have hij : i ≠ j := fun hc => hi (by rw [hc])
    rw [hcd i]
    exact aux_sym_8036 i hij
  have hj' : φ (AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) + φ b
      = φ' (AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) := by
    rw [hcd j]
    exact hj
  exact ideal_le_of_mvpoly_local_ring_lem k φ φ' (ULift.up j) b hcong hβ hconst' hne' hj'

private theorem local_ring_eq_of_scheme_lem (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} {n : ℕ} (c₁ c₂ : AuxNs4495 p U n) (x : X) (hx : x ∈ U)
    (h : auxDef_828 c₁ c₂ x hx) :
    (∀ i : Fin n,
        (auxDef_6919 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 i))
          = (auxDef_9179 c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 i)))
      ∧ (∀ a : k, (auxDef_6919 c₁ c₂ x hx h).hom (schemeRingHomDef_8 k p x a)
          = (auxDef_9179 c₁ c₂ x hx h).hom (schemeRingHomDef_8 k p x a))
      ∧ (∀ a : ↥(X.presheaf.stalk x),
          (auxDef_9179 c₁ c₂ x hx h).hom a - (auxDef_6919 c₁ c₂ x hx h).hom a
            ∈ IsLocalRing.maximalIdeal
                ↥((schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h))) := by
  have hfb : (auxDef_5355 c₁ c₂).base (auxDef_4019 c₁ c₂ x hx h) = x :=
    aux_eq_lem_5088 c₁ c₂ x hx h
  have aux_sym_8090 : (auxDef_2791 c₁ c₂).base (auxDef_4019 c₁ c₂ x hx h) = x :=
    aux_eq_lem_16353 c₁ c₂ x hx h
  have e₁ : (⊤ : (schemeDef_159 c₁ c₂).Opens) ≤ (auxDef_5355 c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.fst c₁.map c₂.map).base z).2
  have e₂ : (⊤ : (schemeDef_159 c₁ c₂).Opens) ≤ (auxDef_2791 c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.snd c₁.map c₂.map).base z).2
  have aux_sym_5369 : ∀ i : Fin n,
      (auxDef_6919 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 i))
        = (auxDef_9179 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 i)) := by
    intro i
    rw [aux_lem_13158, aux_lem_15222,
      eq_of_scheme_lem_120 (auxDef_5355 c₁ c₂) (auxDef_4019 c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (c₁.aux_sym_271 i),
      eq_of_scheme_lem_120 (auxDef_2791 c₁ c₂) (auxDef_4019 c₁ c₂ x hx h) x aux_sym_8090 U hx ⊤
        trivial e₂ (c₂.aux_sym_271 i)]
    have hc₁ : c₁.aux_sym_271 i = U.topIso.hom.hom (c₁.auxDef_10867 i) := rfl
    have hc₂ : c₂.aux_sym_271 i = U.topIso.hom.hom (c₂.auxDef_10867 i) := rfl
    rw [hc₁, hc₂,
      eq_of_scheme_lem_322 U (auxDef_5355 c₁ c₂) (pullback.fst c₁.map c₂.map) rfl e₁
        (c₁.auxDef_10867 i),
      eq_of_scheme_lem_322 U (auxDef_2791 c₁ c₂) (pullback.snd c₁.map c₂.map) rfl e₂
        (c₂.auxDef_10867 i)]
    exact congrArg _ (aux_lem_23305 c₁ c₂ i)
  have aux_sym_10335 : ∀ a : k,
      (auxDef_6919 c₁ c₂ x hx h).hom (schemeRingHomDef_8 k p x a)
        = (auxDef_9179 c₁ c₂ x hx h).hom (schemeRingHomDef_8 k p x a) := by
    intro a
    rw [← eq_of_scheme_lem_80 k p U x hx a, aux_lem_13158,
      aux_lem_15222,
      eq_of_scheme_lem_120 (auxDef_5355 c₁ c₂) (auxDef_4019 c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (schemeRingHomDef_31 k p U a),
      eq_of_scheme_lem_120 (auxDef_2791 c₁ c₂) (auxDef_4019 c₁ c₂ x hx h) x aux_sym_8090 U hx ⊤
        trivial e₂ (schemeRingHomDef_31 k p U a),
      eq_of_scheme_lem_78 k p (auxDef_5355 c₁ c₂) U ⊤ e₁ a,
      eq_of_scheme_lem_78 k p (auxDef_2791 c₁ c₂) U ⊤ e₂ a,
      aux_eq_lem_14078 c₁ c₂]
  refine ⟨aux_sym_5369, aux_sym_10335, ?_⟩
  have h_step_30233 : schemeDef_85 c₁ c₂ x hx h ≫ auxDef_5355 c₁ c₂
      = schemeDef_85 c₁ c₂ x hx h ≫ auxDef_2791 c₁ c₂ := by
    show schemeDef_85 c₁ c₂ x hx h ≫ (pullback.fst c₁.map c₂.map ≫ U.ι)
      = schemeDef_85 c₁ c₂ x hx h ≫ (pullback.snd c₁.map c₂.map ≫ U.ι)
    rw [of_scheme_lem_371, of_scheme_lem_170]
  have hbf : (schemeDef_85 c₁ c₂ x hx h ≫ auxDef_5355 c₁ c₂).base
      (schemeIdealDef_4 (schemeDef_256 U x hx)) = x := hfb
  have hbs : (schemeDef_85 c₁ c₂ x hx h ≫ auxDef_2791 c₁ c₂).base
      (schemeIdealDef_4 (schemeDef_256 U x hx)) = x := aux_sym_8090
  have h_step_43824 := eq_of_scheme_lem_522 (schemeDef_85 c₁ c₂ x hx h ≫ auxDef_5355 c₁ c₂)
    (schemeDef_85 c₁ c₂ x hx h ≫ auxDef_2791 c₁ c₂) h_step_30233
    (schemeIdealDef_4 (schemeDef_256 U x hx)) x hbf hbs
  obtain ⟨σ, hσ⟩ : ∃ σ : (schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h) ⟶
      (Spec (U.toScheme.residueField (schemeDef_256 U x hx))).presheaf.stalk
        (schemeIdealDef_4 (schemeDef_256 U x hx)),
      σ = (schemeDef_85 c₁ c₂ x hx h).stalkMap (schemeIdealDef_4 (schemeDef_256 U x hx)) :=
    ⟨_, rfl⟩
  have h_step_36589 : (schemeDef_85 c₁ c₂ x hx h ≫ auxDef_5355 c₁ c₂).stalkMap
        (schemeIdealDef_4 (schemeDef_256 U x hx))
      = (auxDef_5355 c₁ c₂).stalkMap (auxDef_4019 c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have h_step_39161 : (schemeDef_85 c₁ c₂ x hx h ≫ auxDef_2791 c₁ c₂).stalkMap
        (schemeIdealDef_4 (schemeDef_256 U x hx))
      = (auxDef_2791 c₁ c₂).stalkMap (auxDef_4019 c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have h_step_2030 : auxDef_6919 c₁ c₂ x hx h ≫ σ
      = auxDef_9179 c₁ c₂ x hx h ≫ σ := by
    rw [aux_lem_13158, aux_lem_15222, Category.assoc, Category.assoc,
      ← h_step_36589, ← h_step_39161]
    exact h_step_43824
  intro a
  have hc := congrArg CommRingCat.Hom.hom h_step_2030
  have h0 : σ.hom ((auxDef_6919 c₁ c₂ x hx h).hom a)
      = σ.hom ((auxDef_9179 c₁ c₂ x hx h).hom a) := DFunLike.congr_fun hc a
  refine local_ring_mem_of_ring_hom_lem_3 σ.hom ?_
  rw [map_sub, ← h0, sub_self]

theorem comap_of_scheme_sheaf_lem_89
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (hinv : AuxNs5816 k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : AuxNs4495 p U n) (j : Fin n)
    (h_step_40667 : ∀ i : Fin n, i ≠ j → c₁.aux_sym_271 i = c₂.aux_sym_271 i)
    (x : X) (hx : x ∈ U)
    (h_step_54603 : c₁.aux_sym_271 j ∈ (sheafDef_2 k p I m).ideal ⟨U, hU⟩)
    (h_step_53982 : c₂.aux_sym_271 j ∈ (sheafDef_2 k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (schemeDef_159 c₁ c₂)]
    (h : auxDef_828 c₁ c₂ x hx) :
    sheafIdealDef (I.comap (auxDef_5355 c₁ c₂)) (auxDef_4019 c₁ c₂ x hx h) =
      sheafIdealDef (I.comap (auxDef_2791 c₁ c₂)) (auxDef_4019 c₁ c₂ x hx h) := by
  classical
  obtain ⟨aux_sym_5369, aux_sym_10335, h_step_4047⟩ := local_ring_eq_of_scheme_lem k p c₁ c₂ x hx h
  have h_step_26887 : ∀ a : ↥(X.presheaf.stalk x),
      (auxDef_6919 c₁ c₂ x hx h).hom a - (auxDef_9179 c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (h_step_4047 a)
    rwa [neg_sub] at hneg
  have hfb : (auxDef_5355 c₁ c₂).base (auxDef_4019 c₁ c₂ x hx h) = x :=
    aux_eq_lem_5088 c₁ c₂ x hx h
  have aux_sym_8090 : (auxDef_2791 c₁ c₂).base (auxDef_4019 c₁ c₂ x hx h) = x :=
    aux_eq_lem_16353 c₁ c₂ x hx h
  let h_step_8335 : Algebra k ↥(X.presheaf.stalk x) := auxDef_16 k p x
  have h_step_6379 : IsNoetherianRing
      ↥((schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h)) := inferInstance
  let h_step_8478 : Algebra ℚ ↥((schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((schemeRingHomDef_8 k (auxDef_5355 c₁ c₂ ≫ p) (auxDef_4019 c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have hinv' : sheafDef_2 k p I m * schemeSheafDef_53 k p I ≤ I := hinv
  have h_step_19980 : sheafIdealDef (sheafDef_2 k p I m) x * idealDef_67 k (sheafIdealDef I x)
      ≤ sheafIdealDef I x := by
    have h0 := le_of_sheaf_lem_7 hinv' x
    rw [eq_of_sheaf_lem_50, of_scheme_sheaf_lem_22 k p I x] at h0
    exact h0
  have hM₁ : (X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j)
      ∈ sheafIdealDef (sheafDef_2 k p I m) x :=
    mem_of_sheaf_lem_7 (sheafDef_2 k p I m) x ⟨U, hU⟩ hx h_step_54603
  have hM₂ : (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j)
      ∈ sheafIdealDef (sheafDef_2 k p I m) x :=
    mem_of_sheaf_lem_7 (sheafDef_2 k p I m) x ⟨U, hU⟩ hx h_step_53982
  have aux_sym_4641 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.aux_sym_271 i) = (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 i) :=
    fun i hi => congrArg _ (h_step_40667 i hi)
  have h12 : Ideal.map (auxDef_6919 c₁ c₂ x hx h).hom (sheafIdealDef I x)
      ≤ Ideal.map (auxDef_9179 c₁ c₂ x hx h).hom (sheafIdealDef I x) := by
    have aux_sym_8036 : ∀ i : Fin n, i ≠ j →
        (auxDef_9179 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 i))
          = (auxDef_6919 c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 i)) := by
      intro i hi
      rw [aux_sym_4641 i hi, ← aux_sym_5369 i, aux_sym_4641 i hi]
    have hj' : (auxDef_9179 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j))
        + (auxDef_9179 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j)
              - (X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j))
        = (auxDef_6919 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j)) := by
      rw [map_sub, aux_sym_5369 j]
      ring
    have hβ : (auxDef_9179 c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j)
          - (X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j))
        ∈ IsLocalRing.maximalIdeal
            ↥((schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h)) :=
      local_ring_mem_of_scheme_lem (auxDef_2791 c₁ c₂) (auxDef_4019 c₁ c₂ x hx h) x
        aux_sym_8090 (Submodule.sub_mem _ hg₂ hg₁)
    exact (ideal_le_of_scheme_local_ring_lem k p hU c₁ j x hx (fun _ => rfl)
      (auxDef_9179 c₁ c₂ x hx h).hom (auxDef_6919 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j) - (X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j))
      h_step_4047 hβ (fun a => (aux_sym_10335 a).symm) aux_sym_8036 hj').1
      (sheafIdealDef (sheafDef_2 k p I m) x) (sheafIdealDef I x)
      (Submodule.sub_mem _ hM₂ hM₁) h_step_19980
  have h21 : Ideal.map (auxDef_9179 c₁ c₂ x hx h).hom (sheafIdealDef I x)
      ≤ Ideal.map (auxDef_6919 c₁ c₂ x hx h).hom (sheafIdealDef I x) := by
    have aux_sym_8036 : ∀ i : Fin n, i ≠ j →
        (auxDef_6919 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 i))
          = (auxDef_9179 c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 i)) := by
      intro i hi
      rw [← aux_sym_4641 i hi, aux_sym_5369 i, aux_sym_4641 i hi]
    have hj' : (auxDef_6919 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j))
        + (auxDef_6919 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j)
              - (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j))
        = (auxDef_9179 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j)) := by
      rw [map_sub, ← aux_sym_5369 j]
      ring
    have hβ : (auxDef_6919 c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j)
          - (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j))
        ∈ IsLocalRing.maximalIdeal
            ↥((schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h)) :=
      local_ring_mem_of_scheme_lem (auxDef_5355 c₁ c₂) (auxDef_4019 c₁ c₂ x hx h) x
        hfb (Submodule.sub_mem _ hg₁ hg₂)
    exact (ideal_le_of_scheme_local_ring_lem k p hU c₂ j x hx (fun _ => rfl)
      (auxDef_6919 c₁ c₂ x hx h).hom (auxDef_9179 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j) - (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j))
      h_step_26887 hβ aux_sym_10335 aux_sym_8036 hj').1
      (sheafIdealDef (sheafDef_2 k p I m) x) (sheafIdealDef I x)
      (Submodule.sub_mem _ hM₁ hM₂) h_step_19980
  have key : Ideal.map (auxDef_6919 c₁ c₂ x hx h).hom (sheafIdealDef I x)
      = Ideal.map (auxDef_9179 c₁ c₂ x hx h).hom (sheafIdealDef I x) :=
    le_antisymm h12 h21
  rw [comap_of_scheme_sheaf_lem_79, comap_of_scheme_sheaf_lem_79,
    ideal_eq_of_scheme_sheaf_lem_6 (auxDef_5355 c₁ c₂) I (auxDef_4019 c₁ c₂ x hx h) x hfb,
    ideal_eq_of_scheme_sheaf_lem_6 (auxDef_2791 c₁ c₂) I (auxDef_4019 c₁ c₂ x hx h) x aux_sym_8090]
  exact key

private theorem scheme_eq_lem_74 {X Z : Scheme.{u}} (z : ↥Z) {x₁ x₂ : ↥X}
    (hx : x₁ = x₂) (α : X.presheaf.stalk x₁ ⟶ Z.presheaf.stalk z)
    (β : X.presheaf.stalk x₂ ⟶ Z.presheaf.stalk z)
    (hαβ : α = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hx) ≫ β) :
    Spec.map α ≫ X.fromSpecStalk x₁ = Spec.map β ≫ X.fromSpecStalk x₂ := by
  subst hx
  rw [hαβ, eqToHom_refl, Category.id_comp]

private theorem eq_of_scheme_lem_30 {X Y Z : Scheme.{u}} (h_step_6951 : Z ⟶ Y) (f g : Y ⟶ X) (z : ↥Z)
    (w : ↥Y) (hw : h_step_6951.base z = w) (x : ↥X) (hf : f.base w = x) (hg : g.base w = x)
    (φ₁ φ₂ : X.presheaf.stalk x ⟶ Y.presheaf.stalk w)
    (hφ₁ : φ₁ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w)
    (hφ₂ : φ₂ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap w)
    (ρ : Y.presheaf.stalk w ⟶ Z.presheaf.stalk z)
    (hρ : ρ = eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm) ≫ h_step_6951.stalkMap z)
    (aux_sym_5181 : ∀ a : ↥(X.presheaf.stalk x), ρ.hom (φ₁.hom a) = ρ.hom (φ₂.hom a)) :
    Z.fromSpecStalk z ≫ h_step_6951 ≫ f = Z.fromSpecStalk z ≫ h_step_6951 ≫ g := by
  subst hφ₁
  subst hφ₂
  subst hρ
  subst hw
  subst hf
  have h_step_10145 : f.stalkMap (h_step_6951.base z) ≫ h_step_6951.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm)
          ≫ (g.stalkMap (h_step_6951.base z) ≫ h_step_6951.stalkMap z) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    have ha := aux_sym_5181 a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, eqToHom_refl,
      CommRingCat.hom_id, RingHom.id_apply] at ha ⊢
    exact ha
  have key := scheme_eq_lem_74 (X := X) z hg.symm
    (f.stalkMap (h_step_6951.base z) ≫ h_step_6951.stalkMap z) (g.stalkMap (h_step_6951.base z) ≫ h_step_6951.stalkMap z) h_step_10145
  have L : ∀ u : Y ⟶ X, Z.fromSpecStalk z ≫ h_step_6951 ≫ u
      = Spec.map (u.stalkMap (h_step_6951.base z) ≫ h_step_6951.stalkMap z)
        ≫ X.fromSpecStalk (u.base (h_step_6951.base z)) := by
    intro u
    rw [← Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk h_step_6951 (x := z), Category.assoc,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk u (x := h_step_6951.base z), ← Category.assoc,
      ← Spec.map_comp]
  rw [L f, L g]
  exact key

private theorem eq_zero_of_scheme_sheaf_lem_7 {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (V : Y.affineOpens) {s : Γ(Y, V.1)} (hs : s ∈ J.ideal V) :
    (J.subschemeι.appLE V.1 (J.subschemeι ⁻¹ᵁ V.1) le_rfl).hom s = 0 := by
  have aux_sym_5181 : J.subschemeι.ker = J := Scheme.IdealSheafData.ker_subschemeι ..
  have h2 : s ∈ (J.subschemeι.ker).ideal V := by rw [aux_sym_5181]; exact hs
  have h3 : (J.subschemeι.app V.1).hom s = 0 :=
    RingHom.mem_ker.mp (J.subschemeι.ideal_ker_le V h2)
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, h3, map_zero]

private theorem comap_eq_zero_of_scheme_sheaf_lem {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.IdealSheafData)
    (z : ↥((M.comap f).subscheme)) (w : ↥Y)
    (hw : (M.comap f).subschemeι.base z = w)
    (x : ↥X) (hf : f.base w = x) (U : X.Opens) (hU : IsAffineOpen U) (hxU : x ∈ U)
    (V : Y.Opens) (hV : IsAffineOpen V) (hwV : w ∈ V) (aux_sym_10544 : V ≤ f ⁻¹ᵁ U)
    (s : Γ(X, U)) (hs : s ∈ M.ideal ⟨U, hU⟩) :
    (eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm)
        ≫ (M.comap f).subschemeι.stalkMap z).hom
      ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w).hom
        ((X.presheaf.germ U x hxU).hom s)) = 0 := by
  rw [eq_of_scheme_lem_120 f w x hf U hxU V hwV aux_sym_10544 s]
  have hzV : z ∈ (M.comap f).subschemeι ⁻¹ᵁ V := by
    show (M.comap f).subschemeι.base z ∈ V
    rw [hw]
    exact hwV
  rw [eq_of_scheme_lem_120 (M.comap f).subschemeι z w hw V hwV
      ((M.comap f).subschemeι ⁻¹ᵁ V) hzV le_rfl ((f.appLE U V aux_sym_10544).hom s)]
  have h3 : (f.appLE U V aux_sym_10544).hom s ∈ (M.comap f).ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.comap_mem_of_sheaf_lem M f ⟨U, hU⟩ ⟨V, hV⟩ aux_sym_10544 hs
  rw [eq_zero_of_scheme_sheaf_lem_7 (M.comap f) ⟨V, hV⟩ h3, map_zero]

private theorem eq_of_scheme_local_ring_lem
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : AuxNs4495 p U n) (j : Fin n)
    (h_step_40667 : ∀ i : Fin n, i ≠ j → c₁.aux_sym_271 i = c₂.aux_sym_271 i)
    (x : X) (hx : x ∈ U)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (schemeDef_159 c₁ c₂)]
    (h : auxDef_828 c₁ c₂ x hx)
    (C : CommRingCat.{u})
    (ρ : (schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h) ⟶ C)
    (hv₁ : ρ.hom ((auxDef_6919 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j))) = 0)
    (hv₂ : ρ.hom ((auxDef_6919 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j))) = 0) :
    ∀ a : ↥(X.presheaf.stalk x),
      ρ.hom ((auxDef_6919 c₁ c₂ x hx h).hom a)
        = ρ.hom ((auxDef_9179 c₁ c₂ x hx h).hom a) := by
  classical
  obtain ⟨aux_sym_5369, aux_sym_10335, h_step_4047⟩ := local_ring_eq_of_scheme_lem k p c₁ c₂ x hx h
  have h_step_26887 : ∀ a : ↥(X.presheaf.stalk x),
      (auxDef_6919 c₁ c₂ x hx h).hom a - (auxDef_9179 c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (h_step_4047 a)
    rwa [neg_sub] at hneg
  have hfb : (auxDef_5355 c₁ c₂).base (auxDef_4019 c₁ c₂ x hx h) = x :=
    aux_eq_lem_5088 c₁ c₂ x hx h
  have aux_sym_4641 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.aux_sym_271 i) = (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 i) :=
    fun i hi => congrArg _ (h_step_40667 i hi)
  let h_step_8335 : Algebra k ↥(X.presheaf.stalk x) := auxDef_16 k p x
  have h_step_6379 : IsNoetherianRing
      ↥((schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h)) := inferInstance
  let h_step_8478 : Algebra ℚ ↥((schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((schemeRingHomDef_8 k (auxDef_5355 c₁ c₂ ≫ p) (auxDef_4019 c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have aux_sym_8036 : ∀ i : Fin n, i ≠ j →
      (auxDef_6919 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 i))
        = (auxDef_9179 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 i)) := by
    intro i hi
    rw [← aux_sym_4641 i hi, aux_sym_5369 i, aux_sym_4641 i hi]
  have hj' : (auxDef_6919 c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j))
      + (auxDef_6919 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j)
            - (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j))
      = (auxDef_9179 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j)) := by
    rw [map_sub, ← aux_sym_5369 j]
    ring
  have hβ : (auxDef_6919 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j)
        - (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j))
      ∈ IsLocalRing.maximalIdeal
          ↥((schemeDef_159 c₁ c₂).presheaf.stalk (auxDef_4019 c₁ c₂ x hx h)) :=
    local_ring_mem_of_scheme_lem (auxDef_5355 c₁ c₂) (auxDef_4019 c₁ c₂ x hx h) x
      hfb (Submodule.sub_mem _ hg₁ hg₂)
  have h_step_32617 : (auxDef_6919 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j)
        - (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j)) ∈ RingHom.ker ρ.hom := by
    rw [RingHom.mem_ker, map_sub, map_sub, hv₁, hv₂, sub_zero]
  have hsub := (ideal_le_of_scheme_local_ring_lem k p hU c₂ j x hx (fun _ => rfl)
    (auxDef_6919 c₁ c₂ x hx h).hom (auxDef_9179 c₁ c₂ x hx h).hom
    ((X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j) - (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j))
    h_step_26887 hβ aux_sym_10335 aux_sym_8036 hj').2 (RingHom.ker ρ.hom) h_step_32617
  intro a
  have ha := hsub a
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at ha
  exact ha

theorem comap_of_scheme_sheaf_lem_14
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (h_step_25207 : AuxNs5816 k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : AuxNs4495 p U n) (j : Fin n)
    (h_step_40667 : ∀ i : Fin n, i ≠ j → c₁.aux_sym_271 i = c₂.aux_sym_271 i)
    (x : X) (hx : x ∈ U)
    (h_step_54603 : c₁.aux_sym_271 j ∈ (sheafDef_2 k p I m).ideal ⟨U, hU⟩)
    (h_step_53982 : c₂.aux_sym_271 j ∈ (sheafDef_2 k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (h_step_50211 : x ∈ (sheafDef_2 k p I m).support)
    [IsLocallyNoetherian (schemeDef_159 c₁ c₂)]
    [IsLocallyNoetherian ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subscheme]
    (h : auxDef_828 c₁ c₂ x hx)
    (z : ↥(((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subscheme))
    (hz : ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι.base z =
      auxDef_4019 c₁ c₂ x hx h) :
    (((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι ≫
          auxDef_5355 c₁ c₂ =
      (((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι ≫
          auxDef_2791 c₁ c₂ := by
  classical
  obtain ⟨V₀, h_step_25809, h_step_47763⟩ :=
    AlgebraicGeometry.Scheme.mem_of_scheme_lem_32 (auxDef_4019 c₁ c₂ x hx h)
  have h_step_46320 : auxDef_4019 c₁ c₂ x hx h ∈ (auxDef_5355 c₁ c₂) ⁻¹ᵁ U := by
    show (auxDef_5355 c₁ c₂).base (auxDef_4019 c₁ c₂ x hx h) ∈ U
    rw [aux_eq_lem_5088 c₁ c₂ x hx h]
    exact hx
  obtain ⟨t, h_step_37723, hwt⟩ := h_step_47763.exists_basicOpen_le
    (V := (V₀ ⊓ ((auxDef_5355 c₁ c₂) ⁻¹ᵁ U) : (schemeDef_159 c₁ c₂).Opens))
    ⟨auxDef_4019 c₁ c₂ x hx h, ⟨h_step_25809, h_step_46320⟩⟩ h_step_25809
  have h_step_24819 : IsAffineOpen ((schemeDef_159 c₁ c₂).basicOpen t) := h_step_47763.basicOpen t
  have h_step_29619 : ((schemeDef_159 c₁ c₂).basicOpen t) ≤ (auxDef_5355 c₁ c₂) ⁻¹ᵁ U :=
    fun y hy => (h_step_37723 hy).2
  refine eq_of_scheme_lem_30
    ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι
    (auxDef_5355 c₁ c₂) (auxDef_2791 c₁ c₂) z (auxDef_4019 c₁ c₂ x hx h) hz x
    (aux_eq_lem_5088 c₁ c₂ x hx h) (aux_eq_lem_16353 c₁ c₂ x hx h)
    (auxDef_6919 c₁ c₂ x hx h) (auxDef_9179 c₁ c₂ x hx h)
    (aux_lem_13158 c₁ c₂ x hx h) (aux_lem_15222 c₁ c₂ x hx h) _ rfl ?_
  refine eq_of_scheme_local_ring_lem k p hU c₁ c₂ j h_step_40667 x hx hg₁ hg₂ h _ _ ?_ ?_
  · exact comap_eq_zero_of_scheme_sheaf_lem (auxDef_5355 c₁ c₂) (sheafDef_2 k p I m) z
      (auxDef_4019 c₁ c₂ x hx h) hz x (aux_eq_lem_5088 c₁ c₂ x hx h) U hU hx
      ((schemeDef_159 c₁ c₂).basicOpen t) h_step_24819 hwt h_step_29619 (c₁.aux_sym_271 j) h_step_54603
  · exact comap_eq_zero_of_scheme_sheaf_lem (auxDef_5355 c₁ c₂) (sheafDef_2 k p I m) z
      (auxDef_4019 c₁ c₂ x hx h) hz x (aux_eq_lem_5088 c₁ c₂ x hx h) U hU hx
      ((schemeDef_159 c₁ c₂).basicOpen t) h_step_24819 hwt h_step_29619 (c₂.aux_sym_271 j) h_step_53982

private theorem eq_of_scheme_lem {Y Z : Scheme.{u}} (f : Z ⟶ Y) [IsClosedImmersion f]
    (W : Z.Opens) : ∃ V : Y.Opens, f ⁻¹ᵁ V = W := by
  have hind := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing
  obtain ⟨t, ht, h_step_7602⟩ := hind.isOpen_iff.mp W.2
  exact ⟨⟨t, ht⟩, TopologicalSpace.Opens.ext h_step_7602⟩

private theorem eq_of_scheme_lem_86 {Z Y : Scheme.{u}} {W₀ W' : Z.Opens} (hle : W₀ ≤ W')
    {f g : Z ⟶ Y} (hfg : W'.ι ≫ f = W'.ι ≫ g) : W₀.ι ≫ f = W₀.ι ≫ g := by
  rw [← Scheme.homOfLE_ι _ hle, Category.assoc, hfg, Category.assoc]

theorem finset_comap_eq_of_scheme_lem
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m)
    (hinv : AuxNs5816 k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : AuxNs4495 p U n) (j : Fin n)
    (h_step_40667 : ∀ i : Fin n, i ≠ j → c₁.aux_sym_271 i = c₂.aux_sym_271 i)
    (x : X) (hx : x ∈ U)
    (h_step_54603 : c₁.aux_sym_271 j ∈ (sheafDef_2 k p I m).ideal ⟨U, hU⟩)
    (h_step_53982 : c₂.aux_sym_271 j ∈ (sheafDef_2 k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hsupp : x ∈ (sheafDef_2 k p I m).support)
    [IsLocallyNoetherian (schemeDef_159 c₁ c₂)]
    [IsLocallyNoetherian ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subscheme] :
    ∃ h : auxDef_828 c₁ c₂ x hx,
      ∃ W : (schemeDef_159 c₁ c₂).Opens, auxDef_4019 c₁ c₂ x hx h ∈ W ∧
        (∀ y : ↥(schemeDef_159 c₁ c₂), y ∈ W →
            sheafIdealDef (I.comap (auxDef_5355 c₁ c₂)) y =
              sheafIdealDef (I.comap (auxDef_2791 c₁ c₂)) y) ∧
        schemeSheafComapDef_13 (I.comap (auxDef_5355 c₁ c₂)) W =
          schemeSheafComapDef_13 (I.comap (auxDef_2791 c₁ c₂)) W ∧
        ((((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι ≫
                auxDef_5355 c₁ c₂ =
            (((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι ≫
                auxDef_2791 c₁ c₂) ∧
        ((c₁.finsetDef_119 {j}).comap (pullback.fst c₁.map c₂.map) =
          (c₂.finsetDef_119 {j}).comap (pullback.snd c₁.map c₂.map)) ∧
        ∀ S : Finset (Fin n), j ∉ S → c₁.finsetDef_119 S = c₂.finsetDef_119 S := by
  classical
  have h_step_43093 : auxDef_828 c₁ c₂ x hx :=
    of_local_ring_lem_10 c₁ c₂ j x hx h_step_40667 hg₁ hg₂
  have hst : sheafIdealDef (I.comap (auxDef_5355 c₁ c₂)) (auxDef_4019 c₁ c₂ x hx h_step_43093) =
      sheafIdealDef (I.comap (auxDef_2791 c₁ c₂)) (auxDef_4019 c₁ c₂ x hx h_step_43093) :=
    comap_of_scheme_sheaf_lem_89 k p I hm hinv hU c₁ c₂ j h_step_40667 x hx h_step_54603 h_step_53982 hg₁ hg₂
      h_step_43093
  obtain ⟨W₁, h_step_49028, hW₁⟩ :=
    eq_of_scheme_sheaf_lem_242 (I.comap (auxDef_5355 c₁ c₂)) (I.comap (auxDef_2791 c₁ c₂))
      (auxDef_4019 c₁ c₂ x hx h_step_43093) hst
  have h_step_54710 : auxDef_4019 c₁ c₂ x hx h_step_43093 ∈
      ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).support := by
    have hz : (auxDef_5355 c₁ c₂).base (auxDef_4019 c₁ c₂ x hx h_step_43093) ∈
        (sheafDef_2 k p I m).support := by
      rw [aux_eq_lem_5088 c₁ c₂ x hx h_step_43093]
      exact hsupp
    rw [Scheme.IdealSheafData.support_comap]
    exact hz
  have hrange : auxDef_4019 c₁ c₂ x hx h_step_43093 ∈
      Set.range (((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι.base) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact h_step_54710
  obtain ⟨z, hz⟩ := hrange
  have h_step_30233 := comap_of_scheme_sheaf_lem_14 k p I hm hinv hU c₁ c₂ j h_step_40667 x hx
    h_step_54603 h_step_53982 hg₁ hg₂ hsupp h_step_43093 z hz
  obtain ⟨W', h_step_31334, hW'⟩ :=
    AlgebraicGeometry.spread_out_unique_of_isGermInjective'
      (((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι ≫ auxDef_5355 c₁ c₂)
      (((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι ≫ auxDef_2791 c₁ c₂)
      h_step_30233
  obtain ⟨V, hV⟩ :=
    eq_of_scheme_lem ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι W'
  have h_step_48880 : auxDef_4019 c₁ c₂ x hx h_step_43093 ∈ V := by
    have h1 : z ∈ ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι ⁻¹ᵁ V := by
      rw [hV]
      exact h_step_31334
    have h2 : ((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι.base z ∈ V := h1
    rw [hz] at h2
    exact h2
  have h_step_10145 : ∀ y : ↥(schemeDef_159 c₁ c₂), y ∈ W₁ ⊓ V →
      sheafIdealDef (I.comap (auxDef_5355 c₁ c₂)) y =
        sheafIdealDef (I.comap (auxDef_2791 c₁ c₂)) y := fun y hy => hW₁ y hy.1
  have hle : (((sheafDef_2 k p I m).comap (auxDef_5355 c₁ c₂)).subschemeι ⁻¹ᵁ (W₁ ⊓ V))
      ≤ W' := by
    rw [← hV]
    intro w hw
    exact hw.2
  exact ⟨h_step_43093, W₁ ⊓ V, ⟨h_step_49028, h_step_48880⟩, h_step_10145,
    eq_of_scheme_sheaf_lem_190 _ _ (W₁ ⊓ V) h_step_10145,
    eq_of_scheme_lem_86 hle hW',
    comap_of_finset_lem_2 c₁ c₂ {j},
    fun S hS => eq_of_finset_lem_35 hU c₁ c₂ S (by
      intro i hi
      refine h_step_40667 i ?_
      rintro rfl
      exact hS hi)⟩

end AuxNs6572
