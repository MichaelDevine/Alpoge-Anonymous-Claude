import Mathlib
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Kaehler.KaehlerMvpolyMatrixLe
import Reductions.Derivation.DerivationKaehlerMvpoly
import Reductions.Derivation.DerivationKaehlerMatrix
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

open scoped TensorProduct

namespace AuxNs6572

private theorem eq_of_scheme_lem_100 {X : Scheme.{u}} {A B : X.Opens} (f g : B ⟶ A) :
    X.presheaf.map f.op = X.presheaf.map g.op := by
  rw [Subsingleton.elim f g]

private theorem ring_hom_eq_of_scheme_lem_9 {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.hom.hom).comp (U.topIso.inv.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]

private theorem ring_hom_eq_of_scheme_lem_5 {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.inv.hom).comp (U.topIso.hom.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]

private theorem scheme_eq_lem_94 {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    Scheme.Hom.appLE U.ι U ⊤ h = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  exact eq_of_scheme_lem_100 _ _

private theorem scheme_ring_hom_eq_lem {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    (U.topIso.hom.hom).comp ((Scheme.Hom.appLE U.ι U ⊤ h).hom) = RingHom.id _ := by
  rw [scheme_eq_lem_94]
  exact ring_hom_eq_of_scheme_lem_9 U

private theorem kaehler_det_eq_of_sum_lem {k : Type*} {S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι S (KaehlerDifferential k S))
    (y : ι → S) (hb : ∀ i, b i = KaehlerDifferential.D k S (y i))
    (i0 : ι) (z : S) (a : ι → S)
    (hz : KaehlerDifferential.D k S z = ∑ i, a i • b i) :
    b.det (fun i => KaehlerDifferential.D k S (Function.update y i0 z i)) = a i0 := by
  have h_step_47478 : b.toMatrix (fun i => KaehlerDifferential.D k S (Function.update y i0 z i))
      = Matrix.updateCol (1 : Matrix ι ι S) i0 a := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Matrix.updateCol_apply]
    by_cases hj : j = i0
    · subst hj
      rw [if_pos rfl, Function.update_self, hz]
      simp [Finsupp.single_apply]
    · rw [if_neg hj, Function.update_of_ne hj, ← hb, Matrix.one_apply]
      simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  rw [Module.Basis.det_apply, h_step_47478, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

section h_step_27432

private theorem local_ring_ne_zero_lem_4 {A : Type*} [CommRing A] [IsLocalRing A]
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (aux_sym_2090 : a ∉ IsLocalRing.maximalIdeal A ^ 2) :
    (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A)) ≠ 0 := by
  intro h
  apply aux_sym_2090
  have aux_sym_5181 : IsLocalRing.maximalIdeal A ≤ LinearMap.ker
      (LinearMap.toSpanSingleton A
        (↥(IsLocalRing.maximalIdeal A) →ₗ[A] (IsLocalRing.maximalIdeal A).Cotangent)
        (Ideal.toCotangent (IsLocalRing.maximalIdeal A))) := by
    intro b hb
    rw [LinearMap.mem_ker]
    ext y
    have hy : ((b • y : ↥(IsLocalRing.maximalIdeal A)) : A) ∈
        IsLocalRing.maximalIdeal A ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul hb y.2
    have h0 : (Ideal.toCotangent (IsLocalRing.maximalIdeal A)) (b • y) = 0 :=
      (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal A) (b • y)).mpr hy
    rw [map_smul] at h0
    show b • (Ideal.toCotangent (IsLocalRing.maximalIdeal A)) y = 0
    exact h0
  have h' : (1 : A ⧸ IsLocalRing.maximalIdeal A) ⊗ₜ[A]
      (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A)) = 0 := h
  have key := congrArg (TensorProduct.lift
      (Submodule.liftQ (IsLocalRing.maximalIdeal A) _ aux_sym_5181)) h'
  rw [TensorProduct.lift.tmul, map_zero] at key
  have h1 : (Submodule.liftQ (IsLocalRing.maximalIdeal A)
      (LinearMap.toSpanSingleton A
        (↥(IsLocalRing.maximalIdeal A) →ₗ[A] (IsLocalRing.maximalIdeal A).Cotangent)
        (Ideal.toCotangent (IsLocalRing.maximalIdeal A))) aux_sym_5181)
      (1 : A ⧸ IsLocalRing.maximalIdeal A)
      = Ideal.toCotangent (IsLocalRing.maximalIdeal A) := by
    have e1 : (1 : A ⧸ IsLocalRing.maximalIdeal A) = Submodule.Quotient.mk (1 : A) := rfl
    rw [e1, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
  rw [h1] at key
  exact (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal A) ⟨a, ha⟩).mp key

theorem kaehler_lin_indep_lem_4
    (k : Type*) (A : Type*) [CommRing k] [CommRing A] [Algebra k A] [IsLocalRing A]
    [IsNoetherianRing A] [Algebra.FormallySmooth k A]
    [Module.Free A (KaehlerDifferential k A)] [Module.Finite A (KaehlerDifferential k A)]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (aux_sym_2090 : a ∉ IsLocalRing.maximalIdeal A ^ 2) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun _ : Fin 1 =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
  have key : LinearIndependent (IsLocalRing.ResidueField A)
      (fun _ : Fin 1 => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    rcases smul_eq_zero.mp hg with aux_sym_6647 | aux_sym_6647
    · rw [Subsingleton.elim i 0]
      exact aux_sym_6647
    · exact absurd aux_sym_6647 (local_ring_ne_zero_lem_4 a ha aux_sym_2090)
  exact kaehler_lin_indep_of_ideal_lem k A
    (fun _ : Fin 1 => (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A))) key

end h_step_27432

section Geometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))

theorem iff_of_sheaf_lem_4 {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : AuxNs4495 p U n) (j : Fin n) (J : X.IdealSheafData) :
    c.finsetDef_119 {j} ≤ schemeSheafComapDef_13 J U ↔ c.aux_sym_271 j ∈ J.ideal ⟨U, hU⟩ := by
  have : IsAffine (↑U : Scheme.{u}) := hU
  have htop : IsAffineOpen (⊤ : (↑U : Scheme.{u}).Opens) := isAffineOpen_top _
  obtain ⟨t, h_step_40009⟩ : ∃ t : Γ((↑U : Scheme.{u}), ⊤), t = (c.map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := ⟨_, rfl⟩
  have h_step_40667 : c.aux_sym_271 j = U.topIso.hom.hom t := by rw [h_step_40009]; rfl
  rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, scheme_sheaf_of_finset_lem, comap_eq_of_scheme_sheaf_lem_196,
    Scheme.IdealSheafData.comap_eq_of_ideal_lem]
  simp only [Ideal.map_span, Set.image_singleton, Finset.coe_singleton]
  rw [← h_step_40009]
  constructor
  · intro h
    have h2 := h ⟨⊤, htop⟩
    rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J U.ι ⟨U, hU⟩ ⟨⊤, htop⟩ (by simp),
      Scheme.IdealSheafData.eq_of_scheme_ideal_lem_7] at h2
    have ht := h2 (Ideal.mem_span_singleton_self t)
    have h_step_8116 := Ideal.mem_map_of_mem (U.topIso.hom.hom) ht
    rw [Ideal.map_map, scheme_ring_hom_eq_lem U (by simp), Ideal.map_id] at h_step_8116
    rw [h_step_40667]
    exact h_step_8116
  · intro h V
    rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J U.ι ⟨U, hU⟩ V (by simp),
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.span_le, Set.singleton_subset_iff]
    have h_step_49119 : Scheme.Hom.appLE U.ι U (V : (↑U : Scheme.{u}).Opens) (by simp)
        = U.topIso.inv ≫ (↑U : Scheme.{u}).presheaf.map
          (homOfLE (le_top : (V : (↑U : Scheme.{u}).Opens) ≤ ⊤)).op := by
      rw [← scheme_eq_lem_94 U (by simp), Scheme.Hom.appLE_map]
    rw [h_step_49119, CommRingCat.hom_comp, ← Ideal.map_map]
    refine Ideal.mem_map_of_mem _ ?_
    have e2 : U.topIso.inv.hom (c.aux_sym_271 j) = t := by
      rw [h_step_40667]
      exact DFunLike.congr_fun (ring_hom_eq_of_scheme_lem_5 U) t
    rw [← e2]
    exact Ideal.mem_map_of_mem _ h

variable [LocallyOfFiniteType p]

def sheafDef_23 (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : AuxNs4495 p U n) (j : Fin n) : Prop :=
  c.finsetDef_119 {j} ≤ schemeSheafComapDef_13 (sheafDef_2 k p I m) U

theorem iff_of_sheaf_lem_12 (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : AuxNs4495 p U n) (j : Fin n) :
    sheafDef_23 k p I m c j ↔
      c.finsetDef_119 {j} ≤ schemeSheafComapDef_13 (sheafDef_2 k p I m) U :=
  Iff.rfl

theorem iff_of_sheaf_lem_15 (I : X.IdealSheafData) {U : X.Opens} {n : ℕ}
    (c : AuxNs4495 p U n) (j : Fin n) :
    sheafDef_23 k p I 1 c j ↔ c.finsetDef_119 {j} ≤ schemeSheafComapDef_13 I U := by
  rw [iff_of_sheaf_lem_12, eq_of_sheaf_lem_17 k p I]

theorem iff_of_sheaf_lem_14 (I : X.IdealSheafData) (m : ℕ) {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : AuxNs4495 p U n) (j : Fin n) :
    sheafDef_23 k p I m c j ↔ c.aux_sym_271 j ∈ (sheafDef_2 k p I m).ideal ⟨U, hU⟩ :=
  iff_of_sheaf_lem_4 k p hU c j (sheafDef_2 k p I m)

variable [CharZero k] [AlgebraicGeometry.Smooth p]

theorem mem_of_sheaf_lem_2 (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : x ∈ aux_sym_2398 I m) :
    x ∈ (sheafDef_2 k p I m).support := by
  have h := eq_of_scheme_sheaf_lem_42 k p I hm
  have hx' : x ∈ ((schemeSheafDef_58 k p (m - 1) I).support : Set X) := by
    rw [h]; exact hx
  exact hx'

theorem eq_of_sheaf_lem_56 (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) {x : X}
    (hx : aux_sym_9990 I x = (m : ℕ∞)) :
    aux_sym_9990 (sheafDef_2 k p I m) x = (1 : ℕ∞) := by
  have h := eq_of_scheme_sheaf_lem_290 k p I x hx (Nat.sub_le m 1)
  rw [eq_of_sheaf_lem_46, h, show m - (m - 1) = 1 from by omega, Nat.cast_one]

theorem local_ring_le_of_sheaf_lem (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : aux_sym_9990 I x = (m : ℕ∞)) :
    sheafIdealDef (sheafDef_2 k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  have h1 : aux_sym_9990 (sheafDef_2 k p I m) x = (1 : ℕ∞) :=
    eq_of_sheaf_lem_56 k p I hm hx
  have h2 := (local_ring_iff_of_sheaf_lem_2 (sheafDef_2 k p I m) x 1).mp (by rw [Nat.cast_one, h1])
  rw [pow_one] at h2
  exact h2

theorem local_ring_mem_of_sheaf_lem_2 (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : aux_sym_9990 I x = (m : ℕ∞)) {U : X.Opens} (hU : IsAffineOpen U)
    (hxU : x ∈ U) :
    ∃ s ∈ (sheafDef_2 k p I m).ideal ⟨U, hU⟩,
      (X.presheaf.germ U x hxU).hom s ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
        (X.presheaf.germ U x hxU).hom s ∉
          IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ^ 2 := by
  have h1 : aux_sym_9990 (sheafDef_2 k p I m) x = (1 : ℕ∞) :=
    eq_of_sheaf_lem_56 k p I hm hx
  have hle : sheafIdealDef (sheafDef_2 k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) :=
    local_ring_le_of_sheaf_lem k p I hm hx
  have aux_sym_5060 : sheafIdealDef (sheafDef_2 k p I m) x =
      Ideal.map (X.presheaf.germ U x hxU).hom ((sheafDef_2 k p I m).ideal ⟨U, hU⟩) :=
    ideal_eq_of_sheaf_lem_2 _ x ⟨U, hU⟩ hxU
  by_contra hno
  push Not at hno
  have h2 : sheafIdealDef (sheafDef_2 k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ^ 2 := by
    rw [aux_sym_5060, Ideal.map_le_iff_le_comap]
    intro s hs
    simp only [Ideal.mem_comap]
    exact hno s hs (hle (mem_of_sheaf_lem_7 _ x ⟨U, hU⟩ hxU hs))
  have h3 := (local_ring_iff_of_sheaf_lem_2 (sheafDef_2 k p I m) x 2).mpr h2
  rw [h1] at h3
  simp at h3

theorem local_ring_mem_of_sheaf_lem (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) (x : X)
    (hx : aux_sym_9990 I x = (m : ℕ∞)) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hxU : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n)
      (j : Fin n),
      sheafDef_23 k p I m c j ∧
        (X.presheaf.germ U x hxU).hom (c.aux_sym_271 j) ∈
          IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  classical
  obtain ⟨U, n, hxU, hU, ⟨c⟩⟩ := aux_lem_10964 p x
  obtain ⟨s, hs, hs1, aux_sym_4074⟩ :=
    local_ring_mem_of_sheaf_lem_2 k p I hm hx hU hxU
  let h_step_4661 : Algebra k Γ(X, U) := schemeDef_172 k p U
  let h_step_23482 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.aux_lem_406
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.mvpoly_lem_263 hU
  let h_step_55773 : Algebra k ↑(X.presheaf.stalk x) := auxDef_16 k p x
  let h_step_24656 : Algebra Γ(X, U) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) ↑(X.presheaf.stalk x) :=
    of_scheme_alg_hom_lem_9 k p U x hxU (alg_hom_eq_of_scheme_lem_2 k p U)
      (alg_hom_eq_of_scheme_lem_4 k p x) rfl
  have : IsNoetherianRing ↑(X.presheaf.stalk x) := of_scheme_lem_137 k p x
  have : Algebra.FormallySmooth k ↑(X.presheaf.stalk x) := of_scheme_lem_486 k p x
  have : Module.Finite ↑(X.presheaf.stalk x) (KaehlerDifferential k ↑(X.presheaf.stalk x)) :=
    of_scheme_lem_236 k p x
  have : Module.Free ↑(X.presheaf.stalk x) (KaehlerDifferential k ↑(X.presheaf.stalk x)) :=
    of_scheme_lem_176 k p x
  let h_step_53356 : Algebra k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    ((IsLocalRing.residue ↑(X.presheaf.stalk x)).comp (schemeRingHomDef_8 k p x)).toAlgebra
  have : IsScalarTower k ↑(X.presheaf.stalk x)
      (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    local_ring_of_scheme_alg_hom_lem k p x rfl
  have hli := kaehler_lin_indep_lem_4 k ↑(X.presheaf.stalk x)
    ((X.presheaf.germ U x hxU).hom s) hs1 aux_sym_4074
  have aux_sym_8036 : (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) ⊗ₜ[↑(X.presheaf.stalk x)]
      KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        ((X.presheaf.germ U x hxU).hom s) ≠ 0 := hli.ne_zero 0
  obtain ⟨a, ha⟩ : ∃ a : ULift.{u} (Fin n) → Γ(X, U), ∀ i,
      a i = (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, U)).repr
        (KaehlerDifferential.D k Γ(X, U) s) i := ⟨_, fun i => rfl⟩
  have h_step_24246 : KaehlerDifferential.D k Γ(X, U) s
      = ∑ i, a i • (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, U) i) := by
    have h := (Module.Basis.sum_repr
      (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, U))
      (KaehlerDifferential.D k Γ(X, U) s)).symm
    simpa only [← ha] using h
  have hex : ∃ i : ULift.{u} (Fin n), IsUnit ((X.presheaf.germ U x hxU).hom (a i)) := by
    by_contra hcon
    push Not at hcon
    apply aux_sym_8036
    show (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) ⊗ₜ[↑(X.presheaf.stalk x)]
      KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        (algebraMap Γ(X, U) ↑(X.presheaf.stalk x) s) = 0
    have h0 : KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        (algebraMap Γ(X, U) ↑(X.presheaf.stalk x) s)
        = ∑ i, (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
            (a i • (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, U) i)) := by
      rw [← KaehlerDifferential.map_D k k Γ(X, U) ↑(X.presheaf.stalk x) s, h_step_24246, map_sum]
    rw [h0, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
        (a i • (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, U) i))
        = ((X.presheaf.germ U x hxU).hom (a i)) •
          (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
            (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, U) i) := by
      rw [map_smul]
      exact (algebraMap_smul (↑(X.presheaf.stalk x)) (a i) _).symm
    rw [h1, ← TensorProduct.smul_tmul]
    have h2 : ((X.presheaf.germ U x hxU).hom (a i)) •
        (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) = 0 := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (hcon i))
    rw [h2, TensorProduct.zero_tmul]
  obtain ⟨i0, hunit⟩ := hex
  have hV : IsAffineOpen (X.basicOpen (a i0)) := hU.basicOpen (a i0)
  have hxV : x ∈ X.basicOpen (a i0) :=
    (X.toLocallyRingedSpace.toRingedSpace.mem_basicOpen (a i0) x hxU).mpr hunit
  let h_step_51190 : Algebra k Γ(X, X.basicOpen (a i0)) :=
    schemeDef_172 k p (X.basicOpen (a i0))
  let h_step_4265 : Algebra Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le (a i0))).op).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    aux_lem_23479 k p U (a i0) (alg_hom_eq_of_scheme_lem_2 k p U)
      (alg_hom_eq_of_scheme_lem_2 k p (X.basicOpen (a i0))) rfl
  have : IsLocalization.Away (a i0) Γ(X, X.basicOpen (a i0)) :=
    hU.isLocalization_basicOpen (a i0)
  have : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (a i0))
  have : Algebra.FormallySmooth k Γ(X, X.basicOpen (a i0)) :=
    of_scheme_alg_hom_lem_4 k p (X.basicOpen (a i0)) hV
      (alg_hom_eq_of_scheme_lem_2 k p (X.basicOpen (a i0)))
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (ULift.{u} (Fin n)) Γ(X, X.basicOpen (a i0))
      (KaehlerDifferential k Γ(X, X.basicOpen (a i0))),
      e = DerivationKaehlerNs2.kaehlerDef_3 k (ULift.{u} (Fin n)) Γ(X, U)
        Γ(X, X.basicOpen (a i0))
        (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, U)) := ⟨_, rfl⟩
  have h_step_9189 : ∀ i, e i = (KaehlerDifferential.map k k Γ(X, U) Γ(X, X.basicOpen (a i0)))
      (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, U) i) := by
    intro i
    rw [he]
    exact DerivationKaehlerNs2.kaehler_eq_lem_3 k (ULift.{u} (Fin n)) Γ(X, U)
      Γ(X, X.basicOpen (a i0))
      (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, U)) i
  have h_step_6004 : ∀ i, e i = KaehlerDifferential.D k Γ(X, X.basicOpen (a i0))
      (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0))
        (AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n)) Γ(X, U) i)) := by
    intro i
    rw [he]
    exact DerivationKaehlerNs2.kaehler_alg_hom_eq_lem k (ULift.{u} (Fin n)) Γ(X, U)
      Γ(X, X.basicOpen (a i0))
      (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, U))
      (fun i => AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n)) Γ(X, U) i)
      (fun i => AuxNs1605.kaehler_eq_lem_10 k (ULift.{u} (Fin n)) Γ(X, U) i) i
  have hz : KaehlerDifferential.D k Γ(X, X.basicOpen (a i0))
      (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s)
      = ∑ i, (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i)) • e i := by
    rw [← KaehlerDifferential.map_D k k Γ(X, U) Γ(X, X.basicOpen (a i0)) s, h_step_24246, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h_step_9189 i, algebraMap_smul]
  obtain ⟨w, hw⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, X.basicOpen (a i0)),
      w = Function.update (fun i => algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0))
        (AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n)) Γ(X, U) i)) i0
        (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s) := ⟨_, rfl⟩
  have h_step_5008 : (e.det fun i => KaehlerDifferential.D k Γ(X, X.basicOpen (a i0)) (w i))
      = algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i0) := by
    rw [hw]
    exact kaehler_det_eq_of_sum_lem e _ h_step_6004 i0 _
      (fun i => algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i)) hz
  have aux_sym_6395 : IsUnit (e.det fun i => KaehlerDifferential.D k Γ(X, X.basicOpen (a i0)) (w i)) := by
    rw [h_step_5008]
    exact IsLocalization.map_units Γ(X, X.basicOpen (a i0))
      (⟨a i0, Submonoid.mem_powers _⟩ : Submonoid.powers (a i0))
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, X.basicOpen (a i0)),
      f = (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(X, X.basicOpen (a i0))).toRingHom := ⟨_, rfl⟩
  have hC : ∀ b : k, f (MvPolynomial.C b) = schemeRingHomDef_31 k p (X.basicOpen (a i0)) b := by
    intro b
    rw [hf]
    show MvPolynomial.aeval w (MvPolynomial.C b) = _
    rw [MvPolynomial.aeval_C, alg_hom_eq_of_scheme_lem_2]
  have h_step_18364 : ∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) = w i := by
    intro i
    rw [hf]
    show MvPolynomial.aeval w (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X]
  have h_step_22195 : f.Etale := by
    subst hf
    let inst : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0)) :=
      (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(X, X.basicOpen (a i0))).toRingHom.toAlgebra
    have : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) _ _ inst :=
      AuxNs1605.mvpoly_of_kaehler_det_lem_2 e w aux_sym_6395
    have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) :=
      IsScalarTower.of_algebraMap_eq fun r => (hC r).symm
    have : Algebra.FiniteType k Γ(X, X.basicOpen (a i0)) :=
      of_scheme_alg_hom_lem_6 k p ⟨X.basicOpen (a i0), hV⟩
        (alg_hom_eq_of_scheme_lem_2 k p (X.basicOpen (a i0)))
    have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) :=
      Algebra.FiniteType.of_restrictScalars_finiteType k
        (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0))
    have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact (⟨inferInstance, inferInstance⟩ :
      Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0)))
  obtain ⟨c', hc'⟩ := eq_of_scheme_mvpoly_lem p hV w f hC h_step_18364 h_step_22195
  have hwi : w (ULift.up i0.down) = algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s := by
    rw [ULift.up_down, hw, Function.update_self]
  refine ⟨X.basicOpen (a i0), hV, hxV, n, c', i0.down, ?_, ?_⟩
  · rw [iff_of_sheaf_lem_14 k p I m hV c' i0.down, hc' i0.down, hwi]
    have h2 : Ideal.map ((X.presheaf.map (homOfLE (X.basicOpen_le (a i0))).op).hom)
        ((sheafDef_2 k p I m).ideal ⟨U, hU⟩)
        = (sheafDef_2 k p I m).ideal ⟨X.basicOpen (a i0), hV⟩ :=
      Scheme.IdealSheafData.map_ideal_basicOpen _ ⟨U, hU⟩ (a i0)
    rw [← h2]
    exact Ideal.mem_map_of_mem _ hs
  · rw [hc' i0.down, hwi]
    have h3 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (X.presheaf.germ_res (homOfLE (X.basicOpen_le (a i0))) x hxV)) s
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3
    have h4 : (X.presheaf.germ (X.basicOpen (a i0)) x hxV).hom
        (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s)
        = (X.presheaf.germ U x hxU).hom s := h3
    rw [h4]
    exact hs1

end Geometry

end AuxNs6572
