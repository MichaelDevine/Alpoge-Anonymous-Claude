import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpolyMem
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Kaehler.KaehlerMvpolyMatrixLe
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem det_eq_lem_21 {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι K V) (j : ι) (v : V) :
    e.det (Function.update (⇑e) j v) = e.repr v j := by
  have key : ∀ b : ι → K, (Matrix.updateCol (1 : Matrix ι ι K) j b).det = b j := by
    intro b
    have h : (Matrix.cramer (1 : Matrix ι ι K)) b j
        = (Matrix.updateCol (1 : Matrix ι ι K) j b).det := by
      rw [Matrix.cramer_apply]
    rw [← h]
    simp [Matrix.cramer_one]
  have hm : e.toMatrix (Function.update (⇑e) j v)
      = Matrix.updateCol (1 : Matrix ι ι K) j (fun i => e.repr v i) := by
    ext i l
    rw [Module.Basis.toMatrix_apply, Matrix.updateCol_apply, Function.update_apply]
    by_cases hl : l = j
    · simp [hl]
    · rcases eq_or_ne i l with rfl | aux_sym_5033
      · simp [hl, Module.Basis.repr_self]
      · simp [hl, Module.Basis.repr_self, Matrix.one_apply_ne aux_sym_5033, Ne.symm aux_sym_5033]
  rw [Module.Basis.det_apply, hm]
  exact key _

theorem ideal_sum_mem_of_finset_lem {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (y : ι → R) (S : Finset ι) (a : ι → R) (j : ι) (hj : j ∈ S) (ha : IsUnit (a j)) :
    Ideal.span (Function.update y j (∑ i ∈ S, a i * y i) '' (S : Set ι)) =
      Ideal.span (y '' (S : Set ι)) := by
  have h_step_281 : Function.update y j (∑ t ∈ S, a t * y t) j = ∑ t ∈ S, a t * y t := by
    simp
  have h_step_14590 : ∀ i : ι, i ≠ j →
      Function.update y j (∑ t ∈ S, a t * y t) i = y i := by
    intro i hi
    rw [Function.update_apply, if_neg hi]
  have hsplit : ∑ t ∈ S, a t * y t = a j * y j + ∑ t ∈ S.erase j, a t * y t :=
    (Finset.add_sum_erase S (fun t => a t * y t) hj).symm
  have aux_sym_6793 : ∀ i ∈ S, Function.update y j (∑ t ∈ S, a t * y t) i
      ∈ Ideal.span (y '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · rw [h, h_step_281]
      exact Ideal.sum_mem _ fun t ht =>
        Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr ht)))
    · rw [h_step_14590 i h]
      exact Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr hi))
  have h_step_30484 : a j * y j ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    have h1 : a j * y j
        = Function.update y j (∑ t ∈ S, a t * y t) j - ∑ t ∈ S.erase j, a t * y t := by
      rw [h_step_281, hsplit]; ring
    rw [h1]
    refine Submodule.sub_mem _
      (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hj))) ?_
    refine Ideal.sum_mem _ fun t ht => Ideal.mul_mem_left _ _ ?_
    rw [← h_step_14590 t (Finset.ne_of_mem_erase ht)]
    exact Ideal.subset_span
      (Set.mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase ht)))
  have aux_sym_4295 : ∀ i ∈ S, y i ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · obtain ⟨u, hu⟩ := ha
      have h_step_52459 : y j = (↑u⁻¹ : R) * (a j * y j) := by
        rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
      rw [h, h_step_52459]
      exact Ideal.mul_mem_left _ _ h_step_30484
    · rw [← h_step_14590 i h]
      exact Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hi))
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (aux_sym_6793 i (Finset.mem_coe.mp hi))
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (aux_sym_4295 i (Finset.mem_coe.mp hi))

theorem kaehler_det_exists_of_mvpoly_lem {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    {S' : Type*} [CommRing S'] [Algebra S S'] [Algebra k S'] [IsScalarTower k S S']
    (M : Submonoid S) [IsLocalization M S'] (v : ι → S)
    (h : IsUnit (algebraMap S S'
      ((AuxNs1605.kaehlerDef k ι S).det
        fun i : ι => KaehlerDifferential.D k S (v i)))) :
    ∃ e : Module.Basis ι S' (KaehlerDifferential k S'),
      IsUnit (e.det fun i : ι =>
        KaehlerDifferential.D k S' (algebraMap S S' (v i))) := by
  let h_step_26329 : Algebra (MvPolynomial ι k) S' :=
    ((algebraMap S S').comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_step_33691 : IsScalarTower (MvPolynomial ι k) S S' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_4505 : IsScalarTower k (MvPolynomial ι k) S' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S S' x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_step_53257 : Algebra.FormallyEtale S S' :=
    Algebra.FormallyEtale.of_isLocalization (M := M)
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial ι k) S' :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S S'
  refine ⟨AuxNs1605.kaehlerDef k ι S', ?_⟩
  rw [← AuxNs1605.kaehler_det_lem k ι S S' v]
  exact h

theorem of_scheme_lem_311 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (f : Γ(X, U))
    (hf : f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∉ X.basicOpen f := by
  intro hmem
  have h1 : hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) = x :=
    hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f := by
    show hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f
    rw [h1]
    exact hmem
  rw [hU.fromSpec_preimage_basicOpen] at h2
  exact (PrimeSpectrum.mem_basicOpen f _).mp h2 hf

private theorem ideal_local_ring_of_scheme_lem {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    Ideal.map (X.presheaf.germ U x hx).hom (hU.primeIdealOf ⟨x, hx⟩).asIdeal =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  let h_step_6950 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_step_54366 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h : Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x))
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf ⟨x, hx⟩).asIdeal
      (X.presheaf.stalk x)
  exact h

theorem mem_of_scheme_sheaf_lem_3 {X : Scheme.{u}} (D : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (h : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ D.support := by
  rw [local_ring_iff_of_sheaf_lem, ideal_eq_of_sheaf_lem_2 D x ⟨U, hU⟩ hx]
  refine le_trans (Ideal.map_mono h) ?_
  exact le_of_eq (ideal_local_ring_of_scheme_lem hU hx)

private theorem eq_of_scheme_lem_207 {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact Scheme.eq_of_scheme_lem_463 ..

private theorem eq_of_scheme_ideal_lem_8 {X₁ : Scheme.{u}} (V : X₁.Opens)
    {J₁ J₂ : Ideal Γ(X₁, V)}
    (aux_sym_5952 : Ideal.map V.topIso.inv.hom J₁ = Ideal.map V.topIso.inv.hom J₂) : J₁ = J₂ := by
  have aux_sym_8526 : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    ext x
    exact V.topIso.inv_hom_id_apply x
  have key : ∀ J : Ideal Γ(X₁, V),
      Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom J) = J := by
    intro J
    rw [Ideal.map_map, aux_sym_8526, Ideal.map_id]
  rw [← key J₁, aux_sym_5952, key J₂]

theorem ideal_eq_of_scheme_sheaf_lem_8 {X : Scheme.{u}} (D : X.IdealSheafData) {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U' ≤ U) (s : Set Γ(X, U))
    (hs : D.ideal ⟨U, hU⟩ = Ideal.span s) :
    D.ideal ⟨U', hU'⟩ = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' s) := by
  have h_step_37134 : IsAffine U'.toScheme := hU'
  have htop : IsAffineOpen (⊤ : (U'.toScheme).Opens) := isAffineOpen_top U'.toScheme
  have e2 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U' := by
    intro x _
    exact x.2
  have e1 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U := by
    intro x _
    exact h x.2
  have aux_sym_6793 : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U ⊤ e1).hom (D.ideal ⟨U, hU⟩) :=
    D.comap_eq_of_sheaf_lem_13 U'.ι ⟨U, hU⟩ ⟨⊤, htop⟩ e1
  have aux_sym_4295 : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U' ⊤ e2).hom (D.ideal ⟨U', hU'⟩) :=
    D.comap_eq_of_sheaf_lem_13 U'.ι ⟨U', hU'⟩ ⟨⊤, htop⟩ e2
  have happ : U'.ι.appLE U ⊤ e1 = X.presheaf.map (homOfLE h).op ≫ U'.ι.appLE U' ⊤ e2 := by
    rw [Scheme.Hom.map_appLE]
  have h_step_7688 : D.ideal ⟨U', hU'⟩
      = Ideal.map (X.presheaf.map (homOfLE h).op).hom (D.ideal ⟨U, hU⟩) := by
    refine eq_of_scheme_ideal_lem_8 U' ?_
    rw [← eq_of_scheme_lem_207 U' e2, ← aux_sym_4295, aux_sym_6793, happ, CommRingCat.hom_comp,
      ← Ideal.map_map]
  rw [h_step_7688, hs, Ideal.map_span]

def schemeSheafListDef_40 {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m) (aux_sym_5829 : ℕ → Option (Fin m))
    (N : List X.IdealSheafData) : Prop :=
  ∀ i : ℕ, ∀ hi : i < N.length,
    (aux_sym_5829 i = none → schemeSheafComapDef_13 (N[i]'hi) U = ⊤) ∧
    (∀ j : Fin m, aux_sym_5829 i = some j → schemeSheafComapDef_13 (N[i]'hi) U = c.finsetDef_119 {j})

def optionDef_7 {m : ℕ} (aux_sym_5829 : ℕ → Option (Fin m)) (n : ℕ) : Prop :=
  ∀ i i' : ℕ, i < n → i' < n → ∀ j : Fin m, aux_sym_5829 i = some j → aux_sym_5829 i' = some j → i = i'

theorem finset_option_lt_of_scheme_lem {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (N : List X.IdealSheafData)
    (hN : AuxNs918 p (H :: N)) (aux_sym_5944 : AuxNs3933 p Z N) (h_step_29535 : H ≤ Z)
    (x : X) (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (m : ℕ) (c : AuxNs4495 p U m)
      (aux_sym_5829 : ℕ → Option (Fin m)) (S : Finset (Fin m)) (m' : ℕ) (c' : AuxNs4495 p U m')
      (aux_sym_3336 : Fin m') (aux_sym_10838 : ℕ → Option (Fin m')),
      schemeSheafComapDef_13 Z U = c.finsetDef_119 S ∧
      schemeSheafComapDef_13 H U = c'.finsetDef_119 {aux_sym_3336} ∧
      schemeSheafListDef_40 c aux_sym_5829 N ∧
      optionDef_7 aux_sym_5829 N.length ∧
      schemeSheafListDef_40 c' (fun i => aux_sym_10838 (i + 1)) N ∧
      (∀ i : ℕ, i < N.length → aux_sym_10838 (i + 1) ≠ some aux_sym_3336) := by
  obtain ⟨U₁, h_step_13484, m₁, c₁, a₁, S₁, h_step_3465, h_step_15860, h_step_38234, h_step_5510⟩ := aux_sym_5944.aux_lem_7012 hx
  have h_step_29666 := ((iff_of_scheme_sheaf_lem_39 p (H :: N)).mp hN).2 x
  obtain ⟨U₂, h_step_16853, m₂, c₂, a₂, h_step_3273, h_step_43039, h_step_40143⟩ := h_step_29666.aux_lem_7012
  obtain ⟨V, h_step_24819, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := U₁ ⊓ U₂) ⟨h_step_13484, h_step_16853⟩
  have h_step_5927 : V ≤ U₁ := le_trans hVW inf_le_left
  have h_step_12475 : V ≤ U₂ := le_trans hVW inf_le_right
  have hlen0 : 0 < (H :: N).length := by simp
  have h_step_33023 : x ∈ H.support := Scheme.IdealSheafData.support_antitone h_step_29535 hx
  obtain ⟨aux_sym_3336, hj0⟩ : ∃ aux_sym_3336 : Fin m₂, a₂ 0 = some aux_sym_3336 := by
    cases h_step_49023 : a₂ 0 with
    | none =>
        exfalso
        have h := h_step_43039 0 hlen0 h_step_49023
        simp only [List.getElem_cons_zero] at h
        exact of_scheme_sheaf_lem_19 H U₂ h x h_step_16853 h_step_33023
    | some j => exact ⟨j, rfl⟩
  refine ⟨V, h_step_24819, hxV, m₁, c₁.aux_decl_105 h_step_5927, a₁, S₁, m₂, c₂.aux_decl_105 h_step_12475, aux_sym_3336, a₂,
    eq_of_sheaf_finset_lem_3 h_step_5927 c₁ Z S₁ h_step_5510, ?_, ?_, ?_, ?_, ?_⟩
  · have h := h_step_40143 0 hlen0 aux_sym_3336 hj0
    simp only [List.getElem_cons_zero] at h
    exact eq_of_sheaf_finset_lem_3 h_step_12475 c₂ H {aux_sym_3336} h
  · intro i hi
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · exact eq_of_scheme_sheaf_lem_278 (N[i]'hi) h_step_5927 (h_step_15860 i hi hn)
    · exact eq_of_sheaf_finset_lem_3 h_step_5927 c₁ (N[i]'hi) {j} (h_step_38234 i hi j hs)
  · intro i i' hi hi' j h h'
    exact h_step_3465 i hi i' hi' j h h'
  · intro i hi
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · have h := h_step_43039 (i + 1) hi' hn
      simp only [List.getElem_cons_succ] at h
      exact eq_of_scheme_sheaf_lem_278 (N[i]'hi) h_step_12475 h
    · have h := h_step_40143 (i + 1) hi' j hs
      simp only [List.getElem_cons_succ] at h
      exact eq_of_sheaf_finset_lem_3 h_step_12475 c₂ (N[i]'hi) {j} h
  · intro i hi hcon
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    have aux_sym_6647 := h_step_3273 (i + 1) hi' 0 hlen0 aux_sym_3336 hcon hj0
    omega

private theorem sum_eq_of_ideal_finset_lem {R : Type*} [CommRing R] {ι : Type*}
    [DecidableEq ι] (y : ι → R) (S : Finset ι) (z : R)
    (hz : z ∈ Ideal.span (y '' (S : Set ι))) :
    ∃ a : ι → R, z = ∑ j ∈ S, a j * y j := by
  classical
  have hle : Ideal.span (y '' (S : Set ι)) ≤
      ({ carrier := {w : R | ∃ a : ι → R, w = ∑ j ∈ S, a j * y j}
         add_mem' := by
           rintro u v ⟨aux_sym_1524, rfl⟩ ⟨aux_sym_7835, rfl⟩
           refine ⟨fun i => aux_sym_1524 i + aux_sym_7835 i, ?_⟩
           rw [← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun i _ => by ring
         zero_mem' := ⟨0, by simp⟩
         smul_mem' := by
           rintro r u ⟨aux_sym_1524, rfl⟩
           refine ⟨fun i => r * aux_sym_1524 i, ?_⟩
           rw [smul_eq_mul, Finset.mul_sum]
           exact Finset.sum_congr rfl fun i _ => by ring } : Ideal R) := by
    rw [Ideal.span_le]
    rintro w ⟨j, hj, rfl⟩
    have h_step_47315 : j ∈ S := Finset.mem_coe.mp hj
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem j h_step_47315]
    · simp
    · intro i _ hij
      simp [hij]
  exact hle hz

private theorem ideal_eq_of_scheme_sheaf_lem_4 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : AuxNs4495 p U m) (I : X.IdealSheafData) (j : Fin m)
    (h : schemeSheafComapDef_13 I U = c.finsetDef_119 {j}) :
    I.ideal ⟨U, hU⟩ = Ideal.span ({c.aux_sym_271 j} : Set Γ(X, U)) := by
  rw [c.ideal_eq_of_sheaf_finset_lem hU I {j} h, Finset.coe_singleton, Set.image_singleton]

theorem sum_lt_of_scheme_sheaf_lem {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) {m : ℕ} (c : AuxNs4495 p U m)
    (aux_sym_5829 : ℕ → Option (Fin m)) (S : Finset (Fin m)) {m' : ℕ} (c' : AuxNs4495 p U m')
    (aux_sym_3336 : Fin m') (aux_sym_10838 : ℕ → Option (Fin m')) (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData)
    (h_step_48475 : x ∈ Z.support)
    (aux_sym_9320 : schemeSheafListDef_40 c aux_sym_5829 N)
    (hZU : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (h_step_5967 : schemeSheafComapDef_13 H U = c'.finsetDef_119 {aux_sym_3336})
    (h_step_10034 : schemeSheafListDef_40 c' (fun i => aux_sym_10838 (i + 1)) N)
    (hj0 : ∀ i : ℕ, i < N.length → aux_sym_10838 (i + 1) ≠ some aux_sym_3336)
    (h_step_29535 : H ≤ Z) :
    ∃ a : Fin m → Γ(X, U),
      c'.aux_sym_271 aux_sym_3336 = ∑ j ∈ S, a j * c.aux_sym_271 j ∧
      ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
        ∀ i : ℕ, i < N.length → aux_sym_5829 i ≠ some j := by
  classical
  let h_step_16141 : Algebra k Γ(X, U) := schemeDef_172 k p U
  let h_step_4307 : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have h_step_7126 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.aux_lem_406
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.mvpoly_lem_263 hU
  obtain ⟨D, hD1, hD0⟩ : ∃ D : Derivation k Γ(X, U) Γ(X, U),
      D (c'.aux_sym_271 aux_sym_3336) = 1 ∧ ∀ t : Fin m', t ≠ aux_sym_3336 → D (c'.aux_sym_271 t) = 0 := by
    refine ⟨AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m')) Γ(X, U) (ULift.up aux_sym_3336), ?_, ?_⟩
    · rw [← c'.aux_eq_lem_10288 aux_sym_3336]
      exact AuxNs1605.aux_eq_lem_8308 k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up aux_sym_3336)
    · intro t ht
      rw [← c'.aux_eq_lem_10288 t]
      exact AuxNs1605.aux_eq_zero_lem_1106 k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up aux_sym_3336) (ULift.up t) (fun hcon => ht (congrArg ULift.down hcon).symm)
  have h_step_39019 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.aux_sym_271 '' (S : Set (Fin m))) :=
    c.ideal_eq_of_sheaf_finset_lem hU Z S hZU
  have h_step_18094 : Z.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    le_of_scheme_sheaf_lem_61 Z hU hx h_step_48475
  have h_step_48520 : ∀ j ∈ S, c.aux_sym_271 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    refine h_step_18094 ?_
    rw [h_step_39019]
    exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
  have h_step_14153 : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.aux_sym_271 aux_sym_3336} : Set Γ(X, U)) :=
    ideal_eq_of_scheme_sheaf_lem_4 hU c' H aux_sym_3336 h_step_5967
  obtain ⟨a, ha⟩ : ∃ a : Fin m → Γ(X, U), c'.aux_sym_271 aux_sym_3336 = ∑ j ∈ S, a j * c.aux_sym_271 j := by
    refine sum_eq_of_ideal_finset_lem c.aux_sym_271 S (c'.aux_sym_271 aux_sym_3336) ?_
    rw [← h_step_39019]
    refine h_step_29535 ⟨U, hU⟩ ?_
    rw [h_step_14153]
    exact Ideal.subset_span rfl
  refine ⟨a, ha, ?_⟩
  by_cases hex : ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
      ∀ i : ℕ, i < N.length → aux_sym_5829 i ≠ some j
  · exact hex
  · exfalso
    have h_step_3241 : ∀ j ∈ S, ∀ i : ℕ, i < N.length → aux_sym_5829 i = some j →
        D (c.aux_sym_271 j) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      intro j h_step_47315 i hi hli
      obtain ⟨-, hsome⟩ := aux_sym_9320 i hi
      have h_step_52462 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.aux_sym_271 j} : Set Γ(X, U)) :=
        ideal_eq_of_scheme_sheaf_lem_4 hU c (N[i]'hi) j (hsome j hli)
      have h_step_41110 : (N[i]'hi).ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
        rw [h_step_52462, Ideal.span_le, Set.singleton_subset_iff]
        exact h_step_48520 j h_step_47315
      obtain ⟨h_step_41922, h_step_49916⟩ := h_step_10034 i hi
      cases hlv : aux_sym_10838 (i + 1) with
      | none =>
          exact absurd (mem_of_scheme_sheaf_lem_3 (N[i]'hi) hU hx h_step_41110)
            (of_scheme_sheaf_lem_19 (N[i]'hi) U (h_step_41922 hlv) x hx)
      | some t =>
          have h_step_12647 : t ≠ aux_sym_3336 := fun hcon =>
            hj0 i hi (hlv.trans (congrArg Option.some hcon))
          have h_step_31729 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c'.aux_sym_271 t} : Set Γ(X, U)) :=
            ideal_eq_of_scheme_sheaf_lem_4 hU c' (N[i]'hi) t (h_step_49916 t hlv)
          have hct : c'.aux_sym_271 t ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            refine h_step_41110 ?_
            rw [h_step_31729]
            exact Ideal.subset_span rfl
          have hmem : c.aux_sym_271 j ∈ Ideal.span ({c'.aux_sym_271 t} : Set Γ(X, U)) := by
            rw [← h_step_31729, h_step_52462]
            exact Ideal.subset_span rfl
          obtain ⟨v, aux_sym_6589⟩ := Ideal.mem_span_singleton'.mp hmem
          have h_step_38058 : D (c.aux_sym_271 j) = c'.aux_sym_271 t * D v := by
            rw [← aux_sym_6589, Derivation.leibniz, hD0 t h_step_12647, smul_zero, zero_add, smul_eq_mul]
          rw [h_step_38058]
          exact Ideal.mul_mem_right _ _ hct
    have aux_sym_3753 : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      have hsum : (1 : Γ(X, U)) = ∑ j ∈ S, (a j * D (c.aux_sym_271 j) + c.aux_sym_271 j * D (a j)) := by
        calc (1 : Γ(X, U)) = D (c'.aux_sym_271 aux_sym_3336) := hD1.symm
          _ = D (∑ j ∈ S, a j * c.aux_sym_271 j) := by rw [ha]
          _ = ∑ j ∈ S, D (a j * c.aux_sym_271 j) := map_sum D (fun j => a j * c.aux_sym_271 j) S
          _ = ∑ j ∈ S, (a j * D (c.aux_sym_271 j) + c.aux_sym_271 j * D (a j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Derivation.leibniz, smul_eq_mul]
      rw [hsum]
      refine Ideal.sum_mem _ fun j hj => add_mem ?_ ?_
      · by_cases hlj : ∃ i : ℕ, i < N.length ∧ aux_sym_5829 i = some j
        · obtain ⟨i, hi, hli⟩ := hlj
          exact Ideal.mul_mem_left _ _ (h_step_3241 j hj i hi hli)
        · have haj : a j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            by_contra h_step_40427
            exact hex ⟨j, hj, h_step_40427, fun i hi hli => hlj ⟨i, hi, hli⟩⟩
          exact Ideal.mul_mem_right _ _ haj
      · exact Ideal.mul_mem_right _ _ (h_step_48520 j hj)
    exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr aux_sym_3753)

theorem kaehler_of_scheme_mvpoly_lem {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    [Algebra k Γ(X, U)] [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    (h_step_36732 : algebraMap k Γ(X, U) = schemeRingHomDef_31 k p U)
    (hc : algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) = c.ringHomDef_81)
    (j : Fin m) :
    AuxNs1605.kaehlerDef k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) =
      KaehlerDifferential.D k Γ(X, U) (c.aux_sym_271 j) := by
  rw [AuxNs1605.kaehler_eq_lem_10, AuxNs1605.aux_lem_19845, hc,
    AuxNs4495.mvpoly_eq_lem_43]

theorem of_scheme_mvpoly_lem_3 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {V : X.Opens}
    (hV : IsAffineOpen V) {m : ℕ}
    (f : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, V))
    (hC : ∀ a : k, f (MvPolynomial.C a) = schemeRingHomDef_31 k p V a)
    (hf : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _
      f.toAlgebra) :
    f.Etale := by
  let h_step_44977 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := f.toAlgebra
  let h_step_13350 : Algebra k Γ(X, V) := schemeDef_172 k p V
  have hk : (algebraMap k Γ(X, V)) = schemeRingHomDef_31 k p V :=
    alg_hom_eq_of_scheme_lem_2 k p V
  have h1 : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V)) = f := rfl
  have h_step_7126 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [hk, h1, MvPolynomial.algebraMap_eq, hC]
  have instFT : Algebra.FiniteType k Γ(X, V) := of_scheme_alg_hom_lem_6 k p ⟨V, hV⟩ hk
  have h_step_28591 : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    obtain ⟨t, ht⟩ := instFT.out
    refine ⟨⟨t, ?_⟩⟩
    rw [Algebra.eq_top_iff]
    intro x
    have hx : x ∈ Algebra.adjoin k (↑t : Set Γ(X, V)) := by
      rw [ht]
      exact Algebra.mem_top
    have hle : Algebra.adjoin k (↑t : Set Γ(X, V)) ≤
        Subalgebra.restrictScalars k
          (Algebra.adjoin (MvPolynomial (ULift.{u} (Fin m)) k) (↑t : Set Γ(X, V))) :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hx
  have h_step_10666 : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    rw [← Algebra.FinitePresentation.of_finiteType]
    exact h_step_28591
  have h_step_31211 : @Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _ h_step_44977 :=
    ⟨hf, h_step_10666⟩
  exact h_step_31211

theorem sum_le_of_scheme_finset_lem {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : AuxNs4495 p U m) {x : X} (hx : x ∈ U)
    (S : Finset (Fin m)) (a : Fin m → Γ(X, U)) (j : Fin m) (h_step_47315 : j ∈ S)
    (hS : ∀ i ∈ S, c.aux_sym_271 i ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
    (haj : a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hVU : V ≤ U) (_ : x ∈ V) (c' : AuxNs4495 p V m),
      (∀ i : Fin m, i ≠ j →
          c'.aux_sym_271 i = (X.presheaf.map (homOfLE hVU).op).hom (c.aux_sym_271 i)) ∧
      c'.aux_sym_271 j = (X.presheaf.map (homOfLE hVU).op).hom (∑ i ∈ S, a i * c.aux_sym_271 i) ∧
      IsUnit ((X.presheaf.map (homOfLE hVU).op).hom (a j)) := by
  classical
  let h_step_35631 : Algebra k Γ(X, U) := schemeDef_172 k p U
  let h_step_52277 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have h_step_11278 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.aux_lem_406
  have h_step_49628 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.mvpoly_lem_263 hU
  obtain ⟨v, h_step_20349, h_step_49562⟩ : ∃ v : ULift.{u} (Fin m) → Γ(X, U),
      v (ULift.up j) = ∑ i ∈ S, a i * c.aux_sym_271 i ∧
        ∀ i : ULift.{u} (Fin m), i ≠ ULift.up j → v i = c.aux_sym_271 i.down := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin m) => c.aux_sym_271 i.down) (ULift.up j)
      (∑ i ∈ S, a i * c.aux_sym_271 i), ?_, fun i hi => ?_⟩
    · rw [Function.update_apply, if_pos rfl]
    · rw [Function.update_apply, if_neg hi]
  have h_step_26931 : ∀ i : ULift.{u} (Fin m),
      AuxNs1605.kaehlerDef k (ULift.{u} (Fin m)) Γ(X, U) i =
        KaehlerDifferential.D k Γ(X, U) (c.aux_sym_271 i.down) := fun i =>
    kaehler_of_scheme_mvpoly_lem c (alg_hom_eq_of_scheme_lem_2 k p U)
      (AuxNs4495.mvpoly_alg_hom_eq_lem_12 c) i.down
  have aux_sym_9871 : (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      Function.update (⇑(AuxNs1605.kaehlerDef k (ULift.{u} (Fin m)) Γ(X, U)))
        (ULift.up j) (KaehlerDifferential.D k Γ(X, U) (∑ i ∈ S, a i * c.aux_sym_271 i)) := by
    funext i
    by_cases hi : i = ULift.up j
    · rw [Function.update_apply, if_pos hi, hi, h_step_20349]
    · rw [Function.update_apply, if_neg hi, h_step_49562 i hi, h_step_26931 i]
  have h_step_4354 : (AuxNs1605.kaehlerDef k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.aux_sym_271 i) := by
    rw [aux_sym_9871, det_eq_lem_21, AuxNs1605.kaehler_eq_lem_6]
  have h_step_31 : AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
      (c.aux_sym_271 j) = 1 := by
    rw [← c.aux_eq_lem_10288 j]
    exact AuxNs1605.aux_eq_lem_8308 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
  have h_step_31870 : ∀ i : Fin m, i ≠ j →
      AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (c.aux_sym_271 i) = 0 := by
    intro i hi
    rw [← c.aux_eq_lem_10288 i]
    exact AuxNs1605.aux_eq_zero_lem_1106 k (ULift.{u} (Fin m)) Γ(X, U)
      (ULift.up j) (ULift.up i) (fun h => hi (congrArg ULift.down h).symm)
  have h_step_28057 : AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.aux_sym_271 i) =
      a j + ∑ i ∈ S, c.aux_sym_271 i *
        AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) (a i) := by
    have h3 : ∀ i ∈ S, i ≠ j →
        a i * AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (c.aux_sym_271 i) = 0 := by
      intro i _ hij
      rw [h_step_31870 i hij, mul_zero]
    have h1 : AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.aux_sym_271 i) =
        (∑ i ∈ S, a i * AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U)
          (ULift.up j) (c.aux_sym_271 i)) +
          ∑ i ∈ S, c.aux_sym_271 i * AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Derivation.leibniz, smul_eq_mul]
    rw [h1, Finset.sum_eq_single_of_mem j h_step_47315 h3, h_step_31, mul_one]
  have h_step_51398 : (AuxNs1605.kaehlerDef k (ULift.{u} (Fin m)) Γ(X, U)).det
      (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) ∉
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [h_step_4354]
    intro hmem
    refine haj ?_
    have hrw : a j =
        AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.aux_sym_271 i) -
          ∑ i ∈ S, c.aux_sym_271 i * AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [h_step_28057]; ring
    rw [hrw]
    exact Submodule.sub_mem _ hmem
      (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (hS i hi))
  obtain ⟨g, h_step_45057⟩ : ∃ g : Γ(X, U), g =
      (AuxNs1605.kaehlerDef k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) * a j := ⟨_, rfl⟩
  have h_step_12339 : g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [h_step_45057]
    intro hmem
    rcases (hU.primeIdealOf ⟨x, hx⟩).isPrime.mem_or_mem hmem with h | h
    · exact h_step_51398 h
    · exact haj h
  have h_step_24819 : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hVU : X.basicOpen g ≤ U := X.basicOpen_le g
  have hxV : x ∈ X.basicOpen g := mem_of_scheme_lem_10 hU hx g h_step_12339
  let h_step_27172 : Algebra k Γ(X, X.basicOpen g) := schemeDef_172 k p (X.basicOpen g)
  have h_step_48622 : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hU.isLocalization_basicOpen g
  have h_step_8343 : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
    aux_lem_23479 k p U g (alg_hom_eq_of_scheme_lem_2 k p U)
      (alg_hom_eq_of_scheme_lem_2 k p (X.basicOpen g)) rfl
  have h_step_48628 : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen g) g) :=
    IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  have hmul : algebraMap Γ(X, U) Γ(X, X.basicOpen g) g =
      algebraMap Γ(X, U) Γ(X, X.basicOpen g)
        ((AuxNs1605.kaehlerDef k (ULift.{u} (Fin m)) Γ(X, U)).det
          (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i))) *
        algebraMap Γ(X, U) Γ(X, X.basicOpen g) (a j) := by
    rw [← map_mul, ← h_step_45057]
  rw [hmul] at h_step_48628
  have h_step_14823 := isUnit_of_mul_isUnit_left h_step_48628
  have h_step_12283 := isUnit_of_mul_isUnit_right h_step_48628
  obtain ⟨e, he⟩ := kaehler_det_exists_of_mvpoly_lem (Submonoid.powers g) v h_step_14823
  obtain ⟨w, hw⟩ : ∃ w : ULift.{u} (Fin m) → Γ(X, X.basicOpen g),
      ∀ i : ULift.{u} (Fin m), w i = algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i) :=
    ⟨_, fun _ => rfl⟩
  have aux_sym_7719 : IsUnit (e.det fun i : ULift.{u} (Fin m) =>
      KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) := by
    have h_step_55675 : (fun i : ULift.{u} (Fin m) =>
        KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) =
        fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, X.basicOpen g)
          (algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i)) := by
      funext i
      rw [hw i]
    rw [h_step_55675]
    exact he
  have h_step_41344 : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    of_scheme_alg_hom_lem_4 k p (X.basicOpen g) h_step_24819
      (alg_hom_eq_of_scheme_lem_2 k p (X.basicOpen g))
  have hFE := AuxNs1605.mvpoly_of_kaehler_det_lem_2 e w aux_sym_7719
  have hC : ∀ b : k,
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.C b) = schemeRingHomDef_31 k p (X.basicOpen g) b := by
    intro b
    have h1 : (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)) (MvPolynomial.C b) =
        algebraMap k Γ(X, X.basicOpen g) b := MvPolynomial.aeval_C w b
    exact h1.trans (DFunLike.congr_fun (alg_hom_eq_of_scheme_lem_2 k p (X.basicOpen g)) b)
  have h_step_12402 : ∀ i : ULift.{u} (Fin m),
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.X i) = w i := fun i => MvPolynomial.aeval_X w i
  have h_step_26414 : ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom).Etale :=
    of_scheme_mvpoly_lem_3 p h_step_24819
      ((MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom) hC hFE
  obtain ⟨c', hc'⟩ := eq_of_scheme_mvpoly_lem p h_step_24819 w
    ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
    hC h_step_12402 h_step_26414
  refine ⟨X.basicOpen g, h_step_24819, hVU, hxV, c', ?_, ?_, h_step_12283⟩
  · intro i hi
    exact ((hc' i).trans (hw (ULift.up i))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g))
        (h_step_49562 (ULift.up i) (fun h => hi (congrArg ULift.down h))))
  · exact ((hc' j).trans (hw (ULift.up j))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) h_step_20349)

theorem of_scheme_sheaf_lem_302 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData) (hN : AuxNs918 p (H :: N)) (aux_sym_5944 : AuxNs3933 p Z N)
    (h_step_29535 : H ≤ Z) : AuxNs3933 p Z (H :: N) := by
  refine of_scheme_sheaf_lem_299 ?_
  intro x hx
  obtain ⟨U, hU, hxU, m, c, aux_sym_5829, S, m', c', aux_sym_3336, aux_sym_10838, hZU, h_step_5967, aux_sym_9320, h_step_52508, h_step_10034, hj0⟩ :=
    finset_option_lt_of_scheme_lem p Z H N hN aux_sym_5944 h_step_29535 x hx
  obtain ⟨a, ha, j, h_step_47315, h_step_40427, h_step_13352⟩ :=
    sum_lt_of_scheme_sheaf_lem p hU hxU c aux_sym_5829 S c' aux_sym_3336 aux_sym_10838 Z H N hx aux_sym_9320 hZU h_step_5967 h_step_10034 hj0 h_step_29535
  have h_step_39019 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.aux_sym_271 '' (S : Set (Fin m))) :=
    c.ideal_eq_of_sheaf_finset_lem hU Z S hZU
  have h_step_14153 : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.aux_sym_271 aux_sym_3336} : Set Γ(X, U)) :=
    ideal_eq_of_scheme_sheaf_lem_4 hU c' H aux_sym_3336 h_step_5967
  have h_step_48520 : ∀ i ∈ S, c.aux_sym_271 i ∈ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    intro i hi
    refine le_of_scheme_sheaf_lem_61 Z hU hxU hx ?_
    rw [h_step_39019]
    exact Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  obtain ⟨V, hV, hVU, hxV, c2, h_step_49737, h_step_41730, h_step_18819⟩ :=
    sum_le_of_scheme_finset_lem p hU c hxU S a j h_step_47315 h_step_48520 h_step_40427
  have h_step_19364 : c2.aux_sym_271 = Function.update
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.aux_sym_271 i)) j
      (∑ i ∈ S, (X.presheaf.map (homOfLE hVU).op).hom (a i) *
        (X.presheaf.map (homOfLE hVU).op).hom (c.aux_sym_271 i)) := by
    funext i
    by_cases hij : i = j
    · rw [Function.update_apply, if_pos hij, hij, h_step_41730, map_sum]
      exact Finset.sum_congr rfl fun t _ => map_mul _ _ _
    · rw [Function.update_apply, if_neg hij]
      exact h_step_49737 i hij
  have h_step_28212 : Ideal.span (c2.aux_sym_271 '' (S : Set (Fin m)))
      = Ideal.span ((fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.aux_sym_271 i)) ''
        (S : Set (Fin m))) := by
    rw [h_step_19364]
    exact ideal_sum_mem_of_finset_lem
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.aux_sym_271 i)) S
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (a i)) j h_step_47315 h_step_18819
  have h_step_23402 : Z.ideal ⟨V, hV⟩ = Ideal.span (c2.aux_sym_271 '' (S : Set (Fin m))) := by
    rw [h_step_28212, ideal_eq_of_scheme_sheaf_lem_8 Z hU hV hVU (c.aux_sym_271 '' (S : Set (Fin m))) h_step_39019,
      Set.image_image]
  have h_step_47857 : schemeSheafComapDef_13 Z V = c2.finsetDef_119 S :=
    eq_of_scheme_sheaf_lem_72 hV c2 Z S h_step_23402
  have h_step_41679 : H.ideal ⟨V, hV⟩
      = Ideal.span (c2.aux_sym_271 '' ((({j} : Finset (Fin m))) : Set (Fin m))) := by
    rw [Finset.coe_singleton, Set.image_singleton,
      ideal_eq_of_scheme_sheaf_lem_8 H hU hV hVU ({c'.aux_sym_271 aux_sym_3336} : Set Γ(X, U)) h_step_14153,
      Set.image_singleton, ha, ← h_step_41730]
  have h_step_24222 : schemeSheafComapDef_13 H V = c2.finsetDef_119 {j} :=
    eq_of_scheme_sheaf_lem_72 hV c2 H {j} h_step_41679
  have h_step_27180 : ∀ (i : ℕ) (hi : i < N.length) (t : Fin m), aux_sym_5829 i = some t →
      schemeSheafComapDef_13 (N[i]'hi) V = c2.finsetDef_119 {t} := by
    intro i hi t hlt
    have aux_sym_3332 : t ≠ j := by
      intro hcon
      exact h_step_13352 i hi (by rw [hlt, hcon])
    have h_step_21540 : schemeSheafComapDef_13 (N[i]'hi) U = c.finsetDef_119 {t} := (aux_sym_9320 i hi).2 t hlt
    have h_step_30888 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.aux_sym_271 t} : Set Γ(X, U)) :=
      ideal_eq_of_scheme_sheaf_lem_4 hU c (N[i]'hi) t h_step_21540
    have h_step_35397 : (N[i]'hi).ideal ⟨V, hV⟩
        = Ideal.span (c2.aux_sym_271 '' ((({t} : Finset (Fin m))) : Set (Fin m))) := by
      rw [Finset.coe_singleton, Set.image_singleton, h_step_49737 t aux_sym_3332,
        ideal_eq_of_scheme_sheaf_lem_8 (N[i]'hi) hU hV hVU ({c.aux_sym_271 t} : Set Γ(X, U)) h_step_30888,
        Set.image_singleton]
    exact eq_of_scheme_sheaf_lem_72 hV c2 (N[i]'hi) {t} h_step_35397
  have h_step_12436 : ∀ (i : ℕ) (hi : i < N.length), aux_sym_5829 i = none →
      schemeSheafComapDef_13 (N[i]'hi) V = ⊤ := by
    intro i hi hn
    exact eq_of_scheme_sheaf_lem_278 (N[i]'hi) hVU ((aux_sym_9320 i hi).1 hn)
  obtain ⟨h_step_45330, h_step_55831, h_step_15853⟩ :
      ∃ aux_sym_1545 : ℕ → Option (Fin m), aux_sym_1545 0 = some j ∧ ∀ i : ℕ, aux_sym_1545 (i + 1) = aux_sym_5829 i :=
    ⟨fun i => if i = 0 then some j else aux_sym_5829 (i - 1), by simp, fun i => by simp⟩
  refine ⟨V, hxV, m, c2, h_step_45330, S, ?_, ?_, ?_, h_step_47857⟩
  · intro i hi i' hi' t h1 h2
    rcases i with _ | aux_sym_7635
    · rcases i' with _ | h_step_17682
      · rfl
      · exfalso
        rw [h_step_55831] at h1
        rw [h_step_15853 h_step_17682] at h2
        have hb : h_step_17682 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        exact h_step_13352 h_step_17682 hb (h2.trans h1.symm)
    · rcases i' with _ | h_step_17682
      · exfalso
        rw [h_step_55831] at h2
        rw [h_step_15853 aux_sym_7635] at h1
        have hb : aux_sym_7635 < N.length := by
          simp only [List.length_cons] at hi
          omega
        exact h_step_13352 aux_sym_7635 hb (h1.trans h2.symm)
      · rw [h_step_15853 aux_sym_7635] at h1
        rw [h_step_15853 h_step_17682] at h2
        have hb1 : aux_sym_7635 < N.length := by
          simp only [List.length_cons] at hi
          omega
        have hb2 : h_step_17682 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        have hee := h_step_52508 aux_sym_7635 h_step_17682 hb1 hb2 t h1 h2
        omega
  · intro i hi hn
    rcases i with _ | aux_sym_7635
    · rw [h_step_55831] at hn
      exact absurd hn (Option.some_ne_none j)
    · rw [h_step_15853 aux_sym_7635] at hn
      have hb : aux_sym_7635 < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact h_step_12436 aux_sym_7635 hb hn
  · intro i hi t hs
    rcases i with _ | aux_sym_7635
    · rw [h_step_55831] at hs
      have aux_sym_3332 : t = j := (Option.some.inj hs).symm
      subst aux_sym_3332
      exact h_step_24222
    · rw [h_step_15853 aux_sym_7635] at hs
      have hb : aux_sym_7635 < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact h_step_27180 aux_sym_7635 hb t hs

end AuxNs6572
