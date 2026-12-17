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

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem mem_of_submodule_ideal_lem_2 {R S : Type u} [CommRing R] [CommRing S]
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
      obtain ⟨⟨b, s⟩, h_step_12015⟩ := h1
      rw [← map_mul] at h_step_12015
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp h_step_12015
      refine ⟨(c : R) * (s : R), M.mul_mem c.2 s.2, fun _ => ?_⟩
      have h_step_31614 : (c : R) * (s : R) * a = (c : R) * (b : R) := by linear_combination hc
      rw [h_step_31614]
      exact Ideal.mul_mem_left B _ b.2
    · exact ⟨1, M.one_mem, fun hmem => absurd hmem ha⟩
  choose u h_step_25400 huB using key
  refine ⟨∏ g ∈ G, u g, (Submonoid.prod_mem M fun g _ => h_step_25400 g), ?_⟩
  intro a ha
  rw [← hG] at ha
  induction ha using Submodule.span_induction with
  | mem z hz =>
      have h_step_21571 : z ∈ G := Finset.mem_coe.mp hz
      have h_step_19002 : z ∈ A := by rw [← hG]; exact Submodule.subset_span hz
      rw [← Finset.mul_prod_erase G u h_step_21571]
      have aux_sym_8919 : u z * (∏ g ∈ G.erase z, u g) * z
          = (∏ g ∈ G.erase z, u g) * (u z * z) := by ring
      rw [aux_sym_8919]
      exact Ideal.mul_mem_left B _ (huB z h_step_19002)
  | zero => rw [mul_zero]; exact B.zero_mem
  | add y z _ _ hy hz => rw [mul_add]; exact B.add_mem hy hz
  | smul c y _ hy =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left B c hy

private theorem ideal_le_of_ring_hom_lem_2 {R S : Type u} [CommRing R] [CommRing S]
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

theorem eq_of_scheme_sheaf_lem_242 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : sheafIdealDef I x = sheafIdealDef J x) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ y : X, y ∈ W → sheafIdealDef I y = sheafIdealDef J y := by
  obtain ⟨U, hxU, hU⟩ := Scheme.mem_of_scheme_lem_32 x
  have h_step_32797 : IsAffineOpen U := hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let h_step_33530 : Algebra Γ(X, U) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have halg : (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) = (X.presheaf.germ U x hxU).hom := rfl
  have hloc : IsLocalization (h_step_32797.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      ↑(X.presheaf.stalk x) := h_step_32797.isLocalization_stalk ⟨x, hxU⟩
  have h_step_51265 : Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (I.ideal ⟨U, hU⟩)
      = Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (J.ideal ⟨U, hU⟩) := by
    have h1 := ideal_eq_of_sheaf_lem_2 I x ⟨U, hU⟩ hxU
    have h2 := ideal_eq_of_sheaf_lem_2 J x ⟨U, hU⟩ hxU
    rw [h1, h2] at h
    rw [halg]
    exact h
  obtain ⟨u₁, h_step_29457, hu₁⟩ := mem_of_submodule_ideal_lem_2 _ hloc (I.ideal ⟨U, hU⟩)
    (J.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq h_step_51265)
  obtain ⟨aux_sym_2424, h_step_27545, hu₂⟩ := mem_of_submodule_ideal_lem_2 _ hloc (J.ideal ⟨U, hU⟩)
    (I.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq h_step_51265.symm)
  have hmb : ∀ (z : ↥X) (hz : z ∈ U),
      z ∈ X.basicOpen (u₁ * aux_sym_2424) ↔ IsUnit ((X.presheaf.germ U z hz).hom (u₁ * aux_sym_2424)) := by
    intro z hz
    exact X.mem_basicOpen (u₁ * aux_sym_2424) z hz
  have h_step_36801 : IsUnit ((X.presheaf.germ U x hxU).hom (u₁ * aux_sym_2424)) := by
    have hmem : u₁ * aux_sym_2424 ∈ (h_step_32797.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl :=
      Submonoid.mul_mem _ h_step_29457 h_step_27545
    have aux_sym_3753 := IsLocalization.map_units
      (M := (h_step_32797.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
      (S := ↑(X.presheaf.stalk x)) ⟨u₁ * aux_sym_2424, hmem⟩
    rw [halg] at aux_sym_3753
    exact aux_sym_3753
  refine ⟨X.basicOpen (u₁ * aux_sym_2424), (hmb x hxU).mpr h_step_36801, ?_⟩
  intro y hy
  have hyU : y ∈ U := X.basicOpen_le (u₁ * aux_sym_2424) hy
  have h_step_54608 : IsUnit ((X.presheaf.germ U y hyU).hom (u₁ * aux_sym_2424)) := (hmb y hyU).mp hy
  have hv1 : ∀ a ∈ I.ideal ⟨U, hU⟩, u₁ * aux_sym_2424 * a ∈ J.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * aux_sym_2424 * a = aux_sym_2424 * (u₁ * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₁ a ha)
  have aux_sym_3543 : ∀ a ∈ J.ideal ⟨U, hU⟩, u₁ * aux_sym_2424 * a ∈ I.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * aux_sym_2424 * a = u₁ * (aux_sym_2424 * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₂ a ha)
  rw [ideal_eq_of_sheaf_lem_2 I y ⟨U, hU⟩ hyU, ideal_eq_of_sheaf_lem_2 J y ⟨U, hU⟩ hyU]
  exact le_antisymm
    (ideal_le_of_ring_hom_lem_2 (X.presheaf.germ U y hyU).hom (u₁ * aux_sym_2424) h_step_54608 _ _ hv1)
    (ideal_le_of_ring_hom_lem_2 (X.presheaf.germ U y hyU).hom (u₁ * aux_sym_2424) h_step_54608 _ _ aux_sym_3543)

private theorem of_ideal_lem_58 {R : Type*} [CommRing R] {m : Ideal R} [m.IsPrime]
    {x : R} (hx : x ∈ m.primeCompl) : x ∉ m := hx

private theorem mem_of_ideal_localization_lem_3 {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] (m : Ideal R) [hmp : m.IsPrime] [IsLocalization m.primeCompl S]
    {A B : Ideal R} (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B)
    {a : R} (ha : a ∈ A) : ∃ t : R, t ∉ m ∧ t * a ∈ B := by
  have hmem : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
    hAB (Ideal.mem_map_of_mem _ ha)
  obtain ⟨⟨b, s⟩, hbs⟩ := (IsLocalization.mem_map_algebraMap_iff m.primeCompl S).mp hmem
  have h_step_26888 : algebraMap R S (a * (s : R)) = algebraMap R S (b : R) := by
    rw [map_mul]
    exact hbs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl S).mp h_step_26888
  have aux_sym_514 : (c : R) ∉ m := of_ideal_lem_58 c.2
  have aux_sym_4074 : (s : R) ∉ m := of_ideal_lem_58 s.2
  refine ⟨(c : R) * (s : R), ?_, ?_⟩
  · intro hcs
    rcases hmp.mem_or_mem hcs with h1 | h1
    · exact aux_sym_514 h1
    · exact aux_sym_4074 h1
  · have h_step_12015 : ((c : R) * (s : R)) * a = (c : R) * (b : R) := by
      rw [← hc]
      ring
    rw [h_step_12015]
    exact Ideal.mul_mem_left _ _ b.2

private theorem le_of_ideal_lem_27 {R : Type*} [CommRing R] {A B : Ideal R}
    (h : ∀ m : Ideal R, m.IsMaximal → ∀ a ∈ A, ∃ t : R, t ∉ m ∧ t * a ∈ B) : A ≤ B := by
  intro a ha
  by_contra hab
  obtain ⟨C, h_step_27299⟩ : ∃ C : Ideal R, ∀ r : R, r ∈ C ↔ r * a ∈ B := by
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
  have h_step_9271 : C ≠ ⊤ := by
    intro h_step_15748
    have h1 : (1 : R) ∈ C := by
      rw [h_step_15748]
      exact Submodule.mem_top
    have h2 := (h_step_27299 1).mp h1
    rw [one_mul] at h2
    exact hab h2
  obtain ⟨m, hm, aux_sym_10051⟩ := Ideal.exists_le_maximal C h_step_9271
  obtain ⟨t, htm, h_step_20935⟩ := h m hm a ha
  exact htm (aux_sym_10051 ((h_step_27299 t).mpr h_step_20935))

private theorem le_of_scheme_sheaf_lem_95 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → sheafIdealDef A x ≤ sheafIdealDef B x) :
    A.ideal W ≤ B.ideal W := by
  refine le_of_ideal_lem_27 ?_
  intro m hm a ha
  have hmp : m.IsPrime := hm.isPrime
  set y : PrimeSpectrum Γ(Y, W.1) := ⟨m, hmp⟩ with h_step_11123
  set x : ↥Y := W.2.fromSpec.base y with h_step_5469
  have hy : x ∈ W.1 := by
    have hmem : x ∈ Set.range (W.2.fromSpec.base) := ⟨y, rfl⟩
    rw [W.2.range_fromSpec] at hmem
    exact hmem
  let aux_sym_8022 : Algebra Γ(Y, W.1) ↑(Y.presheaf.stalk x) :=
    (Y.presheaf.germ W.1 x hy).hom.toAlgebra
  have hloc : IsLocalization m.primeCompl ↑(Y.presheaf.stalk x) :=
    W.2.isLocalization_stalk' y hy
  refine mem_of_ideal_localization_lem_3 (↑(Y.presheaf.stalk x)) m ?_ ha
  have halg : (algebraMap Γ(Y, W.1) ↑(Y.presheaf.stalk x))
      = (Y.presheaf.germ W.1 x hy).hom := rfl
  rw [halg, ← ideal_eq_of_sheaf_lem_2 A x W hy, ← ideal_eq_of_sheaf_lem_2 B x W hy]
  exact h x hy

private theorem eq_of_scheme_sheaf_lem_200 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → sheafIdealDef A x = sheafIdealDef B x) :
    A.ideal W = B.ideal W :=
  le_antisymm (le_of_scheme_sheaf_lem_95 A B W fun x hx => le_of_eq (h x hx))
    (le_of_scheme_sheaf_lem_95 B A W fun x hx => le_of_eq (h x hx).symm)

theorem eq_of_scheme_sheaf_lem_190 {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens)
    (h : ∀ y : X, y ∈ U → sheafIdealDef I y = sheafIdealDef J y) :
    schemeSheafComapDef_13 I U = schemeSheafComapDef_13 J U := by
  have key : ∀ V : U.toScheme.affineOpens,
      (schemeSheafComapDef_13 I U).ideal V = (schemeSheafComapDef_13 J U).ideal V := by
    intro V
    have h_step_45073 : IsAffineOpen (U.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion U.ι
    have hWU : (U.ι ''ᵁ V.1) ≤ U := by
      intro z hz
      have hz' : z ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := hz
      obtain ⟨v, -, rfl⟩ := hz'
      exact v.2
    have e : V.1 ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) := by
      intro v aux_sym_6589
      have h2 : U.ι.base v ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := ⟨v, aux_sym_6589, rfl⟩
      exact h2
    have hIJ : I.ideal ⟨U.ι ''ᵁ V.1, h_step_45073⟩ = J.ideal ⟨U.ι ''ᵁ V.1, h_step_45073⟩ := by
      refine eq_of_scheme_sheaf_lem_200 I J ⟨U.ι ''ᵁ V.1, h_step_45073⟩ ?_
      intro z hz
      exact h z (hWU hz)
    show (I.comap U.ι).ideal V = (J.comap U.ι).ideal V
    rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I U.ι ⟨U.ι ''ᵁ V.1, h_step_45073⟩ V e,
      Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J U.ι ⟨U.ι ''ᵁ V.1, h_step_45073⟩ V e, hIJ]
  have h1 : ∀ V : U.toScheme.affineOpens,
      (schemeSheafComapDef_13 I U).ideal V ≤ (schemeSheafComapDef_13 J U).ideal V := fun V => le_of_eq (key V)
  have h2 : ∀ V : U.toScheme.affineOpens,
      (schemeSheafComapDef_13 J U).ideal V ≤ (schemeSheafComapDef_13 I U).ideal V := fun V => le_of_eq (key V).symm
  exact le_antisymm h1 h2

theorem eq_of_scheme_sheaf_lem_251 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : sheafIdealDef I x = sheafIdealDef J x) :
    ∃ W : X.Opens, x ∈ W ∧ (∀ y : X, y ∈ W → sheafIdealDef I y = sheafIdealDef J y) ∧
      schemeSheafComapDef_13 I W = schemeSheafComapDef_13 J W := by
  obtain ⟨W, hxW, hW⟩ := eq_of_scheme_sheaf_lem_242 I J x h
  exact ⟨W, hxW, hW, eq_of_scheme_sheaf_lem_190 I J W hW⟩

end AuxNs6572
