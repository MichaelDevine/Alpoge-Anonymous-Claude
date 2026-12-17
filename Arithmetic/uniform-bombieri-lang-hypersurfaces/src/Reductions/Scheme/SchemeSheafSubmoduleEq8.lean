import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal26
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafIUnion
import Reductions.Scheme.SchemeSheafContinuous
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafContinuousNonempty
import Reductions.Scheme.SchemeSheafComap7
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem eq_of_scheme_lem_143 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

namespace AuxNs3914

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]

def auxDef_132 (S : AuxNs3914 k Y aux_sym_9633) : ∀ (i : ℕ), ↥(S.aux_sym_217 i) → Prop
  | 0 => fun _ => True
  | (i + 1) => fun x =>
      (S.aux_sym_771 i).base x ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) ∧
        auxDef_132 S i ((S.aux_sym_771 i).base x)

@[simp] theorem aux_lem_9804 (S : AuxNs3914 k Y aux_sym_9633) (x : ↥(S.aux_sym_217 0)) : S.auxDef_132 0 x := trivial

@[simp] theorem aux_iff_lem_1991 (S : AuxNs3914 k Y aux_sym_9633) (i : ℕ) (x : ↥(S.aux_sym_217 (i + 1))) :
    S.auxDef_132 (i + 1) x ↔
      ((S.aux_sym_771 i).base x ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) ∧
        S.auxDef_132 i ((S.aux_sym_771 i).base x)) :=
  Iff.rfl

private theorem aux_le_lem_3775 [AlgebraicGeometry.IsReduced Y]
    (S : AuxNs3914 k Y aux_sym_9633)
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) :
    ∀ (i : ℕ), i ≤ S.aux_sym_272 → ∀ C : Set ↥(S.schemeDef_270 i),
      C ∈ irreducibleComponents ↥(S.schemeDef_270 i) →
      ∀ ξ : ↥(S.schemeDef_270 i), IsGenericPoint ξ C →
      S.auxDef_132 i ((S.auxDef_6486 i).base ξ) := by
  intro i
  induction i with
  | zero =>
    intro _ _ _ _ _
    exact S.aux_lem_9804 _
  | succ i ih =>
    intro hi C hC ξ hξ
    have hi' : i < S.aux_sym_272 := Nat.lt_of_succ_le hi
    obtain ⟨C', hC', aux_sym_600, hfr⟩ := S.aux_mem_lem_1344 hN i hi' C hC ξ hξ
    have key : (S.auxDef_6486 i).base ((S.auxDef_9120 i).base ξ)
        = (S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base ξ) := by
      have h : (S.auxDef_9120 i ≫ S.auxDef_6486 i).base ξ
          = (S.auxDef_6486 (i + 1) ≫ S.aux_sym_771 i).base ξ := by
        rw [S.aux_eq_lem_12530 i]
      simpa using h
    refine (S.aux_iff_lem_1991 i _).mpr ⟨?_, ?_⟩
    · rw [← key]
      exact S.aux_lem_14645 i C' hC' hfr _ aux_sym_600
    · rw [← key]
      exact ih (Nat.le_of_succ_le hi) C' hC' _ aux_sym_600

theorem aux_lem_7765 [AlgebraicGeometry.IsReduced Y] (S : AuxNs3914 k Y aux_sym_9633)
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) (i : ℕ) (hi : i ≤ S.aux_sym_272)
    (C : Set ↥(S.schemeDef_270 i)) (hC : C ∈ irreducibleComponents ↥(S.schemeDef_270 i))
    (ξ : ↥(S.schemeDef_270 i)) (hξ : IsGenericPoint ξ C) :
    S.auxDef_132 i ((S.auxDef_6486 i).base ξ) :=
  aux_le_lem_3775 S hN i hi C hC ξ hξ

theorem scheme_lem_7 (S : AuxNs3914 k Y aux_sym_9633) (i : ℕ) (hi : i < S.aux_sym_272)
    (U : (S.aux_sym_217 (i + 1)).Opens)
    (hU : (U : Set ↥(S.aux_sym_217 (i + 1))) ⊆
      ⇑(S.aux_sym_771 i).base ⁻¹' ((S.auxDef_6904 i : (S.aux_sym_217 i).Opens) : Set ↥(S.aux_sym_217 i))) :
    AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.aux_sym_771 i) := by
  have : CategoryTheory.IsIso (S.aux_sym_771 i ∣_ S.auxDef_6904 i) :=
    S.aux_lem_11261 i hi
  have : AlgebraicGeometry.IsOpenImmersion (S.aux_sym_771 i ∣_ S.auxDef_6904 i) := inferInstance
  have hle : U ≤ (TopologicalSpace.Opens.map (S.aux_sym_771 i).base).obj (S.auxDef_6904 i) := by
    intro x hx
    exact hU hx
  have key : (S.aux_sym_217 (i + 1)).homOfLE hle ≫
      ((S.aux_sym_771 i ∣_ S.auxDef_6904 i) ≫ (S.auxDef_6904 i).ι) = U.ι ≫ S.aux_sym_771 i := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← CategoryTheory.Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  rw [← key]
  infer_instance

theorem aux_mem_lem_412 (S : AuxNs3914 k Y aux_sym_9633) (i : ℕ)
    (C : Set ↥(S.schemeDef_270 (i + 1))) (η : ↥(S.schemeDef_270 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.schemeDef_270 i)) (aux_sym_600 : IsGenericPoint ((S.auxDef_9120 i).base η) C')
    (x : ↥(S.aux_sym_217 (i + 1))) (hx : x ∈ ⇑(S.auxDef_6486 (i + 1)).base '' C) :
    (S.aux_sym_771 i).base x ∈ ⇑(S.auxDef_6486 i).base '' C' := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hcont : Continuous ⇑(S.auxDef_9120 i).base := (S.auxDef_9120 i).base.hom.continuous
  have h_step_31853 : closure ({η} : Set ↥(S.schemeDef_270 (i + 1))) = C := hη
  have h_step_41996 : closure ({(S.auxDef_9120 i).base η} : Set ↥(S.schemeDef_270 i)) = C' := aux_sym_600
  have hclosed : IsClosed (⇑(S.auxDef_9120 i).base ⁻¹' C') := by
    rw [← h_step_41996]
    exact isClosed_closure.preimage hcont
  have hsub : C ⊆ ⇑(S.auxDef_9120 i).base ⁻¹' C' := by
    rw [← h_step_31853]
    refine closure_minimal ?_ hclosed
    intro z hz
    have hz' : z = η := hz
    subst hz'
    rw [Set.mem_preimage, ← h_step_41996]
    exact subset_closure rfl
  refine ⟨(S.auxDef_9120 i).base c, hsub hc, ?_⟩
  have key : ((S.auxDef_9120 i) ≫ (S.auxDef_6486 i)).base c
      = ((S.auxDef_6486 (i + 1)) ≫ (S.aux_sym_771 i)).base c := by
    rw [S.aux_eq_lem_12530 i]
  simpa using key

private theorem mem_of_scheme_lem_14 {X₀ X₁ : Scheme.{u}}
    (π : X₁ ⟶ X₀) (V : X₁.Opens)
    (h_step_23859 : Topology.IsOpenEmbedding ⇑(V.ι ≫ π).base)
    {x y : ↥X₁} (hx : x ∈ V) (hy : y ∈ V)
    (h : π.base x ∈ closure ({π.base y} : Set ↥X₀)) :
    x ∈ closure ({y} : Set ↥X₁) := by
  have hvx : V.ι.base (⟨x, hx⟩ : ↥V) = x := rfl
  have hvy : V.ι.base (⟨y, hy⟩ : ↥V) = y := rfl
  have h' : (V.ι ≫ π).base (⟨y, hy⟩ : ↥V) ⤳ (V.ι ≫ π).base (⟨x, hx⟩ : ↥V) := by
    rw [eq_of_scheme_lem_143 V.ι π (⟨x, hx⟩ : ↥V), eq_of_scheme_lem_143 V.ι π (⟨y, hy⟩ : ↥V), hvx, hvy]
    exact specializes_iff_mem_closure.mpr h
  have hspec : (⟨y, hy⟩ : ↥V) ⤳ (⟨x, hx⟩ : ↥V) := h_step_23859.isInducing.specializes_iff.mp h'
  have hfin := hspec.map V.ι.base.hom.continuous
  rw [hvx, hvy] at hfin
  exact specializes_iff_mem_closure.mp hfin

private theorem aux_mem_lem_1719 [AlgebraicGeometry.IsReduced Y]
    (S : AuxNs3914 k Y aux_sym_9633) (i : ℕ) (hi : i < S.aux_sym_272)
    (C : Set ↥(S.schemeDef_270 (i + 1))) (η : ↥(S.schemeDef_270 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.schemeDef_270 i)) (aux_sym_600 : IsGenericPoint ((S.auxDef_9120 i).base η) C')
    (x : ↥(S.aux_sym_217 (i + 1)))
    (hx : (S.aux_sym_771 i).base x ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)))
    (hmem : (S.aux_sym_771 i).base x ∈ ⇑(S.auxDef_6486 i).base '' C') :
    x ∈ ⇑(S.auxDef_6486 (i + 1)).base '' C := by
  have h_step_51812 : IsGenericPoint ((S.auxDef_6486 (i + 1)).base η) (⇑(S.auxDef_6486 (i + 1)).base '' C) :=
    AuxNs6572.aux_lem_7632 (S.aux_sym_7417 (i + 1)) hη
  have h_step_18409 : IsGenericPoint ((S.auxDef_6486 i).base ((S.auxDef_9120 i).base η))
      (⇑(S.auxDef_6486 i).base '' C') :=
    AuxNs6572.aux_lem_7632 (S.aux_sym_7417 i) aux_sym_600
  have h_step_56189 : closure ({(S.auxDef_6486 (i + 1)).base η} : Set ↥(S.aux_sym_217 (i + 1)))
      = ⇑(S.auxDef_6486 (i + 1)).base '' C := h_step_51812
  have h_step_38542 : closure ({(S.auxDef_6486 i).base ((S.auxDef_9120 i).base η)} : Set ↥(S.aux_sym_217 i))
      = ⇑(S.auxDef_6486 i).base '' C' := h_step_18409
  have key : (S.auxDef_6486 i).base ((S.auxDef_9120 i).base η)
      = (S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base η) := by
    have h : (S.auxDef_9120 i ≫ S.auxDef_6486 i).base η
        = (S.auxDef_6486 (i + 1) ≫ S.aux_sym_771 i).base η := by
      rw [S.aux_eq_lem_12530 i]
    simpa using h
  have h_step_914 : (S.aux_sym_771 i).base x ∈
      closure ({(S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base η)} : Set ↥(S.aux_sym_217 i)) := by
    rw [← key, h_step_38542]
    exact hmem
  have hy₀ : (S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base η) ∉
      ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := by
    intro h_step_53078
    exact hx (closure_minimal (Set.singleton_subset_iff.mpr h_step_53078)
      ((S.sheafDef_18 i).support).2 h_step_914)
  obtain ⟨V, h_step_49860⟩ : ∃ V : (S.aux_sym_217 (i + 1)).Opens,
      V = (TopologicalSpace.Opens.map (S.aux_sym_771 i).base).obj (S.auxDef_6904 i) := ⟨_, rfl⟩
  have h_step_3844 : (V : Set ↥(S.aux_sym_217 (i + 1))) ⊆
      ⇑(S.aux_sym_771 i).base ⁻¹'
        ((S.auxDef_6904 i : (S.aux_sym_217 i).Opens) : Set ↥(S.aux_sym_217 i)) := by
    rw [h_step_49860]
    intro y hy
    exact hy
  have h_step_36207 : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ S.aux_sym_771 i) :=
    S.scheme_lem_7 i hi V h_step_3844
  have hxV : x ∈ V := by
    rw [h_step_49860]
    exact hx
  have hyV : (S.auxDef_6486 (i + 1)).base η ∈ V := by
    rw [h_step_49860]
    exact hy₀
  have h_step_7688 := mem_of_scheme_lem_14 (S.aux_sym_771 i) V
    (V.ι ≫ S.aux_sym_771 i).isOpenEmbedding hxV hyV h_step_914
  rw [← h_step_56189]
  exact h_step_7688

theorem aux_iff_lem_318 [AlgebraicGeometry.IsReduced Y]
    (S : AuxNs3914 k Y aux_sym_9633)
    (h_step_48821 : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) (i : ℕ) (hi : i < S.aux_sym_272)
    (C : Set ↥(S.schemeDef_270 (i + 1))) (η : ↥(S.schemeDef_270 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.schemeDef_270 i)) (aux_sym_600 : IsGenericPoint ((S.auxDef_9120 i).base η) C')
    (x : ↥(S.aux_sym_217 (i + 1)))
    (hx : (S.aux_sym_771 i).base x ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))) :
    ((S.aux_sym_771 i).base x ∈ ⇑(S.auxDef_6486 i).base '' C') ↔ (x ∈ ⇑(S.auxDef_6486 (i + 1)).base '' C) := by
  constructor
  · intro hmem
    exact aux_mem_lem_1719 S i hi C η hη C' aux_sym_600 x hx hmem
  · intro hxC
    exact aux_mem_lem_412 S i C η hη C' aux_sym_600 x hxC

end AuxNs3914

namespace AuxNs2584

theorem mem_of_scheme_sheaf_lem_14 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData)
    (x : ↥X) (hx : x ∈ ((I.comap f).support : Set ↥X)) :
    f.base x ∈ (I.support : Set ↥Z) := by
  rw [AuxNs6572.comap_eq_of_scheme_sheaf_lem_187] at hx
  exact hx

def schemeSheafDef_28 : schemeSheafDef_34.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

private theorem eq_of_scheme_lem_455 {W : Scheme.{u}} {Z₁ Z₂ : TopologicalSpace.Closeds ↥W}
    {U : W.Opens} (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    {A : Type u} (g : A → ↥W) (hg : ∀ a, g a ∈ (U : Set ↥W)) :
    g ⁻¹' (Z₁ : Set ↥W) = g ⁻¹' (Z₂ : Set ↥W) := by
  ext a
  constructor
  · intro ha
    have h2 : g a ∈ (Z₁ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [h] at h2
    exact h2.1
  · intro ha
    have h2 : g a ∈ (Z₂ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [← h] at h2
    exact h2.1

private theorem scheme_sheaf_eq_lem_5 {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens)
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    (V : W.affineOpens) (hV : (V.1 : Set ↥W) ⊆ (U : Set ↥W)) :
    (Scheme.IdealSheafData.vanishingIdeal Z₁).ideal V
      = (Scheme.IdealSheafData.vanishingIdeal Z₂).ideal V := by
  have hg : ∀ a, (V.2.fromSpec).base a ∈ (U : Set ↥W) := by
    intro a
    have ha : (V.2.fromSpec).base a ∈ (V.1 : Set ↥W) := by
      rw [← IsAffineOpen.range_fromSpec V.2]
      exact Set.mem_range_self a
    exact hV ha
  exact congrArg PrimeSpectrum.vanishingIdeal
    (eq_of_scheme_lem_455 h (fun a => (V.2.fromSpec).base a) hg)

theorem scheme_sheaf_lem_12 {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens) (x : ↥W) (hx : x ∈ (U : Set ↥W))
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W)) :
    schemeSheafComapDef_15 (Scheme.IdealSheafData.vanishingIdeal Z₁)
      (Scheme.IdealSheafData.vanishingIdeal Z₂) x := by
  refine (comap_iff_of_scheme_sheaf_lem_9 _ _ _).mpr ⟨U, hx, ?_⟩
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  refine congrArg _ ?_
  refine scheme_sheaf_eq_lem_5 Z₁ Z₂ U h _ ?_
  intro y hy
  obtain ⟨z, -, rfl⟩ := hy
  exact z.2

private theorem ideal_comap_eq_of_ring_hom_lem_2 {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (P Q : Ideal B) (hP : Ideal.comap φ P = ⊤) :
    Ideal.comap φ Q = Ideal.comap φ (P * Q) := by
  have h1 : (1 : A) ∈ Ideal.comap φ P := by
    rw [hP]
    exact Submodule.mem_top
  have h2 : φ (1 : A) ∈ P := Ideal.mem_comap.mp h1
  rw [map_one] at h2
  have h_step_41164 : P = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
    simpa using Ideal.mul_mem_left P x h2
  rw [h_step_41164, ← Ideal.one_eq_top, one_mul]

theorem comap_eq_of_scheme_sheaf_lem_93 {X Z : Scheme.{u}} (f : X ⟶ Z) (U : X.Opens)
    (I J : X.IdealSheafData) (K : Z.IdealSheafData)
    (hmul : I * J = K.comap f) (hI : I.comap U.ι = ⊤) :
    J.comap U.ι = K.comap (U.ι ≫ f) := by
  have hcomp : K.comap (U.ι ≫ f) = (K.comap f).comap U.ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hcomp, ← hmul]
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J U.ι V,
    AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I * J) U.ι V]
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  refine ideal_comap_eq_of_ring_hom_lem_2 _ _ _ ?_
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I U.ι V, hI]
  simp

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  [AlgebraicGeometry.QuasiCompact aux_sym_9633]

omit [AlgebraicGeometry.QuasiCompact aux_sym_9633] in
theorem aux_le_lem_7975 (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) :
    ∀ i ≤ (D.auxDef_5775 A).aux_sym_272,
      AlgebraicGeometry.IsNoetherian ((D.auxDef_5775 A).aux_sym_217 i) :=
  fun i hi => (D.auxDef_5775 A).aux_lem_28306 i hi

private theorem sheaf_le_lem_3 (D : AuxNs5119 k Y aux_sym_9633)
    (A : schemeSheafListDef_50.{u}) :
    ∀ (i : ℕ), i ≤ (D.auxDef_5775 A).aux_sym_272 →
      ∀ E : ((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 i).IdealSheafData,
        E ∈ (schemeDef_185 k Y aux_sym_9633 D A).boundary i →
        ∀ x : ↥((D.auxDef_5775 A).aux_sym_217 i),
          x ∈ (E.support : Set ↥((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 i)) →
          ¬ (D.auxDef_5775 A).auxDef_132 i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x hx aux_sym_446
      rw [(schemeDef_185 k Y aux_sym_9633 D A).boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx aux_sym_446
      have hilt : i < (schemeDef_185 k Y aux_sym_9633 D A).length := hi
      rw [(schemeDef_185 k Y aux_sym_9633 D A).aux_lem_24678 i hilt, List.mem_append] at hE
      have h_step_42591 := ((D.auxDef_5775 A).aux_iff_lem_1991 i x).mp aux_sym_446
      rcases hE with hE | hE
      · obtain ⟨E', h_step_42058, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap ((schemeDef_185 k Y aux_sym_9633 D A).aux_sym_1013 i)).support :
            Set ↥((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (AuxNs6572.comap_le_of_scheme_sheaf_lem_15
              ((schemeDef_185 k Y aux_sym_9633 D A).aux_sym_1013 i)
              ((schemeDef_185 k Y aux_sym_9633 D A).center i) E') hx
        have h_step_8116 : ((schemeDef_185 k Y aux_sym_9633 D A).aux_sym_1013 i).base x ∈
            (E'.support : Set ↥((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 i)) :=
          mem_of_scheme_sheaf_lem_14 ((schemeDef_185 k Y aux_sym_9633 D A).aux_sym_1013 i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' h_step_42058 _ h_step_8116 h_step_42591.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [(schemeDef_185 k Y aux_sym_9633 D A).comap_eq_lem_22 i] at hx
        have h_step_8116 : ((schemeDef_185 k Y aux_sym_9633 D A).aux_sym_1013 i).base x ∈
            (((schemeDef_185 k Y aux_sym_9633 D A).center i).support :
              Set ↥((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 i)) :=
          mem_of_scheme_sheaf_lem_14 ((schemeDef_185 k Y aux_sym_9633 D A).aux_sym_1013 i)
            ((schemeDef_185 k Y aux_sym_9633 D A).center i) x hx
        exact h_step_42591.1 h_step_8116

theorem of_sheaf_lem_18 (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u})
    (i : ℕ) (hi : i ≤ (D.auxDef_5775 A).aux_sym_272)
    (E : ((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 i).IdealSheafData)
    (hE : E ∈ (schemeDef_185 k Y aux_sym_9633 D A).boundary i)
    (x : ↥((D.auxDef_5775 A).aux_sym_217 i))
    (hx : x ∈ (E.support : Set ↥((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 i))) :
    ¬ (D.auxDef_5775 A).auxDef_132 i x :=
  sheaf_le_lem_3 D A i hi E hE x hx

private theorem aux_eq_lem_6030 {A B : Scheme.{u}} {f g : A ⟶ B}
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiCompact g] (h : f = g) :
    AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g := by
  subst h
  rfl

private theorem scheme_comap_eq_lem {W B X : Scheme.{u}} (j : W ⟶ B) (e : X ≅ B)
    [AlgebraicGeometry.QuasiCompact j] [AlgebraicGeometry.QuasiCompact (j ≫ e.inv)] :
    (AlgebraicGeometry.Scheme.Hom.ker j).comap e.hom
      = AlgebraicGeometry.Scheme.Hom.ker (j ≫ e.inv) := by
  have h2 : (j ≫ e.inv) ≫ e.hom = j := by simp
  have : AlgebraicGeometry.QuasiCompact ((j ≫ e.inv) ≫ e.hom) := by
    rw [h2]
    infer_instance
  have h3 : AlgebraicGeometry.Scheme.Hom.ker j
      = AlgebraicGeometry.Scheme.Hom.ker ((j ≫ e.inv) ≫ e.hom) := aux_eq_lem_6030 h2.symm
  rw [h3]
  exact AuxNs6572.comap_eq_of_scheme_lem_22 (j ≫ e.inv) e.hom

private theorem scheme_eq_lem_79 {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    have h_step_3470 : (RingHom.ker
        (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1))).IsRadical := by
      rw [RingHom.ker_eq_comap_bot]
      exact Ideal.isRadical_bot.comap _
    exact le_trans (Ideal.radical_mono h1) h_step_3470
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

private theorem eq_of_scheme_sheaf_lem_228 {Z W : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (I : Z.IdealSheafData) (f : W ⟶ Z)
    (h : I = AlgebraicGeometry.Scheme.Hom.ker f) : I.radical = I := by
  subst h
  exact scheme_eq_lem_79 f

theorem scheme_sheaf_lem_16 [AlgebraicGeometry.IsReduced Y]
    (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u})
    (aux_sym_446 : IsClosed (Set.range ⇑((D.auxDef_5775 A).auxDef_6486 0).base)) :
    (schemeDef_185 k Y aux_sym_9633 D A).ideal 0 =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((D.auxDef_5775 A).auxDef_6486 0).base, aux_sym_446⟩ :
          TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 0)) := by
  have hB : (D.auxDef_5775 A).schemeSheafDef_64 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (schemeDef_185 k Y aux_sym_9633 D A).isoZero.inv) :=
    AuxNs3914.scheme_eq_lem_71 (D.auxDef_5775 A)
  have hA : (schemeDef_185 k Y aux_sym_9633 D A).ideal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (schemeDef_185 k Y aux_sym_9633 D A).isoZero.inv) := by
    rw [AuxNs1599.aux_sym_3230, AuxNs6572.AuxStruct71.aux_eq_lem_621]
    exact scheme_comap_eq_lem D.emb (schemeDef_185 k Y aux_sym_9633 D A).isoZero
  have hsupp : (⟨Set.range ⇑((D.auxDef_5775 A).auxDef_6486 0).base, aux_sym_446⟩ :
      TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 0))
      = ((D.auxDef_5775 A).schemeSheafDef_64 0).support :=
    TopologicalSpace.Closeds.ext
      (Scheme.IdealSheafData.range_subschemeι ((D.auxDef_5775 A).schemeSheafDef_64 0))
  have h_step_3470 : ((D.auxDef_5775 A).schemeSheafDef_64 0).radical = (D.auxDef_5775 A).schemeSheafDef_64 0 :=
    eq_of_scheme_sheaf_lem_228 ((D.auxDef_5775 A).schemeSheafDef_64 0)
      (D.emb ≫ (schemeDef_185 k Y aux_sym_9633 D A).isoZero.inv) hB
  have key : Scheme.IdealSheafData.vanishingIdeal
      (⟨Set.range ⇑((D.auxDef_5775 A).auxDef_6486 0).base, aux_sym_446⟩ :
        TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 0))
      = (D.auxDef_5775 A).schemeSheafDef_64 0 := by
    rw [hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
    exact h_step_3470
  exact hA.trans (hB.symm.trans key.symm)

def schemeSheafDef_16 (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) (i : ℕ) : Prop :=
  ∀ C ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 i),
  ∀ ξ : ↥((D.auxDef_5775 A).schemeDef_270 i), IsGenericPoint ξ C →
  ∀ hC : IsClosed (⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C),
    schemeSheafComapDef_15 ((schemeDef_185 k Y aux_sym_9633 D A).ideal i)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C, hC⟩ :
            TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 i)))
        (((D.auxDef_5775 A).auxDef_6486 i).base ξ) ∧
      aux_sym_9990 ((schemeDef_185 k Y aux_sym_9633 D A).ideal i)
        (((D.auxDef_5775 A).auxDef_6486 i).base ξ) = 1

private theorem eq_of_scheme_lem_428 {X : Scheme.{u}} (x : ↥X)
    (h_step_16375 : IsField ↑(X.presheaf.stalk x)) (y : ↥X) (hy : y ⤳ x) : y = x := by
  have hrange : Set.range ⇑(X.fromSpecStalk x).base = {z : ↥X | z ⤳ x} := by
    rw [AlgebraicGeometry.Scheme.range_fromSpecStalk]
  have hy' : y ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact hy
  have hx' : x ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact specializes_refl x
  obtain ⟨a, ha⟩ := hy'
  obtain ⟨b, hb⟩ := hx'
  have hab : a = b := by
    let : Field ↑(X.presheaf.stalk x) := h_step_16375.toField
    have key : ∀ p q : PrimeSpectrum ↑(X.presheaf.stalk x), p = q := fun p q =>
      Subsingleton.elim p q
    exact key a b
  exact ha.symm.trans ((congrArg (fun t => (X.fromSpecStalk x).base t) hab).trans hb)

private theorem mem_of_scheme_lem_27 {X : Scheme.{u}} (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) :
    closure ({x} : Set ↥X) ∈ irreducibleComponents ↥X := by
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro S hS hsub
  obtain ⟨y, hy⟩ := QuasiSober.sober hS.closure isClosed_closure
  have hy2 : closure ({y} : Set ↥X) = closure S := hy
  have hxS : x ∈ closure S := subset_closure (hsub (subset_closure rfl))
  have hyx : y = x := by
    refine h y (specializes_iff_mem_closure.mpr ?_)
    rw [hy2]
    exact hxS
  rw [hyx] at hy2
  rw [hy2]
  exact subset_closure

private theorem eq_of_scheme_lem_346 {X B : Scheme.{u}} (e : X ≅ B) (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) (w : ↥B) (hw : w ⤳ e.hom.base x) :
    w = e.hom.base x := by
  have hcont : Continuous ⇑e.inv.base := e.inv.base.hom.continuous
  have h1 : e.inv.base w ⤳ e.inv.base (e.hom.base x) := hw.map hcont
  have h2 : e.inv.base (e.hom.base x) = x := by
    rw [← eq_of_scheme_lem_143 e.hom e.inv x, e.hom_inv_id]
    simp
  rw [h2] at h1
  have h3 := h _ h1
  have h4 : e.hom.base (e.inv.base w) = w := by
    rw [← eq_of_scheme_lem_143 e.inv e.hom w, e.inv_hom_id]
    simp
  rw [← h4, h3]

private theorem of_scheme_lem_20 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u})
    (ξ : ↥((D.auxDef_5775 A).schemeDef_270 0)) :
    ¬ IsField ↑(((D.auxDef_5775 A).aux_sym_217 0).presheaf.stalk
      (((D.auxDef_5775 A).auxDef_6486 0).base ξ)) := by
  intro h_step_16375
  have hB : (D.auxDef_5775 A).schemeSheafDef_64 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (schemeDef_185 k Y aux_sym_9633 D A).isoZero.inv) :=
    AuxNs3914.scheme_eq_lem_71 (D.auxDef_5775 A)
  have hcomap : (AlgebraicGeometry.Scheme.Hom.ker D.emb).comap
        (schemeDef_185 k Y aux_sym_9633 D A).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (schemeDef_185 k Y aux_sym_9633 D A).isoZero.inv) :=
    scheme_comap_eq_lem D.emb (schemeDef_185 k Y aux_sym_9633 D A).isoZero
  have h_step_24302 : ((D.auxDef_5775 A).auxDef_6486 0).base ξ ∈
      ((((D.auxDef_5775 A).schemeSheafDef_64 0).support) : Set ↥((D.auxDef_5775 A).aux_sym_217 0)) := by
    rw [← Scheme.IdealSheafData.range_subschemeι ((D.auxDef_5775 A).schemeSheafDef_64 0)]
    exact ⟨ξ, rfl⟩
  have hz : (schemeDef_185 k Y aux_sym_9633 D A).isoZero.hom.base
        (((D.auxDef_5775 A).auxDef_6486 0).base ξ)
      ∈ ((AlgebraicGeometry.Scheme.Hom.ker D.emb).support : Set ↥D.aux_sym_2645) := by
    refine mem_of_scheme_sheaf_lem_14 (schemeDef_185 k Y aux_sym_9633 D A).isoZero.hom
      (AlgebraicGeometry.Scheme.Hom.ker D.emb) _ ?_
    rw [hcomap, ← hB]
    exact h_step_24302
  have h_step_125 : ∀ y, y ⤳ ((D.auxDef_5775 A).auxDef_6486 0).base ξ
      → y = ((D.auxDef_5775 A).auxDef_6486 0).base ξ :=
    fun y hy => eq_of_scheme_lem_428 _ h_step_16375 y hy
  have hcomp := mem_of_scheme_lem_27
    ((schemeDef_185 k Y aux_sym_9633 D A).isoZero.hom.base (((D.auxDef_5775 A).auxDef_6486 0).base ξ))
    (eq_of_scheme_lem_346 (schemeDef_185 k Y aux_sym_9633 D A).isoZero
      (((D.auxDef_5775 A).auxDef_6486 0).base ξ) h_step_125)
  exact D.fld_1829 _ hcomp
    (closure_minimal (Set.singleton_subset_iff.mpr hz)
      (AlgebraicGeometry.Scheme.Hom.ker D.emb).support.2)

private theorem aux_sym_8233 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) :
    schemeSheafDef_16 D A 0 := by
  classical
  intro C hC ξ hξ h_step_42087
  have : AlgebraicGeometry.IsLocallyNoetherian ((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 0) :=
    ((D.auxDef_5775 A).aux_lem_28306 0 (Nat.zero_le _)).toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace ↥((D.auxDef_5775 A).schemeDef_270 0) :=
    (D.auxDef_5775 A).aux_sym_4934 (aux_le_lem_7975 D A) 0
      (Nat.zero_le _)
  have h_step_13798 := (D.auxDef_5775 A).aux_sym_7417 0
  have h_step_47618 : IsClosed (Set.range ⇑((D.auxDef_5775 A).auxDef_6486 0).base) := h_step_13798.isClosed_range
  have h_step_26498 := scheme_sheaf_lem_16 D A h_step_47618
  set aux_sym_9380 : Set ↥((D.auxDef_5775 A).aux_sym_217 0) :=
    ⋃ C'' ∈ (irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 0) \ {C}),
      ⇑((D.auxDef_5775 A).auxDef_6486 0).base '' C'' with h_step_23683
  have hfin : (irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 0) \ {C}).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
  have h_step_51545 : IsClosed aux_sym_9380 := by
    rw [h_step_23683]
    exact hfin.isClosed_biUnion (fun C'' hC'' =>
      h_step_13798.isClosedMap _ (isClosed_of_mem_irreducibleComponents C'' hC''.1))
  have hxU : ((D.auxDef_5775 A).auxDef_6486 0).base ξ ∈ aux_sym_9380ᶜ := by
    intro hmem
    rw [h_step_23683] at hmem
    obtain ⟨C'', h_step_9597, hxim⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨z, h_step_39100, hz⟩ := hxim
    have h_step_33580 : z = ξ := h_step_13798.injective hz
    subst h_step_33580
    have hsub : C ⊆ C'' := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_step_39100)
        (isClosed_of_mem_irreducibleComponents C'' h_step_9597.1)
    exact h_step_9597.2 (subset_antisymm (hC.2 h_step_9597.1.1 hsub) hsub)
  have h_step_7444 : (Set.range ⇑((D.auxDef_5775 A).auxDef_6486 0).base) ∩ aux_sym_9380ᶜ
      = (⇑((D.auxDef_5775 A).auxDef_6486 0).base '' C) ∩ aux_sym_9380ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      by_cases hz : z ∈ C
      · exact ⟨z, hz, rfl⟩
      · refine absurd ?_ hy
        rw [h_step_23683]
        refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩
          ⟨z, mem_irreducibleComponent, rfl⟩
        intro h
        exact hz (h ▸ mem_irreducibleComponent)
    · rintro ⟨⟨z, hzC, rfl⟩, hy⟩
      exact ⟨⟨z, rfl⟩, hy⟩
  have hgen : IsGenericPoint (((D.auxDef_5775 A).auxDef_6486 0).base ξ)
      (⇑((D.auxDef_5775 A).auxDef_6486 0).base '' C) :=
    AuxNs6572.aux_lem_7632 h_step_13798 hξ
  have hmax : Maximal (fun s => IsIrreducible s ∧
      s ⊆ (Set.range ⇑((D.auxDef_5775 A).auxDef_6486 0).base))
      (⇑((D.auxDef_5775 A).auxDef_6486 0).base '' C) := by
    constructor
    · exact ⟨hC.1.image _ h_step_13798.continuous.continuousOn, Set.image_subset_range _ _⟩
    · rintro b ⟨h_step_3917, h_step_42392⟩ hsub y hy
      have hpre : IsIrreducible (⇑((D.auxDef_5775 A).auxDef_6486 0).base ⁻¹' b) :=
        AuxNs6572.aux_lem_15791 h_step_13798.isEmbedding h_step_3917 h_step_42392
      have h_step_30178 : C ⊆ ⇑((D.auxDef_5775 A).auxDef_6486 0).base ⁻¹' b :=
        fun z hz => hsub ⟨z, hz, rfl⟩
      have hle := hC.2 hpre h_step_30178
      obtain ⟨z, rfl⟩ := h_step_42392 hy
      exact ⟨z, hle hy, rfl⟩
  have h_step_16375 := of_scheme_lem_20 D A ξ
  refine ⟨?_, ?_⟩
  · rw [h_step_26498]
    exact scheme_sheaf_lem_12 _ _ ⟨aux_sym_9380ᶜ, h_step_51545.isOpen_compl⟩ _ hxU h_step_7444
  · rw [h_step_26498]
    exact AuxNs6572.scheme_sheaf_eq_lem_27 _ _ _ hmax hgen h_step_16375

private theorem aux_sym_8181 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u})
    (i : ℕ) (hi : i + 1 ≤ (D.auxDef_5775 A).aux_sym_272) (ih : schemeSheafDef_16 D A i) :
    schemeSheafDef_16 D A (i + 1) := by
  classical
  intro C hC η h_step_36495 h_step_42087
  have hN := aux_le_lem_7975 D A
  have hi' : i < (D.auxDef_5775 A).aux_sym_272 := Nat.lt_of_succ_le hi
  have hilt : i < (schemeDef_185 k Y aux_sym_9633 D A).length := hi'
  obtain ⟨C', h_step_53768, aux_sym_600, hfr⟩ :=
    (D.auxDef_5775 A).aux_mem_lem_1344 hN i hi' C hC η h_step_36495
  have h_step_47070 : IsClosed (⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C') :=
    ((D.auxDef_5775 A).aux_sym_7417 i).isClosedMap _
      (isClosed_of_mem_irreducibleComponents C' h_step_53768)
  obtain ⟨h_step_30175, h_step_26621⟩ := ih C' h_step_53768 _ aux_sym_600 h_step_47070
  obtain ⟨V, hxV, h_step_46993⟩ := (comap_iff_of_scheme_sheaf_lem_9 _ _ _).mp h_step_30175
  obtain ⟨V', hV'⟩ : ∃ V' : ((D.auxDef_5775 A).aux_sym_217 i).Opens, V' = V := ⟨V, rfl⟩
  have h_step_2030 : ((D.auxDef_5775 A).auxDef_6486 i).base (((D.auxDef_5775 A).auxDef_9120 i).base η)
      = ((D.auxDef_5775 A).aux_sym_771 i).base (((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η) := by
    have h : ((D.auxDef_5775 A).auxDef_9120 i ≫ (D.auxDef_5775 A).auxDef_6486 i).base η
        = ((D.auxDef_5775 A).auxDef_6486 (i + 1) ≫ (D.auxDef_5775 A).aux_sym_771 i).base η := by
      rw [(D.auxDef_5775 A).aux_eq_lem_12530 i]
    simpa using h
  have hnot :=
    (D.auxDef_5775 A).aux_lem_14645 i C' h_step_53768 hfr _ aux_sym_600
  have h_step_4201 : ((D.auxDef_5775 A).auxDef_6486 i).base (((D.auxDef_5775 A).auxDef_9120 i).base η)
      ∈ V' := by
    rw [hV']; exact hxV
  have h_step_31024 : ((schemeDef_185 k Y aux_sym_9633 D A).ideal i).comap V'.ι
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C', h_step_47070⟩ :
            TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 i))).comap V'.ι := by
    rw [hV']; exact h_step_46993
  obtain ⟨U, h_step_6651⟩ : ∃ U : ((D.auxDef_5775 A).aux_sym_217 (i + 1)).Opens,
      U = (TopologicalSpace.Opens.map ((D.auxDef_5775 A).aux_sym_771 i).base).obj
        (V' ⊓ (D.auxDef_5775 A).auxDef_6904 i) := ⟨_, rfl⟩
  have h_step_25699 : (U : Set ↥((D.auxDef_5775 A).aux_sym_217 (i + 1))) ⊆
      ⇑((D.auxDef_5775 A).aux_sym_771 i).base ⁻¹'
        (((D.auxDef_5775 A).auxDef_6904 i : ((D.auxDef_5775 A).aux_sym_217 i).Opens) :
          Set ↥((D.auxDef_5775 A).aux_sym_217 i)) := by
    rw [h_step_6651]
    intro y hy
    exact hy.2
  have h_step_43743 : ∀ y : ↥U, ((D.auxDef_5775 A).aux_sym_771 i).base (U.ι.base y) ∉
      (((D.auxDef_5775 A).sheafDef_18 i).support :
        Set ↥((D.auxDef_5775 A).aux_sym_217 i)) := by
    intro y
    exact h_step_25699 y.2
  have hxU : ((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η ∈ U := by
    rw [h_step_6651]
    have h1 : ((D.auxDef_5775 A).aux_sym_771 i).base
        (((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η) ∈ V' := by
      rw [← h_step_2030]; exact h_step_4201
    have h2 : ((D.auxDef_5775 A).aux_sym_771 i).base
        (((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η)
        ∈ (D.auxDef_5775 A).auxDef_6904 i := by
      rw [← h_step_2030]; exact hnot
    exact ⟨h1, h2⟩
  have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i) :=
    AuxNs3914.scheme_lem_7 (D.auxDef_5775 A) i hi' U h_step_25699
  have h_step_36500 : ((schemeDef_185 k Y aux_sym_9633 D A).aux_decl_737 i).comap U.ι = ⊤ := by
    refine AuxNs6572.comap_eq_of_scheme_sheaf_lem_174 _ _ ?_
    rw [Set.disjoint_left]
    intro y hy hmem
    rw [(schemeDef_185 k Y aux_sym_9633 D A).comap_eq_lem_22 i] at hmem
    exact absurd (mem_of_scheme_sheaf_lem_14
      ((schemeDef_185 k Y aux_sym_9633 D A).aux_sym_1013 i) _ y hmem) (h_step_25699 hy)
  have aux_sym_5952 : ((schemeDef_185 k Y aux_sym_9633 D A).ideal (i + 1)).comap U.ι
      = ((schemeDef_185 k Y aux_sym_9633 D A).ideal i).comap
          (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i) :=
    comap_eq_of_scheme_sheaf_lem_93 _ U _ _ _
      ((schemeDef_185 k Y aux_sym_9633 D A).fld_2193 i hilt) h_step_36500
  have hle : U ≤ (TopologicalSpace.Opens.map ((D.auxDef_5775 A).aux_sym_771 i).base).obj V' := by
    rw [h_step_6651]
    intro y hy
    exact hy.1
  have h_step_21239 : ((schemeDef_185 k Y aux_sym_9633 D A).ideal i).comap
        (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i)
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C', h_step_47070⟩ :
            TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 i))).comap
          (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_20
      ((D.auxDef_5775 A).aux_sym_771 i) V' U hle _ _ h_step_31024
  have hLHS : (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C', h_step_47070⟩ :
          TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 i))).comap
        (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i)
      = Scheme.IdealSheafData.vanishingIdeal
          (AuxNs6572.schemeDef_262 U.ι
            (⟨⇑((D.auxDef_5775 A).auxDef_6486 (i + 1)).base '' C, h_step_42087⟩ :
              TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 (i + 1)))) := by
    refine AuxNs6572.scheme_sheaf_eq_lem_14
      (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i) _ _ ?_
    ext y
    have hcb := eq_of_scheme_lem_143 U.ι ((D.auxDef_5775 A).aux_sym_771 i) y
    have hiff := AuxNs3914.aux_iff_lem_318
      (D.auxDef_5775 A) hN i hi' C η h_step_36495 C' aux_sym_600 (U.ι.base y) (h_step_43743 y)
    constructor
    · intro hy
      have hy1 : U.ι.base y ∈ ⇑((D.auxDef_5775 A).auxDef_6486 (i + 1)).base '' C := hy
      have hy2 : ((D.auxDef_5775 A).aux_sym_771 i).base (U.ι.base y)
          ∈ ⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C' := hiff.mpr hy1
      have h_step_40754 : (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i).base y
          ∈ ⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C' := by
        rw [hcb]; exact hy2
      exact h_step_40754
    · intro hy
      have hy1 : (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i).base y
          ∈ ⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C' := hy
      have hy2 : ((D.auxDef_5775 A).aux_sym_771 i).base (U.ι.base y)
          ∈ ⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C' := by
        rw [← hcb]; exact hy1
      exact hiff.mp hy2
  refine ⟨(comap_iff_of_scheme_sheaf_lem_9 _ _ _).mpr ⟨U, hxU, ?_⟩, ?_⟩
  · exact aux_sym_5952.trans (h_step_21239.trans (hLHS.trans
      (AuxNs6572.scheme_sheaf_lem_9 U.ι
        (⟨⇑((D.auxDef_5775 A).auxDef_6486 (i + 1)).base '' C, h_step_42087⟩ :
          TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 (i + 1)))).symm))
  · have e1 := AuxNs6572.comap_eq_of_scheme_sheaf_lem_133 U.ι
      ((schemeDef_185 k Y aux_sym_9633 D A).ideal (i + 1))
      (⟨((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η, hxU⟩ : ↥U)
    have e2 := AuxNs6572.comap_eq_of_scheme_sheaf_lem_133
      (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i) ((schemeDef_185 k Y aux_sym_9633 D A).ideal i)
      (⟨((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η, hxU⟩ : ↥U)
    have h_step_7634 : (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i).base
        (⟨((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η, hxU⟩ : ↥U)
        = ((D.auxDef_5775 A).auxDef_6486 i).base (((D.auxDef_5775 A).auxDef_9120 i).base η) := by
      rw [eq_of_scheme_lem_143 U.ι ((D.auxDef_5775 A).aux_sym_771 i)
        (⟨((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η, hxU⟩ : ↥U)]
      exact h_step_2030.symm
    calc AuxNs6572.aux_sym_9990 ((schemeDef_185 k Y aux_sym_9633 D A).ideal (i + 1))
          (((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η)
        = AuxNs6572.aux_sym_9990 (((schemeDef_185 k Y aux_sym_9633 D A).ideal (i + 1)).comap U.ι)
            (⟨((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η, hxU⟩ : ↥U) := e1.symm
      _ = AuxNs6572.aux_sym_9990 (((schemeDef_185 k Y aux_sym_9633 D A).ideal i).comap
            (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i))
            (⟨((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η, hxU⟩ : ↥U) := by rw [aux_sym_5952]
      _ = AuxNs6572.aux_sym_9990 ((schemeDef_185 k Y aux_sym_9633 D A).ideal i)
            ((U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i).base
              (⟨((D.auxDef_5775 A).auxDef_6486 (i + 1)).base η, hxU⟩ : ↥U)) := e2
      _ = AuxNs6572.aux_sym_9990 ((schemeDef_185 k Y aux_sym_9633 D A).ideal i)
            (((D.auxDef_5775 A).auxDef_6486 i).base
              (((D.auxDef_5775 A).auxDef_9120 i).base η)) := by rw [h_step_7634]
      _ = 1 := h_step_26621

private theorem le_of_scheme_lem_14 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) :
    ∀ i : ℕ, i ≤ (D.auxDef_5775 A).aux_sym_272 → schemeSheafDef_16 D A i := by
  intro i
  induction i with
  | zero => intro _; exact aux_sym_8233 D A
  | succ i ih => intro hi; exact aux_sym_8181 D A i hi (ih (Nat.le_of_succ_le hi))

theorem aux_lem_17860 [AlgebraicGeometry.IsReduced Y] (D : AuxNs5119 k Y aux_sym_9633)
    (A : schemeSheafListDef_50.{u}) (i : ℕ) (hi : i ≤ (D.auxDef_5775 A).aux_sym_272) :
    schemeSheafDef_16 D A i :=
  le_of_scheme_lem_14 D A i hi

theorem scheme_le_lem_7 (A : schemeSheafListDef_50.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
      [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (i : ℕ),
      i ≤ (D.auxDef_5775 A).aux_sym_272 →
        TopologicalSpace.NoetherianSpace ↥((D.auxDef_5775 A).schemeDef_270 i) := by
  intro k _ _ Y _ _ aux_sym_9633 _ _ D i hi
  exact (D.auxDef_5775 A).aux_sym_4934 (aux_le_lem_7975 D A) i hi

theorem scheme_le_lem_4 (A : schemeSheafListDef_50.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
      [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (i : ℕ),
      i ≤ (D.auxDef_5775 A).aux_sym_272 →
        Topology.IsClosedEmbedding ⇑((D.auxDef_5775 A).auxDef_6486 i).base := by
  intro k _ _ Y _ _ aux_sym_9633 _ _ D i _
  exact (D.auxDef_5775 A).aux_sym_7417 i

theorem scheme_le_lem_14 (A : schemeSheafListDef_50.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
      [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (i : ℕ),
      i ≤ (D.auxDef_5775 A).aux_sym_272 →
      ∀ C ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 i),
      ∀ ξ : ↥((D.auxDef_5775 A).schemeDef_270 i), IsGenericPoint ξ C →
      ∀ E ∈ (schemeDef_185 k Y aux_sym_9633 D A).boundary i,
        ((D.auxDef_5775 A).auxDef_6486 i).base ξ ∉
          (E.support : Set ↥((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 i)) := by
  intro k _ _ Y _ _ aux_sym_9633 _ _ D i hi C hC ξ hξ E hE hx
  exact of_sheaf_lem_18 D A i hi E hE _ hx
    (AuxNs3914.aux_lem_7765 (D.auxDef_5775 A)
      (aux_le_lem_7975 D A) i hi C hC ξ hξ)

theorem scheme_le_lem_13 (A : schemeSheafListDef_50.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
      [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (i : ℕ),
      i ≤ (D.auxDef_5775 A).aux_sym_272 →
      ∀ C ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 i),
      ∀ ξ : ↥((D.auxDef_5775 A).schemeDef_270 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C),
        schemeSheafComapDef_15 ((schemeDef_185 k Y aux_sym_9633 D A).ideal i)
            (schemeSheafDef_28 ((D.auxDef_5775 A).aux_sym_217 i)
              ⟨⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C, hC⟩)
            (((D.auxDef_5775 A).auxDef_6486 i).base ξ) ∧
          aux_sym_9990 ((schemeDef_185 k Y aux_sym_9633 D A).ideal i)
            (((D.auxDef_5775 A).auxDef_6486 i).base ξ) = 1 := by
  intro k _ _ Y _ _ aux_sym_9633 _ _ D i hi C hC ξ hξ h_step_42087
  exact aux_lem_17860 D A i hi C hC ξ hξ h_step_42087

theorem aux_lem_31048 (A : schemeSheafListDef_50.{u}) :
    SchemeStruct8 schemeSheafDef_28 A :=
  { aux_sym_4934 := scheme_le_lem_7 A
    aux_sym_7417 := scheme_le_lem_4 A
    scheme_fld_7 := scheme_le_lem_14 A
    scheme_fld_25 := scheme_le_lem_13 A }

theorem subset_of_sheaf_lem_7 [AlgebraicGeometry.IsReduced Y]
    (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) (i : ℕ) (hi : i ≤ (D.auxDef_5775 A).aux_sym_272)
    (C : Set ↥((D.auxDef_5775 A).schemeDef_270 i))
    (hC : C ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 i))
    (E : ((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 i).IdealSheafData)
    (hE : E ∈ (schemeDef_185 k Y aux_sym_9633 D A).boundary i) :
    ¬ (⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C ⊆
        (E.support : Set ↥((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 i))) := by
  intro hsub
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  exact scheme_le_lem_14 A k Y aux_sym_9633 D i hi C hC ξ hξ E hE
    (hsub ⟨ξ, hξ.mem, rfl⟩)

end AuxNs2584

end AuxNs6572

end
