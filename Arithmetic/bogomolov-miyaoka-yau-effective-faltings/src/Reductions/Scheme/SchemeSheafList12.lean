import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafFinset2
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafEqZero
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHomNe
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeMod12
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem aux_lem_28144 {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) : IsClopen K := by
  have hKc : IsClosed K := isClosed_of_mem_irreducibleComponents K hK
  have hcompl : Kᶜ = ⋃₀ (irreducibleComponents S \ {K}) := by
    ext x
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents .., ?_⟩, ?_⟩
      · simp only [Set.mem_singleton_iff]
        intro h
        exact hx (by rw [← h]; exact (irreducibleComponent_property x).2.1 rfl)
      · exact (irreducibleComponent_property x).2.1 rfl
    · rintro ⟨C, ⟨hC, hCK⟩, hxC⟩ hxK
      have aux_sym_8036 : C ≠ K := by
        intro h
        exact hCK (by simp [h])
      exact Set.disjoint_left.mp (hsep C hC K hK aux_sym_8036) hxC hxK
  have h_step_55428 : (irreducibleComponents S).Finite := NoetherianSpace.finite_irreducibleComponents
  have hfin : (irreducibleComponents S \ {K}).Finite :=
    Set.Finite.subset h_step_55428 Set.sdiff_subset
  refine ⟨hKc, ?_⟩
  rw [← isClosed_compl_iff, hcompl, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)

theorem aux_subset_lem_184 {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) {x : S} (hx : x ∈ K) :
    connectedComponent x ⊆ K :=
  (aux_lem_28144 hsep hK).connectedComponent_subset hx

namespace aux_sym_694

private theorem aux_lem_32132 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := List.getElem_mem hj
  have hDiv : schemeSheafDef_14 T.aux_sym_535 (T.boundary.get ⟨j, hj⟩) :=
    ((iff_of_scheme_sheaf_lem_39 T.aux_sym_535 T.boundary).mp hV.aux_sym_2968).1 _ hmem
  exact ((iff_of_scheme_sheaf_lem_36 _ _).mp hDiv).2

private theorem aux_lem_32990 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (j : ℕ) (hj : j < T.boundary.length) :
    NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.aux_lem_606
  have : NoetherianSpace ↥T.scheme := inferInstance
  exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι).isInducing.noetherianSpace

private theorem scheme_ne_lem {X Z : Scheme.{u}} (hX : NoetherianSpace ↥X) (V : X.Opens)
    (g : X ⟶ Z) (x : ↥X) (hx : x ∈ V) :
    AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g) ≠ ⊤ := by
  have := hX
  have : NoetherianSpace ↥V.toScheme := inferInstanceAs (NoetherianSpace ↥(V : Set ↥X))
  intro h
  have : AlgebraicGeometry.QuasiCompact (V.ι ≫ g) := ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have hx' : x ∈ Set.range ⇑V.ι := by simpa using hx
  obtain ⟨y, hy⟩ := hx'
  have h3 : ⇑g x ∈ ((AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g)).support : Set ↥Z) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
    exact subset_closure ⟨y, by simp [hy]⟩
  rw [h] at h3
  simp at h3

theorem comap_lem_24 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (h_step_35767 : T.auxDef_9185 hV.fld_2769) (j : ℕ) (hj : j < T.boundary.length)
    (aux_sym_5944 : aux_sym_694.schemeSheafDef_33 T j hj = ⊤) :
    AuxNs2963
      ((aux_sym_694.sheafComapDef_5 T).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have := hV.fld_2769
  have aux_sym_4595 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) :=
    aux_lem_32132 T hV j hj
  have h_step_44714 : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    aux_lem_32990 T hV j hj
  have := h_step_44714
  have h_step_43223 : AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult := h_step_35767
  have hcs : aux_sym_2398 T.ideal T.mult = (T.ideal.support : Set ↥T.scheme) :=
    aux_eq_lem_5882 T.base T.aux_sym_535 T.ideal T.mult h_step_43223 hV.one_le_mult
  have hdisj : ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      C₁ ≠ C₂ → Disjoint C₁ C₂ :=
    aux_lem_20295 T.base (T.boundary.get ⟨j, hj⟩).subscheme
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) aux_sym_4595
  have hopen := aux_sym_4263 T hV j hj
  rw [aux_sym_694.scheme_subset_lem_3 T j hj hopen] at aux_sym_5944
  have hI : aux_sym_694.sheafComapDef_5 T = T.ideal := by
    show T.ideal.comap (𝟙 T.scheme) = T.ideal
    simp
  rw [hI, iff_of_scheme_sheaf_lem]
  intro C hC hsub
  have hirr : IsIrreducible C := hC.1
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have h_step_30178 : C ⊆ ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult := by
    intro y hy
    have h1 : y ∈ ((T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι).support :
        Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := hsub hy
    rw [Set.mem_preimage, hcs]
    simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using h1
  have hxV : connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult :=
    fun z hz => h_step_30178 (aux_subset_lem_184 hdisj hC hxC hz)
  exact absurd aux_sym_5944 (scheme_ne_lem h_step_44714 _ _ x hxV)

theorem aux_lem_12691 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (h_step_38962 : T.auxDef_7325) (h_step_35767 : T.auxDef_9185 hV.fld_2769) (j : ℕ)
    (hj : j < T.boundary.length) (aux_sym_5944 : aux_sym_694.schemeSheafDef_33 T j hj = ⊤) :
    (aux_sym_694.auxDef_12070 T j hj).AuxNs91 := by
  have := hV.charZero
  have := hV.smooth
  have := hV.fld_2769
  have := hV.fld_16
  have aux_sym_4595 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) :=
    aux_lem_32132 T hV j hj
  have := aux_sym_4595
  have h_step_54781 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) := inferInstance
  have h_step_42061 : AuxNs918 ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535)
      ((T.boundary.eraseIdx j).map fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) :=
    comap_of_scheme_sheaf_lem_4 T.aux_sym_535 T.boundary hV.aux_sym_2968 j hj
  have aux_sym_7917 : aux_sym_694.sheafListComapDef_2 T = T.boundary := by
    show List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary = T.boundary
    simp
  have h_step_52795 : AuxNs918 ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535)
      (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((aux_sym_694.sheafListComapDef_2 T).eraseIdx j))) := by
    rw [aux_sym_7917, List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))]
    exact h_step_42061
  exact ⟨hV.charZero, h_step_54781,
    comap_lem_24 T hV h_step_35767 j hj aux_sym_5944, hV.one_le_mult, hqc, aux_sym_4595, h_step_52795⟩

end aux_sym_694

end AuxNs6572

end
