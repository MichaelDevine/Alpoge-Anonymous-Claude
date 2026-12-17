import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafRingHom10
import Reductions.Scheme.SchemeSheafRingHom14
import Reductions.Scheme.SchemeSheafListLe3
import Reductions.Scheme.SchemeSheafRingHomNe
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace aux_sym_694

private theorem list_comap_of_scheme_lem {X Y : Scheme.{u}} (p : Y ⟶ X)
    (B : List X.IdealSheafData) (E' : List Y.IdealSheafData) (j : ℕ)
    (h_step_31046 : AuxNs6492.AuxNs1775 (List.map (fun D => D.comap p) B) E')
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (List.map (fun D => D.comap p) B))
    (hj : j < B.length) (h_step_34832 : j < E'.length) :
    AuxNs6492.AuxNs1775 (List.take (E'.length - 1) (E'.eraseIdx j))
      (List.map (fun D => D.comap p) (List.take (B.length - 1) (B.eraseIdx j))) := by
  have e1 : List.take (E'.length - 1) (E'.eraseIdx j) = E'.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt h_step_34832))
  have e2 : List.take (B.length - 1) (B.eraseIdx j) = B.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))
  rw [e1, e2, ← List.eraseIdx_map]
  exact h_step_31046.symm.of_scheme_sheaf_lem_2 j h_step_54454

private theorem aux_subset_lem_150 {X : Type u} [TopologicalSpace X]
    (aux_sym_9255 : ∀ x : X, IsOpen (connectedComponent x)) (P : Set X) :
    IsClosed {x : X | connectedComponent x ⊆ P} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, aux_sym_9255 x, mem_connectedComponent⟩
  intro y hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
  intro hsub
  refine hx ?_
  rw [connectedComponent_eq hy]
  exact hsub

theorem list_comap_of_sheaf_lem_2 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E')
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary)
    (h_step_34832 : j < E'.length) :
    AuxNs6492.AuxNs1775
      (List.take (E'.length - 1)
        ((sheafListComapDef_2 ((T.aux_sym_125 K f).aux_sym_5079 E')).eraseIdx j))
      (List.map (fun D => D.comap (ringHomDef_27 T K f))
        (List.take (T.boundary.length - 1) ((sheafListComapDef_2 T).eraseIdx j))) := by
  rw [aux_eq_lem_6321 ((T.aux_sym_125 K f).aux_sym_5079 E'), aux_eq_lem_6321 T]
  exact list_comap_of_scheme_lem (ringHomDef_27 T K f) T.boundary E' j h_step_31046 h_step_54454 hj h_step_34832

theorem aux_lem_26147 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) : schemeDef_167 T j hj := by
  intro h
  have := hV.aux_lem_606
  have := AuxNs6572.of_scheme_sheaf_lem_38 (T.boundary.get ⟨j, hj⟩)
  have h_step_4056 : TopologicalSpace.NoetherianSpace
      ↥((auxDef_10706 T j hj h).toScheme) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace ↥(auxDef_12461 T j hj))
  have hqc : AlgebraicGeometry.QuasiCompact
      ((auxDef_10706 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) := by
    constructor
    intro V _ _
    exact TopologicalSpace.NoetherianSpace.isCompact _
  have hclosed : IsClosed (auxDef_12461 T j hj) :=
    aux_subset_lem_150
      (fun x => aux_lem_23774 _ x) _
  have hinj : Function.Injective ⇑(T.boundary.get ⟨j, hj⟩).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).injective
  have h_step_5657 : IsClosed (⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' auxDef_12461 T j hj) :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).isClosedMap _ hclosed
  have hU : Set.range ⇑(auxDef_10706 T j hj h).ι = auxDef_12461 T j hj :=
    Scheme.Opens.range_ι _
  have hcomp : ⇑((auxDef_10706 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
      = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ∘ ⇑(auxDef_10706 T j hj h).ι := by
    funext x
    simp
  have hrange :
      Set.range ⇑((auxDef_10706 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
        = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' auxDef_12461 T j hj := by
    rw [hcomp, Set.range_comp, hU]
  have hsupp : ((AlgebraicGeometry.Scheme.Hom.ker
        ((auxDef_10706 T j hj h).ι ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme)
      = closure (Set.range
          ⇑((auxDef_10706 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [hsupp, hrange, h_step_5657.closure_eq]
  exact Set.preimage_image_eq _ hinj

end aux_sym_694

end AuxNs6572
