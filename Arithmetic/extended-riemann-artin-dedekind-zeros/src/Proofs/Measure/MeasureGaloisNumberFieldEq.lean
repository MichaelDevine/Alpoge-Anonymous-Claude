module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
import Proofs.Galois.GaloisNumberFieldDist6
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureZmodPrimeEq51
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Topology.TendstoNhdsFilterMem4
import Proofs.Finset.NnrealFinsetCard19
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L}

theorem eq_of_finset_lem_289 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, AuxNs3846 (y i)) (hf : ∀ i, aux_sym_34 (X i) (y i))
    {s : Finset ν} {i : ν} (hi : i ∉ s) : aux_sym_4518 (insert i s) y = y i ⊞₂ aux_sym_4518 s y := by
  have hI : AuxNs2970 X := (aux_iff_lem_1763.mp hX).2
  haveI := w.toExt.aux_lem_6289
  obtain ⟨K, hK, h_step_15471, -⟩ := aux_mem_lem_1470 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  unfold aux_sym_4518
  rw [AuxNs811.eq_of_list_lem_19 hK (List.Perm.map y (Finset.toList_insert hi))
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact h_step_15471 j)]
  rfl

theorem finset_eq_of_option_lem {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : Option ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) (y : Option ν → w.W.M.F) (hy : ∀ i, AuxNs3846 (y i))
    (hf : ∀ i, aux_sym_34 (X i) (y i)) :
    aux_sym_4518 Finset.univ y = y none ⊞₂ aux_sym_4518 Finset.univ fun i => y (some i) := by
  have hI : AuxNs2970 X := (aux_iff_lem_1763.mp hX).2
  haveI := w.toExt.aux_lem_6289
  obtain ⟨K, hK, h_step_15471, -⟩ := aux_mem_lem_1470 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hu : (Finset.univ : Finset (Option ν)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  rw [hu, eq_of_finset_lem_289 hX y hy hf (by simp), aux_sym_4366.eq_of_finset_lem_98 hK Function.Embedding.some
    (fun i _ => h_step_15471 _)]
  rfl

theorem finset_eq_lem_83 {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']
    {Γ : ν ⊕ ν' → Type} [∀ i, Fintype (Γ i)] {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o))
    (y : ν ⊕ ν' → w.W.M.F) (hy : ∀ i, AuxNs3846 (y i)) (hf : ∀ i, aux_sym_34 (X i) (y i)) :
    aux_sym_4518 Finset.univ y = (aux_sym_4518 Finset.univ fun i => y (Sum.inl i)) ⊞₂ aux_sym_4518 Finset.univ fun i => y (Sum.inr i) := by
  have hI : AuxNs2970 X := (aux_iff_lem_1763.mp hX).2
  haveI := w.toExt.aux_lem_6289
  obtain ⟨K, hK, h_step_15471, -⟩ := aux_mem_lem_1470 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hmem : ∀ l : List (ν ⊕ ν'), (l.map y).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => exact hK.zero
    | cons a l ih => exact hK.box _ (h_step_15471 a) _ ih
  have h_step_23863 : ∀ (l : List (ν ⊕ ν')) (B : w.W.M.F), B ∈ K →
      (l.map y).foldr (· ⊞₂ ·) B = (l.map y).foldr (· ⊞₂ ·) 0 ⊞₂ B := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      exact (aux_sym_10020.AuxNs938.aux_lem_58 hK (h_step_15471 a) (hmem l) hB).symm
  have h_step_3546 : (Finset.univ : Finset (ν ⊕ ν')).toList.Perm
      ((Finset.univ : Finset ν).toList.map Sum.inl ++ (Finset.univ : Finset ν').toList.map Sum.inr) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr ?_
    · refine List.Nodup.append ((Finset.nodup_toList _).map Sum.inl_injective)
        ((Finset.nodup_toList _).map Sum.inr_injective) ?_
      simp [List.Disjoint]
    · intro i; cases i <;> simp
  unfold aux_sym_4518
  rw [AuxNs811.eq_of_list_lem_19 hK (List.Perm.map y h_step_3546)
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact h_step_15471 j)]
  rw [List.map_append, List.foldr_append, h_step_23863 _ _ (hmem _)]
  simp [List.map_map, Function.comp_def]

theorem aux_lem_13750 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, AuxNs3846 (y i)) (hf : ∀ i, aux_sym_34 (X i) (y i)) :
    AuxNs3846 (aux_sym_4518 Finset.univ y) := by
  have hI : AuxNs2970 X := (aux_iff_lem_1763.mp hX).2
  haveI := w.toExt.aux_lem_6289
  obtain ⟨hN, -, -, -⟩ := dist_finset_eq_lem_9 (W := w.W) (Z' := fun _ : aux_sym_1797 => ()) hI
    (AuxNs325.aux_lem_29309 (Loc.aux_decl_151 hI.1)) (fun i => aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs99.aux_lem_5474 w.toAuxStruct6 (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y) (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf i, hy i⟩)
    (y := 0) (y' := 0) (AuxNs423.aux_sym_10174 _) (AuxNs423.aux_sym_10174 _)
  exact hN

theorem aux_lem_6628 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, AuxNs3846 (y i)) (hf : ∀ i, aux_sym_34 (X i) (y i)) :
    aux_sym_34 (fun o i => X i o) (aux_sym_4518 Finset.univ y) := by
  intro g hg
  rw [eq_of_finset_lem_52]
  refine aux_eq_lem_11186 fun i _ => ?_
  have key : aux_decl_574 g (X i) = X i :=
    congrArg (fun W : aux_sym_1797 → (∀ j, Γ j) => (fun v : (∀ j, Γ j) => v i) ∘ W) hg
  exact hf i g key

end aux_sym_10207.AuxNs205
