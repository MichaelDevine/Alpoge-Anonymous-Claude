module
public import Proofs.IntermediateField.IntermediateFieldValuationRingHom

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4065

private theorem aux_sym_9668 {R₁ R₂ A : Type} [CommRing R₁] [CommRing R₂] [CommRing A] [Algebra R₁ A]
    [Algebra R₂ A] (φ : R₁ →+* R₂) (hφ : Function.Injective φ) (hc : ∀ r, algebraMap R₂ A (φ r) = algebraMap R₁ A r)
    {x : A} (h : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hx
  convert hx using 2
  ext r
  exact hc r

private theorem aux_le_lem_8561 {κ : Type} {g : ℕ} (U : Fin g → κ) : (Set.range U).encard ≤ g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le.trans (by simp)

private theorem aux_eq_lem_5649 {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : Function.Injective U) :
    (Set.range U).encard = g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hU]
  simp

private theorem aux_lem_88 {κ : Type} [Field κ] (K : Subfield κ) (s : Set κ) (R : Type) [CommRing R] [Algebra R κ]
    (hinj : Function.Injective (algebraMap R κ)) (hR : ∀ r, algebraMap R κ r ∈ IntermediateField.adjoin K s)
    {x : κ} (hx : IsAlgebraic R x) : x ∈ (AlgebraicIndependent.matroid K κ).closure s := by
  classical
  let aux_sym_5046 := AlgebraicIndependent.matroid K κ
  obtain ⟨S, hS, h_step_39975⟩ := AlgebraicIndependent.matroid_isFlat_iff.mp (aux_sym_5046.isFlat_closure (X := s))
  have hC : ∀ y, y ∈ S ↔ y ∈ aux_sym_5046.closure s := fun y => by rw [← hS]; rfl
  have inv_mem : ∀ y ∈ S, y⁻¹ ∈ S := fun y hy =>
    (hC _).2 (h_step_39975 _ (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (⟨y, hy⟩ : S))))
  let L : IntermediateField K κ := { S with inv_mem' := fun y hy => inv_mem y hy }
  have hsL : s ⊆ L := fun y hy => (hC y).2 (aux_sym_5046.subset_closure s (by simp [aux_sym_5046]) hy)
  have hle : IntermediateField.adjoin K s ≤ L := IntermediateField.adjoin_le_iff.mpr hsL
  let φ : R →+* S := (algebraMap R κ).codRestrict S (fun r => hle (hR r))
  exact h_step_39975 x (aux_sym_9668 φ (fun a b e => hinj (congrArg Subtype.val e)) (fun _ => rfl) hx)

public theorem aux_lem_5435 : intermediateFieldSubfieldDef := by
  intro κ _ K K' g T U h_step_48209 hU hT halg
  classical
  let aux_sym_5046 := AlgebraicIndependent.matroid K κ
  let aux_sym_9790 := AlgebraicIndependent.matroid K' κ
  have h_step_54534 : aux_sym_5046.Indep (Set.range U) := AlgebraicIndependent.matroid_indep_iff.mpr hU.to_subtype_range
  have hUT : Set.range U ⊆ aux_sym_5046.closure (Set.range T) := by
    rintro _ ⟨j, rfl⟩
    exact aux_lem_88 K _ _ (algebraMap (IntermediateField.adjoin K (Set.range T)) κ).injective (fun r => r.2)
      (halg j)
  have hTU : Set.range T ⊆ aux_sym_5046.closure (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    by_contra hi
    have hnot : T i ∉ Set.range U := fun h => hi (aux_sym_5046.subset_closure _ (by simp [aux_sym_5046]) h)
    have hind : aux_sym_5046.Indep (insert (T i) (Set.range U)) :=
      (h_step_54534.insert_indep_iff_of_notMem hnot).mpr ⟨by simp [aux_sym_5046], hi⟩
    have hsub : insert (T i) (Set.range U) ⊆ aux_sym_5046.closure (Set.range T) :=
      Set.insert_subset (aux_sym_5046.subset_closure _ (by simp [aux_sym_5046]) ⟨i, rfl⟩) hUT
    have h1 := aux_sym_5046.eRk_mono hsub
    rw [hind.eRk_eq_encard, Set.encard_insert_of_notMem hnot, aux_eq_lem_5649 U hU.injective,
      Matroid.eRk_closure_eq] at h1
    have h2 : ((g + 1 : ℕ) : ℕ∞) ≤ g := by
      exact_mod_cast h1.trans ((aux_sym_5046.eRk_le_encard (Set.range T)).trans (aux_le_lem_8561 T))
    exact absurd (by exact_mod_cast h2 : g + 1 ≤ g) (by omega)
  have h_step_42325 : Set.range T ⊆ aux_sym_9790.closure (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    have hx : IsAlgebraic (Algebra.adjoin K (Set.range U)) (T i) := by
      have h := hTU ⟨i, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure] at h
      exact h
    refine aux_lem_88 K' _ _ Subtype.val_injective (fun r => ?_) hx
    have hr : (r : κ) ∈ (Algebra.adjoin K (Set.range U)).toSubring := r.2
    rw [Algebra.adjoin_eq_ring_closure] at hr
    refine (Subring.closure_le (t := (IntermediateField.adjoin K' (Set.range U)).toSubalgebra.toSubring)).mpr
      ?_ hr
    rintro _ (⟨k, rfl⟩ | hy)
    · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K' (Set.range U)) (⟨k.1, h_step_48209 k.2⟩ : K')
    · exact IntermediateField.subset_adjoin _ _ hy
  have hTi : aux_sym_9790.Indep (Set.range T) := AlgebraicIndependent.matroid_indep_iff.mpr hT.to_subtype_range
  have h1 := aux_sym_9790.eRk_mono h_step_42325
  rw [hTi.eRk_eq_encard, aux_eq_lem_5649 T hT.injective, Matroid.eRk_closure_eq] at h1
  have hind : aux_sym_9790.Indep (Set.range U) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range U), aux_eq_lem_5649 U hU.injective]
    exact le_antisymm ((aux_sym_9790.eRk_le_encard _).trans (aux_le_lem_8561 U)) h1
  exact (algebraicIndependent_subtype_range hU.injective).mp (AlgebraicIndependent.matroid_indep_iff.mp hind)

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4065
