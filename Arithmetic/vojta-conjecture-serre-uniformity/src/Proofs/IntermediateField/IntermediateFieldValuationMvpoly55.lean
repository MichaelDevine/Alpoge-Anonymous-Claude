module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation27
public import Proofs.General.RingHomSubringComapEq
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq26

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368
open MvPolynomial aux_sym_5167.AuxNs2660.AuxNs6116 AuxNs4542

theorem aux_lem_12964 : AuxNs4542 := by
  intro pole place comap K M ι _ _ _ _ _ _ n τ R D H ρ hτ h_step_8385 hKM h_step_7053 h_step_40488 h_step_3064 h_step_51876 h_step_8519 h_step_44809 h_step_7812 hρ
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := h_step_8385
  obtain ⟨g, hg⟩ := h_step_40488
  set u : Finset M := t.image (algebraMap K M) ∪ g ∪ Finset.univ.biUnion (fun j => g.image (D j)) ∪ {ρ}
  set K₁ := IntermediateField.adjoin ℚ (u : Set M)
  have hu : ∀ y ∈ u, y ∈ K₁ := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have hsK : ∀ j, ∀ x ∈ (g : Set M), x ∈ K₁ ∧ D j x ∈ K₁ := by
    intro j x hx
    refine ⟨hu x (by simp [u, Finset.mem_coe.mp hx]), hu _ ?_⟩
    simp only [u, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    exact Or.inl (Or.inr ⟨j, Finset.mem_univ _, x, hx, rfl⟩)
  have h_step_52882 : ∀ x ∈ (g : Set M), x ∈ R := fun x hx => hg ▸ Algebra.subset_adjoin hx
  have h_step_25257 : R ≤ K₁.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le fun x hx => hu x (by simp [u, Finset.mem_coe.mp hx])
  have h_step_31397 : ρ ∈ K₁ := hu ρ (by simp [u])
  have h_step_47802 : ∀ x : K, algebraMap K M x ∈ K₁ := by
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ (t : Set K) := ht ▸ IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hu _ (by simp [u, Finset.mem_coe.mp hx])
    | algebraMap q => rw [← IsScalarTower.algebraMap_apply]; exact K₁.algebraMap_mem q
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  set F := IntermediateField.adjoin ℚ (g : Set M)
  have h_step_47733 : R ≤ F.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ _)
  have hstab : ∀ j, ∀ y ∈ K₁, D j y ∈ K₁ := fun j y hy =>
    mem_of_intermediate_field_derivation_lem_2 (D j) F K₁ (intermediate_field_mem_of_derivation_lem_3 (D j) K₁ g (hsK j)) hy
      (IsAlgebraic.tower_top_of_subalgebra_le h_step_47733 (h_step_7053 y)).isIntegral
  set R₁ : Subalgebra ℚ K₁ := R.comap K₁.val with hR₁
  let d := fun j => intermediateFieldDerivationDef_3 (D j) K₁ (hstab j)
  let φ₀ : R₁ →+* R :=
    { toFun := fun r => ⟨((r : K₁) : M), r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Bijective φ₀ :=
    ⟨fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun r : R => (r : M)) hab)),
      fun r => ⟨⟨⟨r, h_step_25257 r.2⟩, r.2⟩, rfl⟩⟩
  let φ := RingEquiv.ofBijective φ₀ hφ
  have hcomp : (algebraMap R M).comp (φ : R₁ →+* R) = (K₁.val : K₁ →+* M).comp (algebraMap R₁ K₁) :=
    RingHom.ext fun _ => rfl
  have hinj : Function.Injective (K₁.val : K₁ →+* M) := Subtype.val_injective
  have hint : ∀ y : K₁, IsIntegral R (y : M) → IsIntegral R₁ y := fun y hy =>
    of_ring_hom_alg_hom_lem_41 φ (K₁.val : K₁ →+* M) hinj hcomp hy
  have h_step_41442 : (⊤ : IntermediateField ℚ K₁).FG := by
    refine IntermediateField.fg_def.mpr ⟨Subtype.val ⁻¹' (u : Set M),
      u.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
    apply IntermediateField.map_injective K₁.val
    rw [IntermediateField.adjoin_map, IntermediateField.coe_val,
      Set.image_preimage_eq_of_subset (fun y hy => ⟨⟨y, hu y hy⟩, rfl⟩), ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have h_step_18297 : R₁.FG := by
    refine Subalgebra.fg_of_fg_map R₁ K₁.val Subtype.val_injective ?_
    rw [hR₁, Subalgebra.map_comap_eq, inf_eq_left.mpr fun r hr => ⟨⟨r, h_step_25257 hr⟩, rfl⟩]
    exact ⟨g, hg⟩
  have h_step_41729 : ∀ y : K₁, IsAlgebraic R₁ y := fun y =>
    (isAlgebraic_ringHom_iff_of_comp_eq φ (K₁.val : K₁ →+* M) hinj hcomp).mp (h_step_7053 y)
  have h_step_7359 : H ∈ K₁ := h_step_25257 h_step_51876
  have h_step_44265 : ¬ IsIntegral R₁ (⟨ρ, h_step_31397⟩ : K₁) := fun h =>
    hρ (by simpa using IsIntegral.map_of_comp_eq (φ : R₁ →+* R) (K₁.val : K₁ →+* M) hcomp h)
  obtain ⟨s, T, v, hT, h_step_51284, h_step_25268, aux_sym_5417, z, hz, h_step_7754⟩ := aux_lem_24376 pole place R₁ d ⟨H, h_step_7359⟩ ⟨ρ, h_step_31397⟩ h_step_41442
    h_step_41729 h_step_18297 (fun j r hr => hint _ (by simpa [d] using h_step_3064 j _ hr)) h_step_51876 (fun e => h_step_8519 (congrArg Subtype.val e))
    (fun j => hint _ (by simpa [d] using h_step_44809 j)) (hint _ (by simpa using h_step_7812)) h_step_44265
  have : Algebra.IsAlgebraic K M := hKM
  have : Algebra.IsAlgebraic K₁ M := ⟨fun y => IsAlgebraic.tower_top_of_subalgebra_le h_step_25257 (h_step_7053 y)⟩
  obtain rfl := aux_eq_lem_5867 (M := M) hτ hT
  obtain ⟨O, hO⟩ := comap_eq_of_ring_hom_lem_6 (K₁.val : K₁ →+* M) v.valuationSubring
  have hmem : ∀ y : K₁, (y : M) ∈ O ↔ v y ≤ 1 := fun y => by
    rw [← Valuation.mem_valuationSubring_iff, ← hO, ValuationSubring.mem_comap]
    rfl
  have h_step_49239 : ρ ∉ O := fun h => absurd ((hmem ⟨ρ, h_step_31397⟩).mp h) (not_le.mpr h_step_25268)
  have aux_sym_2075 : V.aux_sym_956.mvpolyAlgHomAevalDef_18 ℚ (s + 1) O := by
    refine ⟨fun a => (hmem (algebraMap ℚ K₁ a)).mpr (h_step_51284 _ (R₁.algebraMap_mem a)),
      fun h => h_step_49239 (h ▸ ValuationSubring.mem_top _), fun i => (z i : M), fun i => (hmem (z i)).mpr (hz i),
      fun P hP => ?_⟩
    have hP1 := h_step_7754 P hP
    have hy0 : aeval z P ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
    have aux_sym_1515 : aeval (fun i => (z i : M)) P = ((aeval z P : K₁) : M) := (comp_aeval_apply (f := z) K₁.val P).symm
    erw [aux_sym_1515]
    refine eq_of_valuation_lem_465 O.valuation (fun h => hy0 (Subtype.val_injective h))
      ((O.valuation_le_one_iff _).mpr ((hmem _).mpr hP1.le)) ((O.valuation_le_one_iff _).mpr ?_)
    rw [← IntermediateField.coe_inv, hmem, map_inv₀, hP1, inv_one]
  refine ⟨O, comap K M (s + 1) O hKM aux_sym_2075, fun r hr => (hmem ⟨r, h_step_25257 hr⟩).mpr (h_step_51284 _ hr), h_step_49239, fun j x => ?_⟩
  exact (hmem (d j ⟨_, h_step_47802 x⟩ / ⟨_, h_step_47802 x⟩)).mpr (aux_sym_5417 j _)

end aux_sym_5167.AuxNs416.AuxNs4368
