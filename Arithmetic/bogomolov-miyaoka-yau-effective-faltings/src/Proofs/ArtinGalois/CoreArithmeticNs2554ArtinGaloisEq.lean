module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.ArtinGalois.PolynomialRingsNs858ArtinGaloisInj
public import Proofs.PolynomialRings.PolynomialRingsNs1562ArtinGaloisEq
public import Proofs.PolynomialRings.PolynomialRingsNs1562PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open MvPolynomial Arithmetic2.PolynomialRingsNs858.ArtinGaloisNs2818 PolynomialRingsNs1562

theorem artin_galois_eq_lem_4026 : PolynomialRingsNs1562 := by
  intro pole place comap K M ι _ _ _ _ _ _ n τ R D H ρ hτ h_step_hyp_9540 hKM h_lt_hyp_276 h_step_hyp_45850 h_le_hyp_866 h_mem_hyp_4030 h_ne_zero_hyp_280 h_le_hyp_12488 h_step_hyp_8886 hρ
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := h_step_hyp_9540
  obtain ⟨g, hg⟩ := h_step_hyp_45850
  set u : Finset M := t.image (algebraMap K M) ∪ g ∪ Finset.univ.biUnion (fun j => g.image (D j)) ∪ {ρ}
  set K₁ := IntermediateField.adjoin ℚ (u : Set M)
  have hu : ∀ y ∈ u, y ∈ K₁ := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have hsK : ∀ j, ∀ x ∈ (g : Set M), x ∈ K₁ ∧ D j x ∈ K₁ := by
    intro j x hx
    refine ⟨hu x (by simp [u, Finset.mem_coe.mp hx]), hu _ ?_⟩
    simp only [u, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    exact Or.inl (Or.inr ⟨j, Finset.mem_univ _, x, hx, rfl⟩)
  have h_eq_hyp_9244 : ∀ x ∈ (g : Set M), x ∈ R := fun x hx => hg ▸ Algebra.subset_adjoin hx
  have h_le_hyp_7044 : R ≤ K₁.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le fun x hx => hu x (by simp [u, Finset.mem_coe.mp hx])
  have h_mem_hyp_2422 : ρ ∈ K₁ := hu ρ (by simp [u])
  have h_step_hyp_54012 : ∀ x : K, algebraMap K M x ∈ K₁ := by
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ (t : Set K) := ht ▸ IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hu _ (by simp [u, Finset.mem_coe.mp hx])
    | algebraMap q => rw [← IsScalarTower.algebraMap_apply]; exact K₁.algebraMap_mem q
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  set F := IntermediateField.adjoin ℚ (g : Set M)
  have h_step_hyp_53930 : R ≤ F.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ _)
  have hstab : ∀ j, ∀ y ∈ K₁, D j y ∈ K₁ := fun j y hy =>
    artin_galois_mem_lem_114 (D j) F K₁ (artin_galois_mem_lem_984 (D j) K₁ g (hsK j)) hy
      (IsAlgebraic.tower_top_of_subalgebra_le h_step_hyp_53930 (h_lt_hyp_276 y)).isIntegral
  set R₁ : Subalgebra ℚ K₁ := R.comap K₁.val with hR₁
  let d := fun j => artinGaloisDef_292 (D j) K₁ (hstab j)
  let φ₀ : R₁ →+* R :=
    { toFun := fun r => ⟨((r : K₁) : M), r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Bijective φ₀ :=
    ⟨fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun r : R => (r : M)) hab)),
      fun r => ⟨⟨⟨r, h_le_hyp_7044 r.2⟩, r.2⟩, rfl⟩⟩
  let φ := RingEquiv.ofBijective φ₀ hφ
  have hcomp : (algebraMap R M).comp (φ : R₁ →+* R) = (K₁.val : K₁ →+* M).comp (algebraMap R₁ K₁) :=
    RingHom.ext fun _ => rfl
  have hinj : Function.Injective (K₁.val : K₁ →+* M) := Subtype.val_injective
  have hint : ∀ y : K₁, IsIntegral R (y : M) → IsIntegral R₁ y := fun y hy =>
    artin_galois_prop_of_inj_lem_60 φ (K₁.val : K₁ →+* M) hinj hcomp hy
  have h_eq_hyp_7218 : (⊤ : IntermediateField ℚ K₁).FG := by
    refine IntermediateField.fg_def.mpr ⟨Subtype.val ⁻¹' (u : Set M),
      u.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
    apply IntermediateField.map_injective K₁.val
    rw [IntermediateField.adjoin_map, IntermediateField.coe_val,
      Set.image_preimage_eq_of_subset (fun y hy => ⟨⟨y, hu y hy⟩, rfl⟩), ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have h_step_hyp_20678 : R₁.FG := by
    refine Subalgebra.fg_of_fg_map R₁ K₁.val Subtype.val_injective ?_
    rw [hR₁, Subalgebra.map_comap_eq, inf_eq_left.mpr fun r hr => ⟨⟨r, h_le_hyp_7044 hr⟩, rfl⟩]
    exact ⟨g, hg⟩
  have h_step_hyp_47206 : ∀ y : K₁, IsAlgebraic R₁ y := fun y =>
    (isAlgebraic_ringHom_iff_of_comp_eq φ (K₁.val : K₁ →+* M) hinj hcomp).mp (h_lt_hyp_276 y)
  have h_mem_hyp_588 : H ∈ K₁ := h_le_hyp_7044 h_mem_hyp_4030
  have h_le_hyp_12318 : ¬ IsIntegral R₁ (⟨ρ, h_mem_hyp_2422⟩ : K₁) := fun h =>
    hρ (by simpa using IsIntegral.map_of_comp_eq (φ : R₁ →+* R) (K₁.val : K₁ →+* M) hcomp h)
  obtain ⟨s, T, v, hT, h_mem_hyp_3984, h_val_lt_hyp_10, diff_on_diff_exists_lem_8, z, hz, h_step_hyp_8818⟩ := polynomial_rings_eq_lem_5426 pole place R₁ d ⟨H, h_mem_hyp_588⟩ ⟨ρ, h_mem_hyp_2422⟩ h_eq_hyp_7218
    h_step_hyp_47206 h_step_hyp_20678 (fun j r hr => hint _ (by simpa [d] using h_le_hyp_866 j _ hr)) h_mem_hyp_4030 (fun e => h_ne_zero_hyp_280 (congrArg Subtype.val e))
    (fun j => hint _ (by simpa [d] using h_le_hyp_12488 j)) (hint _ (by simpa using h_step_hyp_8886)) h_le_hyp_12318
  have : Algebra.IsAlgebraic K M := hKM
  have : Algebra.IsAlgebraic K₁ M := ⟨fun y => IsAlgebraic.tower_top_of_subalgebra_le h_le_hyp_7044 (h_lt_hyp_276 y)⟩
  obtain rfl := card_eq_lem_246 (M := M) hτ hT
  obtain ⟨O, hO⟩ := artin_galois_eq_lem_8004 (K₁.val : K₁ →+* M) v.valuationSubring
  have hmem : ∀ y : K₁, (y : M) ∈ O ↔ v y ≤ 1 := fun y => by
    rw [← Valuation.mem_valuationSubring_iff, ← hO, ValuationSubring.mem_comap]
    rfl
  have h_step_hyp_55614 : ρ ∉ O := fun h => absurd ((hmem ⟨ρ, h_mem_hyp_2422⟩).mp h) (not_le.mpr h_val_lt_hyp_10)
  have log_height_le_lem_26 : V.SchemeSetting.IsDivisorial ℚ (s + 1) O := by
    refine ⟨fun a => (hmem (algebraMap ℚ K₁ a)).mpr (h_mem_hyp_3984 _ (R₁.algebraMap_mem a)),
      fun h => h_step_hyp_55614 (h ▸ ValuationSubring.mem_top _), fun i => (z i : M), fun i => (hmem (z i)).mpr (hz i),
      fun P hP => ?_⟩
    have hP1 := h_step_hyp_8818 P hP
    have hy0 : aeval z P ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
    have zmodDef_48 : aeval (fun i => (z i : M)) P = ((aeval z P : K₁) : M) := (comp_aeval_apply (f := z) K₁.val P).symm
    erw [zmodDef_48]
    refine polynomial_rings_eq_lem_7096 O.valuation (fun h => hy0 (Subtype.val_injective h))
      ((O.valuation_le_one_iff _).mpr ((hmem _).mpr hP1.le)) ((O.valuation_le_one_iff _).mpr ?_)
    rw [← IntermediateField.coe_inv, hmem, map_inv₀, hP1, inv_one]
  refine ⟨O, comap K M (s + 1) O hKM log_height_le_lem_26, fun r hr => (hmem ⟨r, h_le_hyp_7044 hr⟩).mpr (h_mem_hyp_3984 _ hr), h_step_hyp_55614, fun j x => ?_⟩
  exact (hmem (d j ⟨_, h_step_hyp_54012 x⟩ / ⟨_, h_step_hyp_54012 x⟩)).mpr (diff_on_diff_exists_lem_8 j _)

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
