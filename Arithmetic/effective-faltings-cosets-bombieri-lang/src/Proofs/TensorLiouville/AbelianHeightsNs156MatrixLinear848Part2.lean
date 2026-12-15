module
public import Proofs.CoreArithmetic.AbelianHeightsNs156CoreArithmeticEq
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Geometry.Euclidean.Basic

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open MatrixLinearNs1572 Filter

private def matrixLinearDef_848 (b : ℕ) : Finset ℝ :=
  (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).image fun nd ↦ (nd.1 : ℝ) / nd.2

private theorem tensor_liouville_mem_lem_26 {b : ℕ} {t : ℚ} (ht : AbelianHeightsFieldNs6 b t) (h₀ : 0 ≤ t) :
    (t : ℝ) ∈ matrixLinearDef_848 b := by
  refine Finset.mem_image.mpr ⟨(t.num.natAbs, t.den), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht.1), Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2)⟩,
    ?_⟩
  have hnum : ((t.num.natAbs : ℤ) : ℝ) = t.num := by
    rw [Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h₀)]
  simpa [Rat.cast_def] using congrArg (· / (t.den : ℝ)) hnum

private theorem ncard_abs_le_of_euclid_lem {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂) (r₁ r₂ : ℝ) :
    {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}.encard ≤ 2 := by
  by_cases h : ∃ x ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂},
      ∃ y ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    refine (Set.encard_le_encard fun z hz ↦ ?_).trans (Set.encard_pair hxy).le
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
      hc hxy hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
  · push Not at h
    exact (Set.encard_le_one_iff.mpr fun x y hx hy ↦ h x hx y hy).trans one_le_two

private theorem tensor_liouville_finite_of_euclid_lem {T : Set (EuclideanSpace ℝ (Fin 2))}
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂) {b : ℕ}
    (hT : ∀ z ∈ T, AbelianHeightsFieldNs b z c₁ ∧ AbelianHeightsFieldNs b z c₂) : T.Finite := by
  set D := matrixLinearDef_848 b
  have hsub : T ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z c₁ = r.1 ∧ dist z c₂ = r.2} := by
    intro z hz
    obtain ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩ := hT z hz
    have hmem : ((t₁ : ℝ), (t₂ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨tensor_liouville_mem_lem_26 ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg)),
        tensor_liouville_mem_lem_26 ht₂ (Rat.cast_nonneg.mp (h₂ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₁, h₂⟩
  have h_card_hyp_132 : T.encard ≤ (((D ×ˢ D).card * 2 : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard hsub).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 2 fun r _ ↦ ncard_abs_le_of_euclid_lem hc _ _).trans ?_
    simp
  exact Set.finite_of_encard_le_coe h_card_hyp_132

private theorem tensor_liouville_exists_of_euclid_lem {ι : Type} [Finite ι] {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsEuclidExistsPred S) {v : ι → EuclideanSpace ℝ (Fin 2)} (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ S) :
    ∃ g, ∀ i j, AbelianHeightsFieldNs g (v i) (v j) := by
  have h : ∀ᶠ g in atTop, ∀ i j, AbelianHeightsFieldNs g (v i) (v j) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    obtain ⟨t, ht⟩ := hS _ (core_arithmetic_eq_lem_15176 i) _ (core_arithmetic_eq_lem_15176 j)
    exact eventually_atTop.2 ⟨max t.num.natAbs t.den, fun g hg ↦
      ⟨t, ⟨(le_max_left _ _).trans hg, (le_max_right _ _).trans hg⟩, ht⟩⟩
  exact h.exists

private theorem ncard_le_of_euclid_lem {n : ℕ} (hn : 2 ≤ n) {B : ℕ → ℕ}
    {S Γ : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsEuclidExistsPred S)
    (hB : ∀ g, IsEuclidInjMemPred n g (B g) S Γ) (hinf : (S ∩ Γ).Infinite) : (S \ Γ).encard ≤ 4 := by
  by_contra! h
  obtain ⟨W, h_step_hyp_20798, hW⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  have h_eq_hyp_7034 : W.Finite := Set.finite_of_encard_eq_coe hW
  have hcard : h_eq_hyp_7034.toFinset.card = 5 := by
    exact_mod_cast h_eq_hyp_7034.encard_eq_coe_toFinset_card.symm.trans hW
  let e := h_eq_hyp_7034.toFinset.equivFinOfCardEq hcard
  let w : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun j ↦ e.symm j
  have hw : Function.Injective w := Subtype.val_injective.comp e.symm.injective
  have h_step_hyp_60128 (j : Fin 5) : w j ∈ S \ Γ := h_step_hyp_20798 (h_eq_hyp_7034.mem_toFinset.1 (e.symm j).2)
  let f := hinf.natEmbedding
  let u : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ f i
  have hu : Function.Injective u := Subtype.val_injective.comp (f.injective.comp Fin.val_injective)
  have h_step_hyp_39884 (i : Fin n) : u i ∈ S ∩ Γ := (f i).2
  obtain ⟨g, hg⟩ := tensor_liouville_exists_of_euclid_lem hS (v := Sum.elim u w) fun
    | .inl i => (h_step_hyp_39884 i).1
    | .inr j => (h_step_hyp_60128 j).1
  have hN := hB g u w ⟨hu, h_step_hyp_39884, fun i j ↦ hg (.inl i) (.inl j)⟩ hw h_step_hyp_60128
    (by rintro _ ⟨j, rfl⟩ i; exact hg (.inr j) (.inl i))
  have matrix_linear_le_lem_662 : u ⟨0, by omega⟩ ≠ u ⟨1, by omega⟩ := hu.ne (by simp [Fin.ext_iff])
  exact hinf (tensor_liouville_finite_of_euclid_lem matrix_linear_le_lem_662 fun z hz ↦ ⟨hN z hz _, hN z hz _⟩)

theorem tensor_liouville_eq_lem_896 : IsCoreArithmeticEqPred2216 := fun _ ↦
  ⟨fun hB S hS a b c hab ↦ ncard_le_of_euclid_lem le_rfl hS fun g ↦ hB g S hS a b c hab,
    fun hB S hS c r hr ↦ ncard_le_of_euclid_lem (by norm_num) hS fun g ↦ hB g S hS c r hr⟩

end Corollaries.AbelianHeightsNs156
