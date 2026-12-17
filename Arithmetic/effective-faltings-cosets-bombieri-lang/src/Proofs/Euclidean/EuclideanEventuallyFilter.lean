module
public import Proofs.NumberField.NumberFieldMod34
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Geometry.Euclidean.Basic

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open AuxNs3904 Filter

private def auxDef_7668 (b : ℕ) : Finset ℝ :=
  (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).image fun nd ↦ (nd.1 : ℝ) / nd.2

private theorem aux_mem_lem_1293 {b : ℕ} {t : ℚ} (ht : AuxNs4904 b t) (h₀ : 0 ≤ t) :
    (t : ℝ) ∈ auxDef_7668 b := by
  refine Finset.mem_image.mpr ⟨(t.num.natAbs, t.den), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht.1), Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2)⟩,
    ?_⟩
  have hnum : ((t.num.natAbs : ℤ) : ℝ) = t.num := by
    rw [Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h₀)]
  simpa [Rat.cast_def] using congrArg (· / (t.den : ℝ)) hnum

private theorem aux_sym_5915 {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂) (r₁ r₂ : ℝ) :
    {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}.encard ≤ 2 := by
  by_cases h : ∃ x ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂},
      ∃ y ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    refine (Set.encard_le_encard fun z hz ↦ ?_).trans (Set.encard_pair hxy).le
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
      hc hxy hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
  · push Not at h
    exact (Set.encard_le_one_iff.mpr fun x y hx hy ↦ h x hx y hy).trans one_le_two

private theorem of_euclidean_lem_3 {T : Set (EuclideanSpace ℝ (Fin 2))}
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂) {b : ℕ}
    (hT : ∀ z ∈ T, AuxNs654 b z c₁ ∧ AuxNs654 b z c₂) : T.Finite := by
  set D := auxDef_7668 b
  have hsub : T ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z c₁ = r.1 ∧ dist z c₂ = r.2} := by
    intro z hz
    obtain ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩ := hT z hz
    have hmem : ((t₁ : ℝ), (t₂ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨aux_mem_lem_1293 ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg)),
        aux_mem_lem_1293 ht₂ (Rat.cast_nonneg.mp (h₂ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₁, h₂⟩
  have h_step_40890 : T.encard ≤ (((D ×ˢ D).card * 2 : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard hsub).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 2 fun r _ ↦ aux_sym_5915 hc _ _).trans ?_
    simp
  exact Set.finite_of_encard_le_coe h_step_40890

private theorem exists_of_euclidean_lem {ι : Type} [Finite ι] {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : euclideanDistDef_3 S) {v : ι → EuclideanSpace ℝ (Fin 2)} (aux_sym_6589 : ∀ i, v i ∈ S) :
    ∃ g, ∀ i j, AuxNs654 g (v i) (v j) := by
  have h : ∀ᶠ g in atTop, ∀ i j, AuxNs654 g (v i) (v j) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    obtain ⟨t, ht⟩ := hS _ (aux_sym_6589 i) _ (aux_sym_6589 j)
    exact eventually_atTop.2 ⟨max t.num.natAbs t.den, fun g hg ↦
      ⟨t, ⟨(le_max_left _ _).trans hg, (le_max_right _ _).trans hg⟩, ht⟩⟩
  exact h.exists

private theorem aux_sym_9472 {n : ℕ} (hn : 2 ≤ n) {B : ℕ → ℕ}
    {S Γ : Set (EuclideanSpace ℝ (Fin 2))} (hS : euclideanDistDef_3 S)
    (hB : ∀ g, auxDef_7439 n g (B g) S Γ) (hinf : (S ∩ Γ).Infinite) : (S \ Γ).encard ≤ 4 := by
  by_contra! h
  obtain ⟨W, h_step_18403, hW⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  have h_step_40416 : W.Finite := Set.finite_of_encard_eq_coe hW
  have hcard : h_step_40416.toFinset.card = 5 := by
    exact_mod_cast h_step_40416.encard_eq_coe_toFinset_card.symm.trans hW
  let e := h_step_40416.toFinset.equivFinOfCardEq hcard
  let w : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun j ↦ e.symm j
  have hw : Function.Injective w := Subtype.val_injective.comp e.symm.injective
  have h_step_53232 (j : Fin 5) : w j ∈ S \ Γ := h_step_18403 (h_step_40416.mem_toFinset.1 (e.symm j).2)
  let f := hinf.natEmbedding
  let u : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ f i
  have hu : Function.Injective u := Subtype.val_injective.comp (f.injective.comp Fin.val_injective)
  have h_step_35209 (i : Fin n) : u i ∈ S ∩ Γ := (f i).2
  obtain ⟨g, hg⟩ := exists_of_euclidean_lem hS (v := Sum.elim u w) fun
    | .inl i => (h_step_35209 i).1
    | .inr j => (h_step_53232 j).1
  have hN := hB g u w ⟨hu, h_step_35209, fun i j ↦ hg (.inl i) (.inl j)⟩ hw h_step_53232
    (by rintro _ ⟨j, rfl⟩ i; exact hg (.inr j) (.inl i))
  have aux_sym_3145 : u ⟨0, by omega⟩ ≠ u ⟨1, by omega⟩ := hu.ne (by simp [Fin.ext_iff])
  exact hinf (of_euclidean_lem_3 aux_sym_3145 fun z hz ↦ ⟨hN z hz _, hN z hz _⟩)

theorem aux_lem_31328 : auxDef_10503 := fun _ ↦
  ⟨fun hB S hS a b c hab ↦ aux_sym_9472 le_rfl hS fun g ↦ hB g S hS a b c hab,
    fun hB S hS c r hr ↦ aux_sym_9472 (by norm_num) hS fun g ↦ hB g S hS c r hr⟩

end AuxNs3019.AuxNs1893
