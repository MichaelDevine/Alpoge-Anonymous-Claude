module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open Arithmetic2.V.EffectiveForm

private def matrixLinearDef_848 (b : ℕ) : Finset ℝ :=
  (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).image fun nd => (nd.1 : ℝ) / nd.2

private theorem card_le_lem_1004 (b : ℕ) :
    (matrixLinearDef_848 b).card ≤ (b + 1) * (b + 1) :=
  Finset.card_image_le.trans (by simp)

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
    refine (Set.encard_le_encard fun z hz => ?_).trans (Set.encard_pair hxy).le
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
      hc hxy hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
  · push Not at h
    exact (Set.encard_le_one_iff.mpr fun x y hx hy => h x hx y hy).trans one_le_two

theorem TensorLiouvilleNs52.convex_measure_eq_of_measurable_lem {n b : ℕ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} (h : TensorLiouvilleNs52 b T p) {i j : Fin n} (hij : p i ≠ p j) :
    T.Finite := by
  set D := matrixLinearDef_848 b
  have hsub : T ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z (p i) = r.1 ∧ dist z (p j) = r.2} := by
    intro z hz
    obtain ⟨t₀, ht₀, h₀⟩ := h z hz i
    obtain ⟨t₁, ht₁, h₁⟩ := h z hz j
    have hmem : ((t₀ : ℝ), (t₁ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨tensor_liouville_mem_lem_26 ht₀ (Rat.cast_nonneg.mp (h₀ ▸ dist_nonneg)),
        tensor_liouville_mem_lem_26 ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₀, h₁⟩
  refine Set.Finite.subset ((D ×ˢ D).finite_toSet.biUnion fun r _ => ?_) hsub
  exact Set.finite_of_encard_le_coe (ncard_abs_le_of_euclid_lem hij _ _)

theorem tensor_liouville_eq_lem_108 : IsAbelianHeightsEqPred1004 := by
  intro G G' hL hF g S p hS
  refine (hF g S p hS).imp id fun hN => ?_
  have hG := hL.1
  set D := matrixLinearDef_848 (G g)
  have hp : p 0 ≠ p 1 := hS.2.1.1.ne (by decide)
  have hsub : S ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z (p 0) = r.1 ∧ dist z (p 1) = r.2} := by
    intro z hz
    obtain ⟨t₀, ht₀, h₀⟩ := hN z hz 0
    obtain ⟨t₁, ht₁, h₁⟩ := hN z hz 1
    have hmem : ((t₀ : ℝ), (t₁ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨tensor_liouville_mem_lem_26 ht₀ (Rat.cast_nonneg.mp (h₀ ▸ dist_nonneg)),
        tensor_liouville_mem_lem_26 ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₀, h₁⟩
  have h_card_hyp_132 : S.encard ≤ ((D.card * D.card * 2 : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard hsub).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 2 fun r _ => ncard_abs_le_of_euclid_lem hp _ _).trans ?_
    simp [Finset.card_product]
  have hb : G g + 1 ≤ G^[2] g := by
    have h₁ := hG.artin_galois_le_lem_3310 1 g
    exact hG.log_le_lem_14 (by rw [Function.iterate_one]) (by omega)
  have hD : D.card ≤ G^[3] g := (card_le_lem_1004 _).trans (hG.tensor_liouville_le_lem_8 hb hb)
  have h₂ : 2 ≤ G^[4] g := hG.up (le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)) (by norm_num)
  exact h_card_hyp_132.trans (Nat.cast_le.mpr (hL.le (hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 hD hD) h₂) (by norm_num)))

end Corollaries.AbelianHeightsNs156
