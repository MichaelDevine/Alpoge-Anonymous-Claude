module
public import Proofs.NumberField.NumberFieldPolyRingHom11
public import Proofs.General.AuxLeLemmas21
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open aux_sym_5167.V.aux_sym_7037

private def auxDef_7668 (b : ℕ) : Finset ℝ :=
  (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).image fun nd => (nd.1 : ℝ) / nd.2

private theorem card_le_lem_351 (b : ℕ) :
    (auxDef_7668 b).card ≤ (b + 1) * (b + 1) :=
  Finset.card_image_le.trans (by simp)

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
    refine (Set.encard_le_encard fun z hz => ?_).trans (Set.encard_pair hxy).le
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
      hc hxy hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
  · push Not at h
    exact (Set.encard_le_one_iff.mpr fun x y hx hy => h x hx y hy).trans one_le_two

theorem AuxNs1615.aux_lem_200 {n b : ℕ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} (h : AuxNs1615 b T p) {i j : Fin n} (hij : p i ≠ p j) :
    T.Finite := by
  set D := auxDef_7668 b
  have hsub : T ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z (p i) = r.1 ∧ dist z (p j) = r.2} := by
    intro z hz
    obtain ⟨t₀, ht₀, h₀⟩ := h z hz i
    obtain ⟨t₁, ht₁, h₁⟩ := h z hz j
    have hmem : ((t₀ : ℝ), (t₁ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨aux_mem_lem_1293 ht₀ (Rat.cast_nonneg.mp (h₀ ▸ dist_nonneg)),
        aux_mem_lem_1293 ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₀, h₁⟩
  refine Set.Finite.subset ((D ×ˢ D).finite_toSet.biUnion fun r _ => ?_) hsub
  exact Set.finite_of_encard_le_coe (aux_sym_5915 hij _ _)

theorem aux_lem_3439 : auxDef_12195 := by
  intro G G' hL hF g S p hS
  refine (hF g S p hS).imp id fun hN => ?_
  have hG := hL.1
  set D := auxDef_7668 (G g)
  have hp : p 0 ≠ p 1 := hS.2.1.1.ne (by decide)
  have hsub : S ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z (p 0) = r.1 ∧ dist z (p 1) = r.2} := by
    intro z hz
    obtain ⟨t₀, ht₀, h₀⟩ := hN z hz 0
    obtain ⟨t₁, ht₁, h₁⟩ := hN z hz 1
    have hmem : ((t₀ : ℝ), (t₁ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨aux_mem_lem_1293 ht₀ (Rat.cast_nonneg.mp (h₀ ▸ dist_nonneg)),
        aux_mem_lem_1293 ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₀, h₁⟩
  have h_step_40890 : S.encard ≤ ((D.card * D.card * 2 : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard hsub).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 2 fun r _ => aux_sym_5915 hp _ _).trans ?_
    simp [Finset.card_product]
  have hb : G g + 1 ≤ G^[2] g := by
    have h₁ := hG.aux_le_lem_9459 1 g
    exact hG.aux_sym_266 (by rw [Function.iterate_one]) (by omega)
  have hD : D.card ≤ G^[3] g := (card_le_lem_351 _).trans (hG.aux_sym_351 hb hb)
  have h₂ : 2 ≤ G^[4] g := hG.up (le_trans (by norm_num) (hG.aux_le_lem_4309 g)) (by norm_num)
  exact h_step_40890.trans (Nat.cast_le.mpr (hL.le (hG.aux_sym_351 (hG.aux_sym_351 hD hD) h₂) (by norm_num)))

end AuxNs3019.AuxNs1893
