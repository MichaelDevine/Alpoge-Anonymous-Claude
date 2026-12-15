import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open _root_.Arithmetic2.MilnorWood.Order

variable {d : ℕ}

private def coreArithmeticDef_2304 (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

private theorem inj_prop_lem_58 : Function.Injective coreArithmeticDef_2304 := by
  intro z w h
  simp only [coreArithmeticDef_2304, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private def combinatoricsGraphDef_616 (b : Fin d → ℂ) (i : Fin d) : ℂ := (coeff_le_lem_2 b).roots.toList.getD i 0

private theorem combinatorics_graph_eq_lem_1220 (hR : IsAnalyticNatDegNormEventuallyPred) (b : Fin d → ℂ) : (coeff_le_lem_2 b).roots.toList.length = d := by
  obtain ⟨-, IsPolyCoeffNatDegLePred6, -⟩ := hR d b
  rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, IsPolyCoeffNatDegLePred6]

private theorem prod_eq_lem_404 (hR : IsAnalyticNatDegNormEventuallyPred) (b : Fin d → ℂ) :
    coeff_le_lem_2 b = ∏ i, (X - C (combinatoricsGraphDef_616 b i)) := by
  obtain ⟨h_step_hyp_18768, IsPolyCoeffNatDegLePred6, -⟩ := hR d b
  have hl := combinatorics_graph_eq_lem_1220 hR b
  have hcard : (coeff_le_lem_2 b).roots.card = (coeff_le_lem_2 b).natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
  calc coeff_le_lem_2 b = ((coeff_le_lem_2 b).roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_step_hyp_18768 hcard).symm
    _ = (((coeff_le_lem_2 b).roots.toList.map fun a => X - C a)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    _ = ∏ i, (X - C (combinatoricsGraphDef_616 b i)) := by
        rw [← Fin.prod_univ_getElem]
        refine Fintype.prod_equiv (finCongr (by simp [hl])) _ _ fun i => ?_
        have hi : (i : ℕ) < (coeff_le_lem_2 b).roots.toList.length := by simpa using i.2
        simp [combinatoricsGraphDef_616, List.getElem?_eq_getElem hi]

private theorem inj_eq_lem_306 (hR : IsAnalyticNatDegNormEventuallyPred) (b : ConvexMeasureNs18 d) : Function.Injective (combinatoricsGraphDef_616 b.1) := by
  intro i j h
  have hl := combinatorics_graph_eq_lem_1220 hR b.1
  have hn : ((coeff_le_lem_2 b.1).roots.toList).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact nodup_roots b.2
  have hi : (i : ℕ) < (coeff_le_lem_2 b.1).roots.toList.length := by rw [hl]; exact i.2
  have hj : (j : ℕ) < (coeff_le_lem_2 b.1).roots.toList.length := by rw [hl]; exact j.2
  simp only [combinatoricsGraphDef_616, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at h
  exact Fin.ext (hn.getElem_inj_iff.mp h)

private def prodDef_18 (b : ConvexMeasureNs18 d) (i : Fin d) : ℂ :=
  combinatoricsGraphDef_616 b.1 (Tuple.sort (fun j => coreArithmeticDef_2304 (combinatoricsGraphDef_616 b.1 j)) i)

private theorem prod_eq_lem_486 (hR : IsAnalyticNatDegNormEventuallyPred) (b : ConvexMeasureNs18 d) : coeff_le_lem_2 b.1 = ∏ i, (X - C (prodDef_18 b i)) := by
  rw [prod_eq_lem_404 hR b.1]
  exact (Equiv.prod_comp _ fun i => X - C (combinatoricsGraphDef_616 b.1 i)).symm

private theorem combinatorics_graph_eq_lem_4838 (hR : IsAnalyticNatDegNormEventuallyPred) (b : ConvexMeasureNs18 d) :
    StrictMono fun i => toLex ((prodDef_18 b i).re, (prodDef_18 b i).im) := by
  have hm := Tuple.monotone_sort fun j => coreArithmeticDef_2304 (combinatoricsGraphDef_616 b.1 j)
  exact hm.strictMono_of_injective
    (inj_prop_lem_58.comp ((inj_eq_lem_306 hR b).comp (Tuple.sort _).injective))

private theorem inj_prod_exists_lem_2 (hR : IsAnalyticNatDegNormEventuallyPred) (b : ConvexMeasureNs18 d) : Function.Injective (prodDef_18 b) :=
  (inj_eq_lem_306 hR b).comp (Tuple.sort _).injective

private theorem combinatorics_graph_eq_of_prod_lem (hR : IsAnalyticNatDegNormEventuallyPred) (b : ConvexMeasureNs18 d) (a : Fin d → ℂ)
    (h : coeff_le_lem_2 b.1 = ∏ i, (X - C (a i))) : ∃ σ : Perm (Fin d), ∀ i, prodDef_18 b (σ i) = a i := by
  have key : ∀ c : Fin d → ℂ, (∏ i, (X - C (c i))).roots = Finset.univ.val.map c := by
    intro c
    rw [Finset.prod_eq_multiset_prod, show (fun i => X - C (c i)) = (fun a => X - C a) ∘ c from rfl,
      ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hroots : Finset.univ.val.map a = Finset.univ.val.map (prodDef_18 b) := by
    rw [← key, ← key, ← h, ← prod_eq_lem_486 hR b]
  have hmem : ∀ i, ∃ j, prodDef_18 b j = a i := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    rw [hroots, Multiset.mem_map] at this
    obtain ⟨j, -, hj⟩ := this
    exact ⟨j, hj⟩
  choose τ hτ using hmem
  have hsurj : Function.Surjective τ := fun j => by
    have : prodDef_18 b j ∈ Finset.univ.val.map a := by
      rw [hroots]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp this
    exact ⟨i, inj_prod_exists_lem_2 hR b (by rw [hτ, hi])⟩
  exact ⟨Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, hτ⟩

open Classical in
private def IsInjNormExistsPred4 (z : Fin d → ℂ) : ℝ :=
  if h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ then h.choose else 1

private theorem norm_ne_of_inj_lem {z : Fin d → ℂ} (hz : Function.Injective z) :
    0 < IsInjNormExistsPred4 z ∧ ∀ p r, p ≠ r → IsInjNormExistsPred4 z ≤ ‖z p - z r‖ := by
  have h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
      have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
      refine hδ.and ?_
      simp only [eventually_all]
      intro p r hpr
      have hpos : 0 < ‖z p - z r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hpr))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with δ hδ using hδ.le
    exact matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  simp only [IsInjNormExistsPred4, h, ↓reduceDIte]
  exact h.choose_spec

private def IsInjNormLtPred (z z' : Fin d → ℂ) (ε : ℝ) (σ : Perm (Fin d)) : Prop := ∀ p, ‖z' (σ p) - z p‖ < ε

private theorem combinatorics_graph_eq_of_inj_lem_22 {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ τ : Perm (Fin d)}
    (hσ : IsInjNormLtPred z z' (IsInjNormExistsPred4 z / 3) σ) (hτ : IsInjNormLtPred z z' (IsInjNormExistsPred4 z / 3) τ) : σ = τ := by
  ext p
  by_contra coeff_ne_zero_of_val_lem
  set r := σ.symm (τ p)
  have hr : σ r = τ p := σ.apply_symm_apply _
  have hrp : p ≠ r := fun h => coeff_ne_zero_of_val_lem (by rw [← hr, ← h])
  obtain ⟨hpos, hle⟩ := norm_ne_of_inj_lem hz
  have h₁ := hσ r
  have h₂ := hτ p
  rw [hr] at h₁
  have := hle p r hrp
  have h₃ : ‖z p - z r‖ ≤ ‖z' (τ p) - z r‖ + ‖z' (τ p) - z p‖ := by
    calc ‖z p - z r‖ = ‖(z' (τ p) - z r) - (z' (τ p) - z p)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

open Classical in
private def IsInjExistsPred8 (z z' : Fin d → ℂ) : Perm (Fin d) :=
  if h : ∃ σ, IsInjNormLtPred z z' (IsInjNormExistsPred4 z / 3) σ then h.choose else 1

private theorem combinatorics_graph_eq_of_inj_lem_16 {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ : Perm (Fin d)}
    (hσ : IsInjNormLtPred z z' (IsInjNormExistsPred4 z / 3) σ) : IsInjExistsPred8 z z' = σ := by
  have h : ∃ σ, IsInjNormLtPred z z' (IsInjNormExistsPred4 z / 3) σ := ⟨σ, hσ⟩
  simp only [IsInjExistsPred8, h, ↓reduceDIte]
  exact combinatorics_graph_eq_of_inj_lem_22 hz h.choose_spec hσ

private theorem tendsto_eq_lem_134 (hR : IsAnalyticNatDegNormEventuallyPred) (b : ConvexMeasureNs18 d) (p : Fin d) :
    Tendsto (fun b' => prodDef_18 b' (IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b') p)) (𝓝 b) (𝓝 (prodDef_18 b p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hpos, -⟩ := norm_ne_of_inj_lem (inj_prod_exists_lem_2 hR b)
  have hδ : 0 < min ε (IsInjNormExistsPred4 (prodDef_18 b) / 3) := lt_min hε (by linarith)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := ((hR d b.1).2.2.2.2 (prodDef_18 b) (prod_eq_lem_486 hR b) _ hδ)
  filter_upwards [(continuous_subtype_val.tendsto b).eventually matrix_linear_eq_of_mvpoly_poly_lem_12] with b' ⟨a, ha, hna⟩
  obtain ⟨σ, hσ⟩ := combinatorics_graph_eq_of_prod_lem hR b' a ha
  have h_eq_hyp_3334 : ∀ q, ‖prodDef_18 b' (σ q) - prodDef_18 b q‖ < min ε (IsInjNormExistsPred4 (prodDef_18 b) / 3) := fun q => by
    rw [hσ]
    exact lt_of_le_of_lt (norm_le_pi_norm (a - prodDef_18 b) q) hna
  have hm : IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b') = σ :=
    combinatorics_graph_eq_of_inj_lem_16 (inj_prod_exists_lem_2 hR b) fun q => (h_eq_hyp_3334 q).trans_le (min_le_right _ _)
  rw [hm, dist_eq_norm]
  exact (h_eq_hyp_3334 p).trans_le (min_le_left _ _)

private def WittSubspacePointsNs4 (z w : Fin d → ℂ) : Prop :=
  ∀ p q, ((z p).re < (z q).re → (w p).re < (w q).re) ∧ ((z p).im < (z q).im → (w p).im < (w q).im)

private theorem combinatorics_graph_eventually_lem_8 (hR : IsAnalyticNatDegNormEventuallyPred) (b : ConvexMeasureNs18 d) :
    ∀ᶠ b' in 𝓝 b, WittSubspacePointsNs4 (prodDef_18 b) fun p => prodDef_18 b' (IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b') p) := by
  have ht := tendsto_eq_lem_134 hR b
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ p, Tendsto (fun b' => (prodDef_18 b' (IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b') p)).re) (𝓝 b)
      (𝓝 (prodDef_18 b p).re) := fun p => (Complex.continuous_re.tendsto _).comp (ht p)
  have core_arithmetic_eq_of_has_deriv_lem : ∀ p, Tendsto (fun b' => (prodDef_18 b' (IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b') p)).im) (𝓝 b)
      (𝓝 (prodDef_18 b p).im) := fun p => (Complex.continuous_im.tendsto _).comp (ht p)
  unfold WittSubspacePointsNs4
  simp only [eventually_all]
  intro p q
  refine Eventually.and ?_ ?_
  · by_cases h : (prodDef_18 b p).re < (prodDef_18 b q).re
    · filter_upwards [(core_arithmetic_eq_of_has_deriv_lem_2 p).eventually_lt (core_arithmetic_eq_of_has_deriv_lem_2 q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (prodDef_18 b p).im < (prodDef_18 b q).im
    · filter_upwards [(core_arithmetic_eq_of_has_deriv_lem p).eventually_lt (core_arithmetic_eq_of_has_deriv_lem q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem combinatorics_graph_eventually_lem_36 (hR : IsAnalyticNatDegNormEventuallyPred) (b : ConvexMeasureNs18 d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b' in 𝓝 b, IsInjNormLtPred (prodDef_18 b) (prodDef_18 b') ε (IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b')) := by
  unfold IsInjNormLtPred
  simp only [eventually_all]
  intro p
  have := (Metric.tendsto_nhds.mp (tendsto_eq_lem_134 hR b p)) ε hε
  simpa only [dist_eq_norm] using this

private theorem combinatorics_graph_prop_lem_144 (hR : IsAnalyticNatDegNormEventuallyPred) {b b' b'' : ConvexMeasureNs18 d}
    (h₁ : WittSubspacePointsNs4 (prodDef_18 b) fun p => prodDef_18 b' (IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b') p))
    (h₂ : WittSubspacePointsNs4 (prodDef_18 b') fun p => prodDef_18 b'' (IsInjExistsPred8 (prodDef_18 b') (prodDef_18 b'') p)) :
    IsCoreArithmeticLtPred52 (IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b')) (IsInjExistsPred8 (prodDef_18 b') (prodDef_18 b'')) := by
  intro p q hpq hqp
  have key : ∀ (c : ConvexMeasureNs18 d) (i j : Fin d), i < j ↔
      (prodDef_18 c i).re < (prodDef_18 c j).re ∨ (prodDef_18 c i).re = (prodDef_18 c j).re ∧ (prodDef_18 c i).im < (prodDef_18 c j).im :=
    fun c i j => ((combinatorics_graph_eq_lem_4838 hR c).lt_iff_lt).symm.trans Prod.Lex.toLex_lt_toLex
  rw [key b] at hpq
  rw [key b'] at hqp
  rw [key b'']
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ p q).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have := (h₁ p q).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ _ _).1 h')
    · linarith

private theorem combinatorics_graph_eq_lem_6326 {lift : Perm (Fin d) → MulAut (Order.CoreArithmeticNs212 d)}
    (hmul : ∀ π π', IsCoreArithmeticLtPred52 π π' → lift (π' * π) = lift π' * lift π) : lift 1 = 1 := by
  have h := hmul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

theorem combinatorics_graph_eq_lem_2240 : IsCoreArithmeticEqPred396 := by
  intro hL hR d
  obtain ⟨lift, hlift, hmul, polynomial_rings_eq_lem_148⟩ := hL d
  refine ⟨⟨prodDef_18, fun b b' => IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b'),
    fun b b' => lift (IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b')), prod_eq_lem_486 hR, combinatorics_graph_eq_lem_4838 hR,
    tendsto_eq_lem_134 hR, ⟨fun b => ?_, fun b => ?_⟩, fun b b' => hlift _, fun b b' P hP => polynomial_rings_eq_lem_148 _ P hP⟩⟩
  · have h1 : IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b) = 1 :=
      combinatorics_graph_eq_of_inj_lem_16 (inj_prod_exists_lem_2 hR b) fun p => by simpa using (norm_ne_of_inj_lem (inj_prod_exists_lem_2 hR b)).1
    simp only [h1, combinatorics_graph_eq_lem_6326 hmul]
  · have hε : 0 < IsInjNormExistsPred4 (prodDef_18 b) / 6 := by linarith [(norm_ne_of_inj_lem (inj_prod_exists_lem_2 hR b)).1]
    filter_upwards [combinatorics_graph_eventually_lem_36 hR b hε, combinatorics_graph_eventually_lem_8     hR b] with b' m₁ k₁
    filter_upwards [combinatorics_graph_eventually_lem_36 hR b' hε,            combinatorics_graph_eventually_lem_8 hR b'] with b'' m₂ k₂
    have hm : IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b'')  =
        IsInjExistsPred8 (prodDef_18 b') (prodDef_18 b'') * IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b') := by
      refine combinatorics_graph_eq_of_inj_lem_16 (inj_prod_exists_lem_2 hR b)              fun p => ?_
      have e₁ := m₁ p
      have e₂ := m₂ (IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b') p)
      have := norm_sub_le_of_le e₂.le e₁.le
      simp only [Perm.mul_apply]
      calc _ = ‖(prodDef_18 b'' (IsInjExistsPred8 (prodDef_18   b') (prodDef_18 b'') (IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b') p)) -
              prodDef_18 b' (IsInjExistsPred8 (prodDef_18 b)    (prodDef_18 b') p)) +
            (prodDef_18 b' (IsInjExistsPred8 (prodDef_18 b) (prodDef_18 b') p) - prodDef_18 b p)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < IsInjNormExistsPred4 (prodDef_18 b) / 6 + IsInjNormExistsPred4 (prodDef_18 b) / 6 := add_lt_add e₂ e₁
        _ = _ := by ring
    simp only [hm, hmul _ _ (combinatorics_graph_prop_lem_144 hR k₁       k₂)]

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
