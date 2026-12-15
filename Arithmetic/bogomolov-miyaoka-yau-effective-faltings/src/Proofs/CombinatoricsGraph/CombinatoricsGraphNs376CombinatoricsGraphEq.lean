import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140.CombinatoricsGraphNs376
open _root_.Arithmetic2.MilnorWood.Order _root_.Arithmetic2.MilnorWood.CoreArithmeticNs52 Complex

variable {k d : ℕ}

private theorem combinatorics_graph_eq_lem_3536 {a : ℕ → ℝ} (ha : StrictMono a) {m n : ℕ} {x : ℝ}
    (hm : x ∈ Ioo (a m) (a (m + 1))) (hn : x ∈ Ioo (a n) (a (n + 1))) : m = n := by
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
  · have : a (m + 1) ≤ a n := ha.monotone (by omega)
    linarith [hm.2, hn.1]
  · have : a (n + 1) ≤ a m := ha.monotone (by omega)
    linarith [hm.1, hn.2]

private theorem prod_eq_of_nat_deg_lem_6 {n : ℕ} {p : ℂ[X]} (h_step_hyp_18768 : p.Monic) (IsPolyCoeffNatDegLePred6 : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  have hcard : p.roots.toList.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, IsPolyCoeffNatDegLePred6]
  refine ⟨fun i => p.roots.toList[(i : ℕ)]'(by rw [hcard]; exact i.2), ?_⟩
  have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_step_hyp_18768
    IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← h1, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_getElem]
  rw [← Fin.prod_congr' _ (by simp [hcard] : n = _)]
  simp [List.getElem_map]

private theorem combinatorics_graph_exists_of_prod_lem {n : ℕ} {y : Fin n → ℂ} {z : ℂ}
    (hz : (∏ i, (X - C (y i))).IsRoot z) : ∃ j, z = y j := by
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  exact ⟨j, by simpa [sub_eq_zero] using hj⟩

theorem abs_eventually_of_cont_lem_4 (val_fld_896 : IsAnalyticNatDegNormEventuallyPred) (Q : ArtinGaloisNs206 k (d + 2)) (u : ℂ → Plane k (d + 2)) (L : ℕ)
    (a : ℕ → ℝ) (β : ℕ → ℂ) (t : ℕ) (hu : ContinuousAt u 0) (h_eq_hyp_4572 : ConvexMeasureNs98 (u 0) L a β) (h' : ℝ)
    (hh' : (β t).im < h') :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : CoreArithmeticNs3170 k (d + 2)) col, w.1 = u s → IsWittSubspaceEqPred530 Q.R w L a col →
      Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t} := by
  have ha := h_eq_hyp_4572.1
  obtain ⟨h_step_hyp_18768, IsPolyCoeffNatDegLePred6, -, -, h_step_hyp_47996⟩ := val_fld_896 (d + 2) (u 0).2
  obtain ⟨y, hy⟩ := prod_eq_of_nat_deg_lem_6 h_step_hyp_18768 IsPolyCoeffNatDegLePred6
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ j, (coeff_le_lem_2 (u 0).2).IsRoot (y j) := by
    intro j
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  choose T h_mem_hyp_3310 hyT using fun j => h_eq_hyp_4572.2.2 (y j) (Or.inr (witt_subspace_prop_of_mvpoly_poly_lem_138 j))
  set U : Fin (d + 2) → Set ℂ := fun j =>
    {z | z.re ∈ Ioo (a (T j)) (a (T j + 1)) ∧ z.im < (y j).im + (h' - (β t).im)} with hU
  have hUo : ∀ j, IsOpen (U j) := fun j =>
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im continuous_const)
  have hyU : ∀ j, y j ∈ U j := by
    intro j
    refine ⟨?_, by linarith⟩
    rw [hyT j]
    exact h_eq_hyp_4572.2.1 (T j) (h_mem_hyp_3310 j)
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ball (y j) δ ⊆ U j := by
    refine Filter.eventually_all.2 fun j => ?_
    obtain ⟨h_step_hyp_55938, h_step_hyp_2408, hsub⟩ := Metric.isOpen_iff.mp (hUo j) (y j) (hyU j)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h_step_hyp_2408)] with δ hδ
    exact (ball_subset_ball (le_of_lt hδ)).trans hsub
  obtain ⟨δ, h_step_hyp_58548, h_lt_hyp_178⟩ := (hδ.and self_mem_nhdsWithin).exists
  have hsnd : Tendsto (fun s => (u s).2) (𝓝 0) (𝓝 (u 0).2) := (continuous_snd.tendsto _).comp hu
  filter_upwards [hsnd.eventually (h_step_hyp_47996 y hy δ h_lt_hyp_178)] with s hs
  obtain ⟨y', hy', hyy'⟩ := hs
  intro w col hw hcol
  ext i
  simp only [ArtinGaloisNs14.at, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
  have h_eq_hyp_1830 := (hcol.2 i).2
  constructor
  · rintro ⟨core_arithmetic_eq_of_has_deriv_lem_2, -⟩
    exact combinatorics_graph_eq_lem_3536 ha h_eq_hyp_1830 core_arithmetic_eq_of_has_deriv_lem_2
  · intro hci
    rw [hci] at h_eq_hyp_1830
    refine ⟨h_eq_hyp_1830, ?_⟩
    have hz : (∏ j, (X - C (y' j))).IsRoot (Q.R.y w.poly_deriv_ne_zero_lem i) := by
      rw [← hy']
      have hp := Q.R.prod w.poly_deriv_ne_zero_lem
      have h1 : (w.poly_deriv_ne_zero_lem).1 = (u s).2 := by simp [CoreArithmeticNs3170.poly_deriv_ne_zero_lem, hw]
      rw [h1] at hp
      rw [hp, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨j, hj⟩ := combinatorics_graph_exists_of_prod_lem hz
    have h_lt_hyp_728 : Q.R.y w.poly_deriv_ne_zero_lem i ∈ U j := by
      refine h_step_hyp_58548 j ?_
      rw [hj, mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_pi_norm (y' - y) j) hyy'
    have h_step_hyp_1460 : T j = t := combinatorics_graph_eq_lem_3536 ha h_lt_hyp_728.1 h_eq_hyp_1830
    have h_step_hyp_59288 : y j = β t := by rw [hyT j, h_step_hyp_1460]
    have := h_lt_hyp_728.2
    rw [h_step_hyp_59288] at this
    linarith

end Arithmetic2.MilnorWood.LinearRecurrenceNs140.CombinatoricsGraphNs376
