import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs5
open _root_.aux_sym_5167.aux_sym_7962.Order _root_.aux_sym_5167.aux_sym_7962.AuxNs102 Complex

variable {k d : ℕ}

private theorem aux_eq_lem_9528 {a : ℕ → ℝ} (ha : StrictMono a) {m n : ℕ} {x : ℝ}
    (hm : x ∈ Ioo (a m) (a (m + 1))) (hn : x ∈ Ioo (a n) (a (n + 1))) : m = n := by
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with h | h
  · have : a (m + 1) ≤ a n := ha.monotone (by omega)
    linarith [hm.2, hn.1]
  · have : a (n + 1) ≤ a m := ha.monotone (by omega)
    linarith [hm.1, hn.2]

private theorem complex_prod_eq_of_poly_lem_3 {n : ℕ} {p : ℂ[X]} (h_step_16576 : p.Monic) (aux_sym_8921 : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  have hcard : p.roots.toList.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, aux_sym_8921]
  refine ⟨fun i => p.roots.toList[(i : ℕ)]'(by rw [hcard]; exact i.2), ?_⟩
  have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_step_16576
    IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← h1, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_getElem]
  rw [← Fin.prod_congr' _ (by simp [hcard] : n = _)]
  simp [List.getElem_map]

private theorem eq_of_complex_prod_lem_5 {n : ℕ} {y : Fin n → ℂ} {z : ℂ}
    (hz : (∏ i, (X - C (y i))).IsRoot z) : ∃ j, z = y j := by
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  exact ⟨j, by simpa [sub_eq_zero] using hj⟩

theorem complex_eventually_lt_of_continuous_lem (aux_sym_1774 : polyComplexEventuallyDef_2) (Q : AuxStruct41 k (d + 2)) (u : ℂ → AuxNs1909 k (d + 2)) (L : ℕ)
    (a : ℕ → ℝ) (β : ℕ → ℂ) (t : ℕ) (hu : ContinuousAt u 0) (h_step_26491 : AuxNs435 (u 0) L a β) (h' : ℝ)
    (hh' : (β t).im < h') :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : aux_sym_8606 k (d + 2)) col, w.1 = u s → auxDef_4448 Q.R w L a col →
      Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t} := by
  have ha := h_step_26491.1
  obtain ⟨h_step_16576, aux_sym_8921, -, -, h_step_42453⟩ := aux_sym_1774 (d + 2) (u 0).2
  obtain ⟨y, hy⟩ := complex_prod_eq_of_poly_lem_3 h_step_16576 aux_sym_8921
  have aux_sym_5102 : ∀ j, (aux_decl_332 (u 0).2).IsRoot (y j) := by
    intro j
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  choose T h_step_43054 hyT using fun j => h_step_26491.2.2 (y j) (Or.inr (aux_sym_5102 j))
  set U : Fin (d + 2) → Set ℂ := fun j =>
    {z | z.re ∈ Ioo (a (T j)) (a (T j + 1)) ∧ z.im < (y j).im + (h' - (β t).im)} with hU
  have hUo : ∀ j, IsOpen (U j) := fun j =>
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im continuous_const)
  have hyU : ∀ j, y j ∈ U j := by
    intro j
    refine ⟨?_, by linarith⟩
    rw [hyT j]
    exact h_step_26491.2.1 (T j) (h_step_43054 j)
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ball (y j) δ ⊆ U j := by
    refine Filter.eventually_all.2 fun j => ?_
    obtain ⟨h_step_49538, h_step_2062, hsub⟩ := Metric.isOpen_iff.mp (hUo j) (y j) (hyU j)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h_step_2062)] with δ hδ
    exact (ball_subset_ball (le_of_lt hδ)).trans hsub
  obtain ⟨δ, h_step_51827, h_step_4630⟩ := (hδ.and self_mem_nhdsWithin).exists
  have hsnd : Tendsto (fun s => (u s).2) (𝓝 0) (𝓝 (u 0).2) := (continuous_snd.tendsto _).comp hu
  filter_upwards [hsnd.eventually (h_step_42453 y hy δ h_step_4630)] with s hs
  obtain ⟨y', hy', hyy'⟩ := hs
  intro w col hw hcol
  ext i
  simp only [AuxNs141.at, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
  have h_step_10455 := (hcol.2 i).2
  constructor
  · rintro ⟨aux_sym_8919, -⟩
    exact aux_eq_lem_9528 ha h_step_10455 aux_sym_8919
  · intro hci
    rw [hci] at h_step_10455
    refine ⟨h_step_10455, ?_⟩
    have hz : (∏ j, (X - C (y' j))).IsRoot (Q.R.y w.aux_decl_326 i) := by
      rw [← hy']
      have hp := Q.R.prod w.aux_decl_326
      have h1 : (w.aux_decl_326).1 = (u s).2 := by simp [aux_sym_8606.aux_decl_326, hw]
      rw [h1] at hp
      rw [hp, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨j, hj⟩ := eq_of_complex_prod_lem_5 hz
    have h_step_18426 : Q.R.y w.aux_decl_326 i ∈ U j := by
      refine h_step_51827 j ?_
      rw [hj, mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_pi_norm (y' - y) j) hyy'
    have h_step_1243 : T j = t := aux_eq_lem_9528 ha h_step_18426.1 h_step_10455
    have h_step_52459 : y j = β t := by rw [hyT j, h_step_1243]
    have := h_step_18426.2
    rw [h_step_52459] at this
    linarith

end aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs5
