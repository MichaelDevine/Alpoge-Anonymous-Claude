module
public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

variable {ι L : Type} [Field L] (v : AbsoluteValue L ℝ) {a : ι → L}

private theorem combinatorics_graph_exists_of_inj_card_lem (ha : Function.Injective a) {T : Finset ι} (hT : 2 ≤ T.card) :
    ∃ i₀ ∈ T, ∃ j₀ ∈ T, ∃ D, 0 < D ∧ v (a j₀ - a i₀) = D ∧
      ∀ m ∈ T, ∀ m' ∈ T, v (a m - a m') ≤ D := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hT
  obtain ⟨⟨i₀, j₀⟩, hp, hmax⟩ := (T ×ˢ T).exists_max_image (fun p => v (a p.2 - a p.1))
    ⟨(x, y), Finset.mk_mem_product hx hy⟩
  rw [Finset.mem_product] at hp
  refine ⟨i₀, hp.1, j₀, hp.2, _, ?_, rfl,
    fun m hm m' hm' => hmax (m', m) (Finset.mk_mem_product hm' hm)⟩
  exact (v.pos (sub_ne_zero.2 (ha.ne hxy.symm))).trans_le
    (hmax (x, y) (Finset.mk_mem_product hx hy))

variable [DecidableEq ι]

private theorem combinatorics_graph_prop_of_inj_lem (ha : Function.Injective a) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) :
    IsCardExistsPred48 v a 1 := by
  intro T hT
  obtain ⟨i₀, hi₀, j₀, prop_fld_236, D, hD, h_step_hyp_11626, hmax⟩ := combinatorics_graph_exists_of_inj_card_lem v ha hT
  refine ⟨T.filter (fun l => v (a l - a i₀) < D), Finset.filter_subset _ _,
    ⟨i₀, by simp [hi₀, hD]⟩, ⟨j₀, by simp [prop_fld_236, h_step_hyp_11626]⟩, ?_⟩
  intro l hl l' hl' m hm m' hm'
  simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_lt] at hl hl'
  rw [one_mul, v.map_sub (a l)]
  refine (hmax m hm m' hm').trans (not_lt.1 fun hlt => ?_)
  have h := core_arithmetic_eq_lem_15176 (a l' - a l) (a l - a i₀)
  rw [sub_add_sub_cancel] at h
  exact ((hl'.2 hl'.1).trans h).not_gt (sup_lt_iff.2 ⟨hlt, hl.2⟩)

private theorem card_prop_of_inj_lem [Fintype ι] (ha : Function.Injective a) :
    IsCardExistsPred48 v a (Fintype.card ι) := by
  intro T hT
  obtain ⟨i₀, hi₀, j₀, prop_fld_236, D, hD, h_step_hyp_11626, hmax⟩ := combinatorics_graph_exists_of_inj_card_lem v ha hT
  have hn : (0 : ℝ) < T.card := by exact_mod_cast (by omega : 0 < T.card)
  have hlt : ∀ k : ℕ, k < T.card → (k : ℝ) * D / T.card < D := fun k hk => by
    rw [div_lt_iff₀ hn, mul_comm D]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hk) hD
  have val_fld_2332 : ∃ m < T.card - 1, ∀ l ∈ T, v (a l - a i₀) ≤ m * D / T.card ∨
      (m + 1) * D / T.card < v (a l - a i₀) := by
    by_contra! h
    have : Nonempty ι := ⟨i₀⟩
    choose! g h_eq_hyp_538 h_step_hyp_51526 h_step_hyp_47790 using h
    have hmaps : Set.MapsTo g (Finset.range (T.card - 1)) ((T.erase i₀).erase j₀) := by
      intro k hk
      rw [Finset.coe_range, Set.mem_Iio] at hk
      refine Finset.mem_erase.2 ⟨fun he => ?_, Finset.mem_erase.2 ⟨fun he => ?_, h_eq_hyp_538 k hk⟩⟩
      · have := h_step_hyp_47790 k hk
        rw [he, h_step_hyp_11626] at this
        exact this.not_gt (by exact_mod_cast hlt (k + 1) (by omega))
      · have := h_step_hyp_51526 k hk
        rw [he, sub_self, map_zero] at this
        exact this.not_ge (div_nonneg (mul_nonneg k.cast_nonneg hD.le) hn.le)
    have h_ne_hyp_368 : j₀ ≠ i₀ := fun he =>
      hD.ne' (by rw [← h_step_hyp_11626, he, sub_self, map_zero])
    have hcard : ((T.erase i₀).erase j₀).card < (Finset.range (T.card - 1)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h_ne_hyp_368, prop_fld_236⟩),
        Finset.card_erase_of_mem hi₀, Finset.card_range]
      omega
    obtain ⟨x, hx, y, hy, hxy, h_step_hyp_344⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    rw [Finset.mem_range] at hx hy
    have IsMatrixLePred24 : ∀ x y, x < y → y < T.card - 1 → g x ≠ g y := fun x y hxy hy he => by
      have h1 := h_step_hyp_47790 x (by omega)
      have h2 := h_step_hyp_51526 y hy
      rw [← he] at h2
      have h3 : ((x : ℝ) + 1) * D / T.card ≤ y * D / T.card :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt hxy) hD.le) hn.le
      linarith
    rcases hxy.lt_or_gt with h | h
    · exact IsMatrixLePred24 x y h hy h_step_hyp_344
    · exact IsMatrixLePred24 y x h hx h_step_hyp_344.symm
  obtain ⟨m, hm, val_fld_2332⟩ := val_fld_2332
  refine ⟨T.filter (fun l => v (a l - a i₀) ≤ m * D / T.card), Finset.filter_subset _ _,
    ⟨i₀, by simpa [hi₀] using div_nonneg (mul_nonneg m.cast_nonneg hD.le) hn.le⟩,
    ⟨j₀, by simpa [prop_fld_236, h_step_hyp_11626] using hlt m (by omega)⟩, ?_⟩
  intro l hl l' hl' k hk k' hk'
  simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_le] at hl hl'
  have h_norm_le_hyp_172 := (val_fld_2332 l' hl'.1).resolve_left (not_le.2 (hl'.2 hl'.1))
  have h_eq_hyp_6180 := v.sub_le (a l') (a l) (a i₀)
  have hsplit : ((m : ℝ) + 1) * D / T.card = m * D / T.card + D / T.card := by ring
  have h_step_hyp_47996 : D < v (a l - a l') * T.card := by
    rw [← div_lt_iff₀ hn, v.map_sub]
    linarith [hl.2]
  have h_card_le_hyp_66 : (T.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast T.card_le_univ
  nlinarith [hmax k hk k' hk', v.nonneg (a l - a l')]

theorem combinatorics_graph_eq_lem_3084 : InjCardStruct := by
  intro ι _ _ L _ v a ha
  exact ⟨card_prop_of_inj_lem v ha, combinatorics_graph_prop_of_inj_lem v ha⟩

end Arithmetic2.CurveReduction.WittSubspaceNs32
