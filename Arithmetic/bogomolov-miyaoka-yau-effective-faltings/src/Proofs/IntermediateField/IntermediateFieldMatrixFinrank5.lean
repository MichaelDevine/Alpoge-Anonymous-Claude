import Proofs.IntermediateField.IntermediateFieldMatrixNnreal7

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem aux_sym_10688 : auxDef_13507 := by
  intro k hF hA hN hG hR hI hV L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ σ₀ hs h_step_36334 hd
  have hC := k.aux_sym_5632
  have h := k.aux_sym_5298 ht
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l, l1, -, aux_sym_1247⟩ := hR L Ω F t ht ι s hs0 Z aux_sym_7014
  have hσ := (aux_sym_619 l l1).1
  have h1 := fun b => (hA L Ω F t ht ι s hs0 b).1 l
  generalize aux_decl_730 Ω s l = σ at hσ aux_sym_1247 h1
  rw [(hI L Ω F t ht ι s hs0 ι s Φ Φ σ₀ σ hs hs hs hs h_step_36334).2 hσ]
  have p := (((hF L Ω F t ht ι s hs0).2.2.2.1 σ hσ.1).2).1 hσ.2.1
  have hz : ∀ y ∈ (aux_sym_1389 Ω s σ).support, aux_sym_1389 Ω s σ y = 1 := fun y hy => by
    have h2 := Finsupp.mem_support_iff.1 hy
    have h3 := aux_sym_1247 y
    have h4 : (0 : ℤ) ≤ _ := p y
    omega
  have e1 : ∑ y ∈ (aux_sym_1389 Ω s σ).support, Finsupp.single y 1 = aux_sym_1389 Ω s σ :=
    (Finset.sum_congr rfl fun y hy => by rw [hz y hy]).trans (Finsupp.sum_single _)
  have h0 : ∀ b : aux_sym_3292 L t, aux_sym_2135 s 1 b.1 σ ≠ 0 := fun b => by
    obtain ⟨c, c1, c2, -⟩ := (((hA L Ω F t ht ι s hs0 b).2 1).2 σ (by simpa using hσ.2.1)).1 hσ.1
    exact c2 ▸ (map_ne_zero _).2 c1
  have hm := aux_lem_4155 k hN ht hs0 hσ.1 hσ.2.1
  have aux_sym_6589 := (AuxNs860.aux_sym_256 h).le h hm fun b => aux_sym_1385 ▸ aux_sym_6850 (pos_iff_ne_zero.2 (h0 b)) (h1 b)
  have step : ∀ n : ℕ, aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_2135 s (n + 1) b.1) (aux_sym_2217 Ω ((n + 1) • aux_sym_6598 Ω s)) ≤
      aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_2135 s n b.1) (aux_sym_2217 Ω (n • aux_sym_6598 Ω s)) + (n + 1) * aux_sym_373 L t s s σ := fun n => by
    have a1 := hV L Ω F t ht ι s hs0 (n + 1) (aux_sym_1389 Ω s σ).support
    rw [e1] at a1
    have hi : ∀ φ, σ * φ ∈ aux_sym_2217 Ω ((n + 1) • aux_sym_6598 Ω s - aux_sym_1389 Ω s σ) ↔ φ ∈ aux_sym_2217 Ω (n • aux_sym_6598 Ω s) := fun φ => by
      rcases eq_or_ne φ 0 with rfl | hφ
      · simp
      rw [hC.aux_sym_3971, hC.aux_sym_3971]
      refine forall_congr' fun x => ?_
      rw [x.aux_iff_lem_967 hφ, x.aux_iff_lem_967 (mul_ne_zero hσ.1 hφ), hC.aux_sym_7194 Ω F x _ _ hσ.1 hφ, succ_nsmul, aux_sym_1389,
        Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, aux_sym_171 hC.fld_2726 hσ.1]
      omega
    have hW : (aux_sym_2217 Ω ((n + 1) • aux_sym_6598 Ω s - aux_sym_1389 Ω s σ)).map (LinearMap.mulLeft Ω σ⁻¹) = aux_sym_2217 Ω (n • aux_sym_6598 Ω s) := by
      ext φ
      refine ⟨?_, fun hφ => ⟨_, (hi φ).2 hφ, by simp [hσ.1]⟩⟩
      rintro ⟨v, aux_sym_6589, rfl⟩
      exact (hi _).1 (by simpa [hσ.1] using aux_sym_6589)
    have hD := k.fld_761.degree L Ω t ht F F F
    have aux_sym_1012 := hD.sub _ _ _ (hN L Ω F t ht ι s hs0 (n + 1)) (aux_le_lem_9854 hC.aux_sym_3971 (sub_le_self _ p))
    have a2 := hD.map_le _ (fun b : aux_sym_3292 L t => aux_sym_2135 s n b.1) (LinearMap.mulLeft Ω σ⁻¹) _
      (fun b => (aux_sym_2135 s 1 b.1 σ)⁻¹) aux_sym_1012 (hW ▸ hN L Ω F t ht ι s hs0 n)
      (fun b => pos_iff_ne_zero.2 (inv_ne_zero (h0 b))) (by simpa only [aux_eq_lem_503] using (hm.aux_sym_191 h).1) fun b v aux_sym_6589 => by
        have := (((hA L Ω F t ht ι s hs0 b).2 n).2 _ (hW ▸ Submodule.mem_map_of_mem aux_sym_6589)).2.2 Φ σ hs hσ
        rw [LinearMap.mulLeft_apply, mul_inv_cancel_left₀ hσ.1] at this
        rw [this, inv_mul_cancel_left₀ (h0 b), LinearMap.mulLeft_apply]
    rw [hW, LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero hσ.1)), inf_bot_eq,
      (k.fld_841 L Ω t ht F _ _ 0 aux_sym_1012).1] at a2
    simp only [aux_eq_lem_503, (hm.aux_sym_191 h).2] at a2
    have a3 := hC.fld_1456 Ω F (n • aux_sym_6598 Ω s) (by rw [← natCast_zsmul, AuxNs84.aux_lem_9692]; positivity)
    rw [← natCast_zsmul (aux_sym_6598 Ω s) n, AuxNs84.aux_lem_9692, natCast_zsmul] at a3
    have aux_sym_6438 : (finrank Ω (aux_sym_2217 Ω (n • aux_sym_6598 Ω s)) : ℝ) ≤ (n + 1) * (aux_sym_6598 Ω s).aux_sym_377 := by
      have : (finrank Ω (aux_sym_2217 Ω (n • aux_sym_6598 Ω s)) : ℤ) ≤ (n + 1) * (aux_sym_6598 Ω s).aux_sym_377 := by linarith
      exact_mod_cast this
    have aux_sym_6135 := mul_le_mul_of_nonneg_right aux_sym_6438 aux_sym_6589
    rw [aux_sym_373, Finsupp.sum, Finset.sum_congr rfl (g := fun y => aux_decl_372 L s t y) fun y hy => by simp [hz y hy]]
    push_cast at a1
    linarith
  generalize aux_sym_373 L t s s σ = r at step
  have key : ∀ n : ℕ, aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_2135 s n b.1) (aux_sym_2217 Ω (n • aux_sym_6598 Ω s)) ≤
      aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_2135 s 0 b.1) (aux_sym_2217 Ω ((0 : ℕ) • aux_sym_6598 Ω s)) + n * (n + 1) / 2 * r := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := step n
      push_cast
      linarith
  generalize aux_sym_2348 (fun b : aux_sym_3292 L t => aux_sym_2135 s 0 b.1) (aux_sym_2217 Ω ((0 : ℕ) • aux_sym_6598 Ω s)) = a at key
  refine ⟨|a| + |r|, fun n => (key n).trans ?_⟩
  have := Nat.cast_nonneg (α := ℝ) n
  nlinarith [le_abs_self a, le_abs_self r, abs_nonneg a, abs_nonneg r]

end aux_sym_5167.AuxNs6225.Inter
