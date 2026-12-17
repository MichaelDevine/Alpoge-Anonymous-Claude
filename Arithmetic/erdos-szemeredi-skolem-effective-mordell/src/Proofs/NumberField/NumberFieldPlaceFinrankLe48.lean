module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace51

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs3460

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private lemma AuxNs4416.aux_sym_9725 (N : AuxNs4416 K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h0 : N.toFun w 0 = 0 := by simpa using N.smul w 0 0
  have h1 : w (-1) = 1 := by rw [← InfinitePlace.norm_embedding_eq]; simp
  have hneg : N.toFun w (-s) = N.toFun w s := by simpa [h1] using N.smul w (-1) s
  have := N.add_le w s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

private lemma place_le_lem {x : K} (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    ∃ w : InfinitePlace K, 1 ≤ w x := by
  by_contra! h
  have h0 : (⟨x, hx⟩ : 𝓞 K) ≠ 0 := fun h ↦ hx0 (congrArg RingOfIntegers.val h)
  let w₀ := Classical.arbitrary (InfinitePlace K)
  exact (h w₀).not_ge (InfinitePlace.one_le_of_lt_one h0 fun z _ ↦ h z)

theorem aux_lem_23416 : submoduleDef_107 := by
  intro hden K _ _ E _ _ _ _ _ N M hM h_step_26873 _
  set b := Module.finBasis K E
  obtain ⟨n, hn, hint⟩ := hden K E M b hM
  choose B hB using fun (a : Fin (finrank K E)) w ↦ N.bounded (b.coord a) w
  set C : ℝ := 1 + ∑ a, ∑ w, |B a w|
  have hC : 0 < C := by positivity
  have h_step_40667 (a w s) : w (b.repr s a) ≤ C * N.toFun w s := by
    have hBC : B a w ≤ C :=
      calc B a w ≤ |B a w| := le_abs_self _
        _ ≤ ∑ w, |B a w| := Finset.single_le_sum (f := fun w ↦ |B a w|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
        _ ≤ ∑ a, ∑ w, |B a w| := Finset.single_le_sum (f := fun a ↦ ∑ w, |B a w|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
        _ ≤ C := by linarith
    simpa using (hB a w s).trans (mul_le_mul_of_nonneg_right hBC (N.aux_sym_9725 w s))
  have aux_sym_8976 (s) (hs : s ∈ M) (hs0 : s ≠ 0) : ∃ w, 1 / (n * C) ≤ N.toFun w s := by
    obtain ⟨a, ha⟩ : ∃ a, b.repr s a ≠ 0 := by
      by_contra! h
      exact hs0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    have aux_sym_1930 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    obtain ⟨w, hw⟩ := place_le_lem (hint s hs a) (mul_ne_zero aux_sym_1930 ha)
    refine ⟨w, ?_⟩
    rw [map_mul, InfinitePlace.map_natCast] at hw
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith [h_step_40667 a w s]
  let h_step_30620 (s : E) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w ↦ N.toFun w s
  set S := h_step_30620 '' {s | s ∈ M ∧ s ≠ 0}
  have hS : S.Nonempty := by
    by_contra h
    have hbot : Submodule.span K (M : Set E) = ⊥ :=
      Submodule.span_eq_bot.2 fun s hs ↦ by
        by_contra hs0
        exact h ⟨_, s, ⟨hs, hs0⟩, rfl⟩
    exact bot_ne_top (hbot.symm.trans h_step_26873)
  have hbdd : ∀ y ∈ S, 1 / (n * C) ≤ y := by
    rintro _ ⟨s, ⟨hs, hs0⟩, rfl⟩
    obtain ⟨w, hw⟩ := aux_sym_8976 s hs hs0
    exact hw.trans (Finset.le_sup' (fun w ↦ N.toFun w s) (Finset.mem_univ w))
  have h_step_53620 : 1 / (n * C) ≤ sInf S := le_csInf hS hbdd
  have aux_sym_10309 : 0 < 1 / ((n : ℝ) * C) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  obtain ⟨_, ⟨f, ⟨hfM, aux_sym_706⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS
    (by linarith : sInf S < 2 * sInf S)
  refine ⟨f, hfM, aux_sym_706, h_step_30620 f, aux_sym_10309.trans_le (hbdd _ ⟨f, ⟨hfM, aux_sym_706⟩, rfl⟩),
    fun w ↦ Finset.le_sup' (fun w ↦ N.toFun w f) (Finset.mem_univ w), fun s hs hs0 ↦ ?_⟩
  have hle : sInf S ≤ h_step_30620 s := csInf_le ⟨_, hbdd⟩ ⟨s, ⟨hs, hs0⟩, rfl⟩
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun w ↦ N.toFun w s
  refine ⟨w, ?_⟩
  have : h_step_30620 s = N.toFun w s := hw
  linarith

end aux_sym_5167.aux_sym_3096.AuxNs3460
