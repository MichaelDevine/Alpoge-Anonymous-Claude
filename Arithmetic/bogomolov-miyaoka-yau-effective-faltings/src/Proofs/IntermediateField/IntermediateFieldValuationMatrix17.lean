import Proofs.IntermediateField.IntermediateFieldValuationMatrix

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.AuxNs1236

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : AuxNs345 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem sum_of_nnreal_lem_10 (hM : GaloisFinrankAlgHomStruct L t) {j : V ≃+ V'} {ν : aux_sym_3292 L t → V → ℝ≥0} {ν' : aux_sym_3292 L t → V' → ℝ≥0}
    {e : Fin r → V} (h_step_50472 : AuxNs6310 N σ j ν ν' e) {b : aux_sym_3292 L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c)
    {H : Matrix (Fin r) (Fin r) Ω} (hH : ∀ i l, H i l ∈ N.1) (h_step_2341 : AuxNs3290 b.1 (ν b) fun i => ∑ l, H i l • e l) :
    AuxNs3290 b.1 (ν' b) fun i => j (∑ l, H i l • e l) := by
  obtain ⟨b', hb'⟩ := hM.move σ b
  obtain ⟨γ, hγ⟩ := hM.conj N b b' fun a ha => by rw [hb' a, hcol a ha]
  intro a
  have hj : ∑ i, a i • j (∑ l, H i l • e l) = j (∑ i, σ.symm (a i) • ∑ l, H i l • e l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_step_50472.aux_sym_1933, AlgEquiv.apply_symm_apply]
  rw [hj, h_step_50472.conj b b' hb', aux_sym_309.aux_sym_288 h_step_50472.aux_sym_1762 hH γ b b' hγ, h_step_2341]
  congr 1
  funext i
  rw [← hγ, hb', AlgEquiv.apply_symm_apply]

theorem alg_hom_mem_lem_29 (N : AuxNs345 L t) (l : L) : algebraMap L Ω l ∈ N.1 :=
  N.1.algebraMap_mem ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩

theorem exp_nnreal_lt_lem (hM : GaloisFinrankAlgHomStruct L t) {b : aux_sym_3292 L t} {w : Ω} (hw : aux_sym_6360 (b.1 w) = b.aux_sym_303 N) :
    0 < b.1 w ∧ b.1 w < 1 ∧ ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-b.aux_sym_303 N) := by
  have hpos := (hM.aux_sym_4795 N b).1
  have h0 : b.1 w ≠ 0 := by
    intro h
    rw [h, aux_sym_3619] at hw
    linarith
  have hp : (0 : ℝ) < b.1 w := by exact_mod_cast pos_iff_ne_zero.mpr h0
  have aux_sym_5417 : Real.log (b.1 w) = -b.aux_sym_303 N := by
    unfold aux_sym_6360 at hw
    linarith
  refine ⟨pos_iff_ne_zero.mpr h0, ?_, ?_⟩
  · have : Real.log (b.1 w) < 0 := by linarith
    exact_mod_cast (Real.log_neg_iff hp).mp this
  · rw [← aux_sym_5417, Real.exp_log hp]

theorem aux_le_lem_902 (hM : GaloisFinrankAlgHomStruct L t) {b : aux_sym_3292 L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) {w : Ω}
    (hw : aux_sym_6360 (b.1 w) = b.aux_sym_303 N) {c : Ω} (hc : c ∈ N.1) (hc1 : b.1 c ≤ 1) : b.1 (σ c - c) ≤ b.1 w := by
  obtain ⟨l, hl⟩ := hM.residue b c hc1
  have h_step_36291 : σ (algebraMap L Ω l) = algebraMap L Ω l := σ.commutes ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩
  have hmN : c - algebraMap L Ω l ∈ N.1 := sub_mem hc (alg_hom_mem_lem_29 N l)
  have hs : σ c - c = σ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, h_step_36291]
    ring
  have key : b.1 (c - algebraMap L Ω l) ≤ b.1 w := by
    by_cases hm0 : c - algebraMap L Ω l = 0
    · rw [hm0, Valuation.map_zero]
      exact zero_le
    obtain ⟨h_step_22472, -, -⟩ := exp_nnreal_lt_lem hM hw
    obtain ⟨hunit, -, h_step_5457⟩ := hM.aux_sym_4795 N b
    obtain ⟨n, hn⟩ := h_step_5457 _ hmN
    have hp : (0 : ℝ) < b.1 (c - algebraMap L Ω l) := by
      exact_mod_cast pos_iff_ne_zero.mpr ((b.1.ne_zero_iff).mpr hm0)
    have hlt : Real.log (b.1 (c - algebraMap L Ω l)) < 0 :=
      Real.log_neg hp (by exact_mod_cast hl)
    have hn1 : (1 : ℝ) ≤ n := by
      have h1 : (0 : ℝ) < n * b.aux_sym_303 N := by
        rw [← hn]
        unfold aux_sym_6360
        linarith
      have h2 : (0 : ℝ) < n := pos_of_mul_pos_left h1 hunit.le
      exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast h2)
    have hle : aux_sym_6360 (b.1 w) ≤ aux_sym_6360 (b.1 (c - algebraMap L Ω l)) := by
      rw [hw, hn]
      nlinarith
    have hle' : Real.log (b.1 (c - algebraMap L Ω l)) ≤ Real.log (b.1 w) := neg_le_neg_iff.mp hle
    exact_mod_cast (Real.log_le_log_iff hp (by exact_mod_cast h_step_22472)).mp hle'
  rw [hs]
  exact (b.1.map_sub _ _).trans (max_le ((hcol _ hmN).trans_le key) key)

end aux_sym_5167.AuxNs6291.Pair.AuxNs1236
