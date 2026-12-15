import Proofs.MatrixLinear.MatrixLinearNs448FramesMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs448

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : CoreArithmeticNs172 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem sum_eq_lem_2376 (hM : ArtinGaloisStruct332 L t) {j : V ≃+ V'} {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0}
    {e : Fin r → V} (h_step_hyp_57022 : PolynomialRingsNs2126 N σ j ν ν' e) {b : ArtinGaloisDefsNs6 L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c)
    {H : Matrix (Fin r) (Fin r) Ω} (hH : ∀ i l, H i l ∈ N.1) (h_step_hyp_2712 : MatrixLinearNs1310 b.1 (ν b) fun i => ∑ l, H i l • e l) :
    MatrixLinearNs1310 b.1 (ν' b) fun i => j (∑ l, H i l • e l) := by
  obtain ⟨b', hb'⟩ := hM.move σ b
  obtain ⟨γ, hγ⟩ := hM.conj N b b' fun a ha => by rw [hb' a, hcol a ha]
  intro a
  have hj : ∑ i, a i • j (∑ l, H i l • e l) = j (∑ i, σ.symm (a i) • ∑ l, H i l • e l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_step_hyp_57022.mvpoly_poly_eq_lem_416, AlgEquiv.apply_symm_apply]
  rw [hj, h_step_hyp_57022.conj b b' hb', WittSubspaceNs60.matrixDef_10 h_step_hyp_57022.nat_deg_ne_zero_of_coeff_lem hH γ b b' hγ, h_step_hyp_2712]
  congr 1
  funext i
  rw [← hγ, hb', AlgEquiv.apply_symm_apply]

theorem exp_lt_lem_20 (N : CoreArithmeticNs172 L t) (l : L) : algebraMap L Ω l ∈ N.1 :=
  N.1.algebraMap_mem ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩

theorem exp_lt_lem_34 (hM : ArtinGaloisStruct332 L t) {b : ArtinGaloisDefsNs6 L t} {w : Ω} (hw : matrixLinearDef_900 (b.1 w) = b.tensor_liouville_prop_lem_2 N) :
    0 < b.1 w ∧ b.1 w < 1 ∧ ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-b.tensor_liouville_prop_lem_2 N) := by
  have hpos := (hM.deriv_norm_eventually_lem N b).1
  have h0 : b.1 w ≠ 0 := by
    intro h
    rw [h, matrix_linear_eq_zero_lem_502] at hw
    linarith
  have hp : (0 : ℝ) < b.1 w := by exact_mod_cast pos_iff_ne_zero.mpr h0
  have diff_on_diff_exists_lem_8 : Real.log (b.1 w) = -b.tensor_liouville_prop_lem_2 N := by
    unfold matrixLinearDef_900 at hw
    linarith
  refine ⟨pos_iff_ne_zero.mpr h0, ?_, ?_⟩
  · have : Real.log (b.1 w) < 0 := by linarith
    exact_mod_cast (Real.log_neg_iff hp).mp this
  · rw [← diff_on_diff_exists_lem_8, Real.exp_log hp]

theorem artin_galois_le_lem_288 (hM : ArtinGaloisStruct332 L t) {b : ArtinGaloisDefsNs6 L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) {w : Ω}
    (hw : matrixLinearDef_900 (b.1 w) = b.tensor_liouville_prop_lem_2 N) {c : Ω} (hc : c ∈ N.1) (hc1 : b.1 c ≤ 1) : b.1 (σ c - c) ≤ b.1 w := by
  obtain ⟨l, hl⟩ := hM.residue b c hc1
  have h_step_hyp_41104 : σ (algebraMap L Ω l) = algebraMap L Ω l := σ.commutes ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩
  have hmN : c - algebraMap L Ω l ∈ N.1 := sub_mem hc (exp_lt_lem_20 N l)
  have hs : σ c - c = σ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, h_step_hyp_41104]
    ring
  have key : b.1 (c - algebraMap L Ω l) ≤ b.1 w := by
    by_cases hm0 : c - algebraMap L Ω l = 0
    · rw [hm0, Valuation.map_zero]
      exact zero_le
    obtain ⟨h_lt_hyp_888, -, -⟩ := exp_lt_lem_34 hM hw
    obtain ⟨hunit, -, h_step_hyp_6248⟩ := hM.deriv_norm_eventually_lem N b
    obtain ⟨n, hn⟩ := h_step_hyp_6248 _ hmN
    have hp : (0 : ℝ) < b.1 (c - algebraMap L Ω l) := by
      exact_mod_cast pos_iff_ne_zero.mpr ((b.1.ne_zero_iff).mpr hm0)
    have hlt : Real.log (b.1 (c - algebraMap L Ω l)) < 0 :=
      Real.log_neg hp (by exact_mod_cast hl)
    have hn1 : (1 : ℝ) ≤ n := by
      have h1 : (0 : ℝ) < n * b.tensor_liouville_prop_lem_2 N := by
        rw [← hn]
        unfold matrixLinearDef_900
        linarith
      have h2 : (0 : ℝ) < n := pos_of_mul_pos_left h1 hunit.le
      exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast h2)
    have hle : matrixLinearDef_900 (b.1 w) ≤ matrixLinearDef_900 (b.1 (c - algebraMap L Ω l)) := by
      rw [hw, hn]
      nlinarith
    have hle' : Real.log (b.1 (c - algebraMap L Ω l)) ≤ Real.log (b.1 w) := neg_le_neg_iff.mp hle
    exact_mod_cast (Real.log_le_log_iff hp (by exact_mod_cast h_lt_hyp_888)).mp hle'
  rw [hs]
  exact (b.1.map_sub _ _).trans (max_le ((hcol _ hmN).trans_le key) key)

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs448
