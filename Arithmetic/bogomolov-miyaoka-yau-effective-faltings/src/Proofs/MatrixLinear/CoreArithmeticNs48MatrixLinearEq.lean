import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open Module CoreArithmeticNs3662 Filter

namespace MatrixLinearNs572

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem matrix_linear_eq_lem_824 (hL : LinearRecurrenceNs64) [MatrixLinearNs232 k K] (X : Frame k K) {f : K}
    (hf : X.D f = 0) : ∃ c : k, f = algebraMap k K c := by
  by_contra h
  obtain ⟨D', hD'⟩ := hL.val_fld_2444 k K f fun c hc => h ⟨c, hc⟩
  have h1 := congrArg (fun E : Derivation k K K => E X.x) (hL.val_fld_2134 k K D' X.D f hD')
  simp only [X.hD, hf, zero_smul, Derivation.zero_apply] at h1
  exact one_ne_zero h1

theorem matrix_linear_eq_lem_7950 (hL : LinearRecurrenceNs64) [MatrixLinearNs232 k K] : Nonempty (Frame k K) := by
  obtain ⟨x, hx, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := k) (F := K)
  obtain ⟨D, hD⟩ := hL.val_fld_2444 k K x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem matrix_linear_eq_of_lin_indep_lem_24 (hL : LinearRecurrenceNs64) [MatrixLinearNs232 k K] (X : Frame k K) {n : ℕ} {f : Fin (n + 1) → K}
    (hf : LinearIndependent k f) : LinearIndependent k fun j : Fin n => X.D (f j.succ / f 0) := by
  have core_arithmetic_eq_zero_lem_46 := hf.ne_zero 0
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hD : X.D (∑ j, c j • (f j.succ / f 0)) = 0 := by simpa [map_sum, map_smul] using hc
  obtain ⟨c0, hc0⟩ := matrix_linear_eq_lem_824 hL X hD
  have hsum : ∑ j, c j • f j.succ = algebraMap k K c0 * f 0 := by
    rw [← hc0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, div_mul_cancel₀ _ core_arithmetic_eq_zero_lem_46]
  have h_step_hyp_57016 : ∑ j, (Fin.cons (-c0) c : Fin (n + 1) → k) j • f j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hsum, neg_smul, Algebra.smul_def]
    ring
  intro j
  simpa using Fintype.linearIndependent_iff.mp hf _ h_step_hyp_57016 j.succ

theorem lin_indep_prop_lem_36 (D : Derivation k K K) {n : ℕ} (w : Fin (n + 1) → K) (hw0 : w 0 ≠ 0)
    (hg : LinearIndependent k fun j : Fin n => D (w j.succ / w 0)) : LinearIndependent k w := by
  rw [Fintype.linearIndependent_iff] at hg ⊢
  intro a ha
  rw [Fin.sum_univ_succ] at ha
  have h1 : a 0 • (1 : K) + ∑ j : Fin n, a j.succ • (w j.succ / w 0) = 0 := by
    have h2 := congrArg (· / w 0) ha
    simp only [zero_div, add_div, Finset.sum_div, smul_div_assoc, div_self hw0] at h2
    exact h2
  have h3 := congrArg D h1
  simp only [map_add, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero, zero_add, map_sum,
    map_zero] at h3
  have hs := hg _ h3
  have h0 : a 0 = 0 := by
    simp only [hs, zero_smul, Finset.sum_const_zero, add_zero] at ha
    exact (smul_eq_zero.mp ha).resolve_right hw0
  intro j
  exact Fin.cases h0 hs j

end MatrixLinearNs572

theorem matrix_linear_eq_lem_1592 : IsArtinGaloisEqPred1876 := by
  intro hL h_step_hyp_12012 h_step_hyp_39358
  unfold Indep IsMatrixLinearPropPred12
  intro I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_step_hyp_59918 r
  obtain ⟨X₀⟩ := MatrixLinearNs572.matrix_linear_eq_lem_7950 hL (k := k₀) (K := F₀)
  obtain ⟨X, hX⟩ := h_step_hyp_39358 I U k₀ F₀ k F φ Φ h_step_hyp_59918 X₀
  induction r with
  | zero => intro f _; exact .of_forall fun i => linearIndependent_empty_type
  | succ n ih =>
    intro f hf
    have core_arithmetic_eq_zero_lem_46 := hf.ne_zero 0
    filter_upwards [ih _ (MatrixLinearNs572.matrix_linear_eq_of_lin_indep_lem_24 hL X₀ hf), hX, h_step_hyp_59918.hom.matrix_linear_ne_zero_lem_18 core_arithmetic_eq_zero_lem_46,
      eventually_all.mpr fun j : Fin n => h_step_hyp_59918.hom.core_arithmetic_eq_lem_300 (f j.succ) (f 0),
      eventually_all.mpr fun j : Fin n =>
        h_step_hyp_12012 I U k₀ F₀ k F φ Φ h_step_hyp_59918 X₀ (fun i => (X i).D) (f j.succ / f 0)] with i h1 h2 h3 h4 h5
    refine MatrixLinearNs572.lin_indep_prop_lem_36 (X i).D _ h3 ?_
    convert h1 using 1
    funext j
    rw [← h4 j, h5 j, ← h2, (X i).hD, mul_one]

end Arithmetic2.Parshin.CoreArithmeticNs48
