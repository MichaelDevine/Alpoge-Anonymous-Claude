module

public import Proofs.Measure.MeasureZmodDistLe37

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs124.DistNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem aux_le_lem_5367 (w : aux_sym_9833.AuxNs1686) {x x' : w.A.M.F} {R R' B B' e e' δ S K ε b : ℝ}
    (hx : w.aux_sym_49 x R B e) (hx' : w.aux_sym_49 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S)
    (hS' : R' + 2 * δ ≤ S) (hK : 0 < K) (ω : AuxNs26)
    (h : ω.AuxNs6603 ε fun P => b ≤ aux_sym_6129 (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x')) (aux_sym_3785 : ε < 1)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - ((aux_sym_2804 x + aux_sym_2804 x') * (2 * (e + e' + 4 * δ) + √(8 * S * K)) +
      (2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ aux_sym_6129 x x' := by
  have he : 0 ≤ e := by obtain ⟨y, -, hy⟩ := hx; exact dist_nonneg.trans hy
  have aux_sym_7719 : 0 ≤ e' := by obtain ⟨y, -, hy⟩ := hx'; exact dist_nonneg.trans hy
  have hn := aux_sym_6881 x
  have hn' := aux_sym_6881 x'
  set A := aux_sym_2804 x ^ 2 + aux_sym_2804 x' ^ 2 with hA
  obtain ⟨P, -, hP⟩ := AuxNs26.AuxNs6603.exists ω h aux_sym_3785
  have h_step_11398 : 2 * b ≤ A := by
    have h1 := le_abs_self (aux_sym_6129 (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x'))
    have h2 := aux_le_lem_2748 (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x')
    rw [aux_sym_279.aux_eq_lem_7953, aux_sym_279.aux_eq_lem_7953] at h2
    nlinarith [sq_nonneg (aux_sym_2804 x - aux_sym_2804 x')]
  set η := min (√(A - 2 * b)) (aux_sym_2804 x + aux_sym_2804 x') with hη
  have h_step_25833 : 0 ≤ η := le_min (Real.sqrt_nonneg _) (by linarith)
  have h_step_1886 : η ^ 2 ≤ A - 2 * b := by
    have h1 : η ≤ √(A - 2 * b) := min_le_left _ _
    have h2 := pow_le_pow_left₀ h_step_25833 h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have h_step_45079 : η ≤ aux_sym_2804 x + aux_sym_2804 x' := min_le_right _ _
  have h_step_23599 : ω.AuxNs6603 ε fun P => dist (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x') ≤ η := by
    refine AuxNs26.AuxNs6603.mono ω h le_rfl ?_
    intro Q _ hQ
    refine le_min ?_ ?_
    · apply Real.le_sqrt_of_sq_le
      rw [dist_lem, aux_sym_279.aux_eq_lem_7953, aux_sym_279.aux_eq_lem_7953]
      linarith
    · have := dist_triangle (w.A.auxDef_6224 Q x) 0 (w.A.auxDef_6224 Q x')
      have e1 : dist (w.A.auxDef_6224 Q x) 0 = aux_sym_2804 x := by
        rw [← aux_sym_279.aux_eq_lem_7953 Q x]; rfl
      have e2 : dist 0 (w.A.auxDef_6224 Q x') = aux_sym_2804 x' := by
        rw [dist_comm, ← aux_sym_279.aux_eq_lem_7953 Q x']; rfl
      linarith
  have hd := w.dist_sqrt_le_lem_4 hx hx' hδ hS hS' hK ω h_step_23599 hε
  set aux_sym_5432 := 2 * (e + e' + 4 * δ) + √(8 * S * K) with h_step_4308
  have h_step_31328 : 0 ≤ aux_sym_5432 := by have := Real.sqrt_nonneg (8 * S * K); linarith
  have aux_sym_6653 := dist_nonneg (x := x) (y := x')
  have hd' : dist x x' ≤ η + aux_sym_5432 := by rw [h_step_4308]; linarith [hd]
  have h_step_28296 : dist x x' ^ 2 ≤ (η + aux_sym_5432) ^ 2 := pow_le_pow_left₀ aux_sym_6653 hd' 2
  have hip : dist x x' ^ 2 = A - 2 * aux_sym_6129 x x' := by rw [dist_lem]
  have h_step_9400 : η * aux_sym_5432 ≤ (aux_sym_2804 x + aux_sym_2804 x') * aux_sym_5432 := mul_le_mul_of_nonneg_right h_step_45079 h_step_31328
  nlinarith

end aux_sym_10207.AuxNs124.DistNs2
