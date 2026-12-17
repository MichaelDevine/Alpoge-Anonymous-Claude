module
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistLogLe15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.MeasureDistNs5

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ]

theorem dist_sum_le_of_finset_lem_10 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem log_lem_34 {S S₁ δ : ℝ} (hS : 100 ≤ S) (hS₁ : 10 ^ 9 ≤ S₁) (h_step_36512 : S₁ ≤ S) (hδ : 1 / S₁ ≤ δ)
    (hδ₁ : δ ≤ 1) (ω : AuxNs26) (hΛ : S ^ 140 ≤ ω.Λ) {N : ℕ} (hN : 1 ≤ N) {y : AuxStruct302 w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : AuxNs243 y R D o) :
    AuxNs243 (AuxStruct302.aux_decl_151 fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_45509 : (0 : ℝ) < S₁ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_6035 : 0 ≤ δ := le_trans (by positivity) hδ
  have aux_sym_5417 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  intro X hX
  have h_step_33693 : ∀ i : Fin N, AuxNs2909 fun o => X o i := fun i =>
    ((aux_iff_lem_1763 (E := fun i o => X o i)).1 hX).1 i
  have h' : ∀ i : Fin N, ∃ v, IsRat w.d v R D ∧ dist v (y.Y fun o => X o i) ≤ o := fun i => h _ (h_step_33693 i)
  choose u hu hdu using h'
  have h_step_12408 : 0 ≤ R := (hu ⟨0, by omega⟩).range.aux_le_lem_111 (aux_eq_lem_4943 w.A)
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) ≤ S := by
    rw [Finset.card_univ, Fintype.card_fin]; nlinarith
  have hRS : R ≤ S := by nlinarith
  have h_step_48966 : D ≤ S := by
    have aux_sym_10106 : 0 ≤ (N : ℝ) * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have h_step_21803 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_step_45509 h_step_36512) hδ
  have h_step_46660 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, aux_sym_6589, h_step_37899, -⟩ := dist_log_le_of_finset_lem w.aux_sym_8186 ω hS h_step_21803 hδ₁ Finset.univ hcard (u := u)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_step_48966) h_step_46660
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at aux_sym_6589 h_step_37899
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have h_step_42370 : (N : ℝ) * R + 1 ≤ S₁ := by nlinarith
  have h_step_43670 : 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 h_step_42370 (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨v, aux_sym_6589.mono ?_ ?_, ?_⟩
  · nlinarith
  · have := mul_le_mul_of_nonneg_left h_step_43670 (mul_nonneg (by positivity : (0 : ℝ) ≤ N) aux_sym_5417)
    nlinarith
  · have hsum : dist (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * o := by
      refine (dist_sum_le_of_finset_lem_10 _ _ _).trans ?_
      calc ∑ i : Fin N, dist (u i) (y.Y fun o => X o i) ≤ ∑ _i : Fin N, o :=
            Finset.sum_le_sum fun i _ => hdu i
        _ = N * o := by simp
    have h_step_35581 := dist_triangle v (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun i : Fin N => y.Y fun o => X o i)
    show dist v (aux_sym_4518 Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * (o + δ)
    nlinarith

end aux_sym_10207.AuxNs207.MeasureDistNs5
