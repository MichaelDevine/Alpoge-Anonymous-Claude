module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Ideal.IdealRingHomDistLe
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureGaloisNumberFieldEq60

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_10207.AuxNs214.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_977 (w : AuxNs1686 L) {ω : AuxNs26} (hω : w.AuxStruct101 ω) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {x : ∀ P : Nat.Primes, (w.A.res P).M.F} {e δ ν : ℝ} (h : AuxNs5183 w ω y x e δ)
    (hδ : δ ≤ 1 / 2) (hx : ∀ P ∈ ω.S, aux_sym_2804 (x P) ≤ ν) : aux_sym_2804 y ≤ ν + 3 * e + δ := by
  classical
  obtain ⟨g, hg0, aux_sym_1561, h_step_50292⟩ := h
  have hw0 := ω.nonneg
  have he0 : 0 ≤ e :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (hw0 P) (hg0 P)) aux_sym_1561
  set G := ω.S.filter (fun P => dist (w.aux_sym_27 P y) (x P) ≤ g P + δ ∧ 0 < ω.w P) with hG
  have h_step_30533 : 1 / 2 ≤ ∑ P ∈ G, ω.w P := by
    unfold AuxNs26.AuxNs6603 at h_step_50292
    have hsplit := Finset.sum_filter_add_sum_filter_not ω.S
      (fun P => dist (w.aux_sym_27 P y) (x P) ≤ g P + δ) ω.w
    have hG' : ∑ P ∈ ω.S.filter (fun P => dist (w.aux_sym_27 P y) (x P) ≤ g P + δ), ω.w P =
        ∑ P ∈ G, ω.w P := by
      rw [hG, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases h1 : dist (w.aux_sym_27 P y) (x P) ≤ g P + δ
      · by_cases h2 : 0 < ω.w P
        · simp [h1, h2]
        · have h3 : ω.w P = 0 := le_antisymm (not_lt.1 h2) (hw0 P)
          simp [h1, h3]
      · simp [h1]
    have h1 := ω.aux_sym_7409
    have h4 : ∑ P ∈ ω.S.filter (fun P => ¬ dist (w.aux_sym_27 P y) (x P) ≤ g P + δ), ω.w P ≤ δ := by
      convert h_step_50292 using 2
    linarith
  have h_step_42222 : G.Nonempty := Finset.nonempty_of_sum_ne_zero (f := ω.w) (ne_of_gt (by linarith))
  obtain ⟨P, hPG, h_step_39703⟩ := Finset.exists_le_of_sum_le (f := fun P => ω.w P * g P)
    (g := fun P => ω.w P * (2 * e)) h_step_42222 (by
      have hsub : ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hw0 P) (hg0 P)
      have hmul : ∑ P ∈ G, ω.w P * (2 * e) = (∑ P ∈ G, ω.w P) * (2 * e) := Finset.sum_mul _ _ _ |>.symm
      show ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ G, ω.w P * (2 * e)
      rw [hmul]
      nlinarith)
  obtain ⟨h_step_32314, hdist, h_step_22472⟩ : P ∈ ω.S ∧ dist (w.aux_sym_27 P y) (x P) ≤ g P + δ ∧ 0 < ω.w P := by
    have := Finset.mem_filter.1 hPG
    exact ⟨this.1, this.2.1, this.2.2⟩
  have h_step_12339 : g P ≤ 2 * e := le_of_mul_le_mul_left h_step_39703 h_step_22472
  have hSp : P ∈ w.aux_sym_5458 := hω (Finset.mem_coe.2 h_step_32314)
  have h_step_11741 : aux_sym_4249.aux_sym_127 (w.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact w.W.mass
  have h_step_52638 : aux_sym_4249.aux_sym_127 ((w.A.res P).M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact (w.A.res P).mass
  have hyc : aux_sym_2804 y = aux_sym_2804 y.aux_sym_2728 := by
    have h1 := aux_sym_6440.aux_eq_lem_10909 h_step_11741 y
    rw [hy.mean] at h1
    exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 (by rw [h1]; ring)
  have hy1 : aux_sym_2804 y = aux_sym_2804 (w.aux_sym_27 P y).aux_sym_2728 := by
    rw [hyc, w.aux_sym_4429 hSp]
    unfold aux_sym_9833.Field.AuxStruct6.auxDef_6224
    exact (aux_sym_9833.Field.AuxNs281.aux_eq_lem_13495 (w.res (w.auxDef_7721 P hSp)) y).symm
  have h_step_35581 : aux_sym_2804 (w.aux_sym_27 P y) ≤ aux_sym_2804 (x P) + dist (w.aux_sym_27 P y) (x P) := by
    unfold aux_sym_10020.aux_sym_2804
    linarith [dist_triangle (w.aux_sym_27 P y) (x P) 0]
  calc aux_sym_2804 y = aux_sym_2804 (w.aux_sym_27 P y).aux_sym_2728 := hy1
    _ ≤ aux_sym_2804 (w.aux_sym_27 P y) := aux_sym_6440.aux_le_lem_2853 h_step_52638 _
    _ ≤ aux_sym_2804 (x P) + dist (w.aux_sym_27 P y) (x P) := h_step_35581
    _ ≤ ν + (g P + δ) := add_le_add (hx P h_step_32314) hdist
    _ ≤ ν + 3 * e + δ := by linarith

end aux_sym_10207.AuxNs214.AuxNs6437
