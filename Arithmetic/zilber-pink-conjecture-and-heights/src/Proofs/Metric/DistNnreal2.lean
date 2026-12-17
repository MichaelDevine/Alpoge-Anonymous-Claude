import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegralFilterMem

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_10020

theorem aux_lem_33200 : auxDef_13188 := by
  intro h_step_49001 h_step_19766 h_step_26073 A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := h_step_49001 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.aux_sym_7923 (L.and (L.and hR hR') (h_step_19766 S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.auxDef_6224 P y) (S.aux_sym_283 w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.auxDef_6224 P y') (S.aux_sym_283 w b P E) ≤ e' := h2.2 E hE
  have aux_sym_7719 : 0 ≤ e' := dist_nonneg.trans d2
  have hL := h_step_26073 S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, aux_sym_10627, aux_sym_2022⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.aux_sym_81 P).M.F, |aux_sym_2804 x - aux_sym_2804 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have h_step_42243 : aux_sym_4249.aux_sym_127 ((A.aux_sym_81 P).M.Sub Unit) = 1 := (A.aux_sym_81 P).mass
  have h_step_14260 : |aux_sym_2804 y - aux_sym_1573 S a 0| ≤ e := by
    rw [← A.aux_eq_lem_7953 P y, ← hna]
    exact (key _ _).trans d1
  have h_step_47938 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.aux_sym_283 w u P E).aux_sym_181 = 0 →
      dist (A.auxDef_6224 P x) (S.aux_sym_283 w u P E) ≤ c → |x.aux_sym_181| ≤ c := fun x c u hu hx => by
    have t := aux_sym_6440.dist_le_lem_339 h_step_42243 (A.auxDef_6224 P x) (S.aux_sym_283 w u P E)
    rw [A.aux_eq_lem_3563, hu, sub_zero] at t
    exact t.trans hx
  have h_step_50446 := h_step_47938 y e a aux_sym_10627 d1
  have h_step_35396 := h_step_47938 y' e' b hmb d2
  have aux_sym_10973 : dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') ≤ dist y y' := by
    simpa using (A.aux_lem_20003 P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, h_step_14260, h_step_50446⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.auxDef_6224 P y) (A.auxDef_6224 P y') (S.aux_sym_283 w a P E) (S.aux_sym_283 w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have h_step_36159 := A.aux_le_lem_2150 P y y'
    rw [aux_sym_6440.aux_eq_lem_6867 (show aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 from A.aux_sym_127), ← aux_sym_2022]
    have aux_sym_7635 := aux_le_lem_3977 (A.auxDef_6224 P y) (A.auxDef_6224 P y') (S.aux_sym_283 w b P E)
    have aux_sym_4725 := aux_le_lem_3977 (S.aux_sym_283 w b P E) (A.auxDef_6224 P y) (S.aux_sym_283 w a P E)
    rw [aux_sym_876 (S.aux_sym_283 w b P E) (A.auxDef_6224 P y), aux_sym_876 (S.aux_sym_283 w b P E) (S.aux_sym_283 w a P E), hnb] at aux_sym_4725
    rw [A.aux_eq_lem_7953] at aux_sym_7635
    have hg : 0 ≤ aux_sym_1573 S b 0 := Real.sqrt_nonneg _
    have m1 : aux_sym_2804 y * dist (A.auxDef_6224 P y') (S.aux_sym_283 w b P E) ≤ e' * aux_sym_2804 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (aux_sym_6881 _)
    have aux_sym_1112 : aux_sym_1573 S b 0 * dist (A.auxDef_6224 P y) (S.aux_sym_283 w a P E) ≤ e * aux_sym_1573 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have aux_sym_9946 : e' * aux_sym_2804 y ≤ e' * (aux_sym_1573 S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h_step_14260).2]) aux_sym_7719
    have aux_sym_8200 : |y.aux_sym_181 * y'.aux_sym_181| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul h_step_50446 h_step_35396 (abs_nonneg _) ((abs_nonneg _).trans h_step_50446)
    have aux_sym_7167 := abs_le.1 aux_sym_7635
    have aux_sym_4350 := abs_le.1 aux_sym_4725
    have aux_sym_725 := abs_le.1 aux_sym_8200
    rw [abs_le]
    constructor <;> nlinarith [aux_sym_7167.1, aux_sym_7167.2, aux_sym_4350.1, aux_sym_4350.2, aux_sym_725.1, aux_sym_725.2]
  · have hc : A.auxDef_6224 P y.aux_sym_2728 = (A.auxDef_6224 P y).aux_sym_2728 := by
      rw [show y.aux_sym_2728 = y.aux_sym_366 (-y.aux_sym_181) from rfl, A.aux_eq_lem_16622, ← A.aux_eq_lem_3563 P y]
      rfl
    have hz : (S.aux_sym_283 w a P E).aux_sym_2728 = S.aux_sym_283 w a P E := by
      rw [show (S.aux_sym_283 w a P E).aux_sym_2728 = (S.aux_sym_283 w a P E).aux_sym_366 (-(S.aux_sym_283 w a P E).aux_sym_181) from rfl, aux_sym_10627,
        neg_zero]
      simp
    rw [← A.aux_eq_lem_7953 P y.aux_sym_2728, hc, ← hna, ← hz]
    exact (key _ _).trans ((aux_sym_6440.dist_le_lem_184 h_step_42243 _ _).trans d1)

end aux_sym_5167.aux_sym_10058.AuxNs4887
