module
public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberField22
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Metric.ZmodDistExpEqZero3
public import Proofs.Prime.PrimeLogNnrealEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs187
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L}

theorem dist_le_lem_150 (sc : AuxStruct286) (hω : w.AuxStruct101 sc.ω) (hc : w.aux_sym_9065 ≤ sc.T) {x y : w.W.M.F} (hx0 : x.aux_sym_181 = 0)
    (hy0 : y.aux_sym_181 = 0) (hx : w.aux_sym_49 x sc.G sc.G (sc.e / sc.T ^ 2)) (hy : w.aux_sym_49 y sc.G sc.G (sc.e / sc.T ^ 2)) :
    w.aux_sym_49 (x ⊞₂ y) (5 * sc.G) (100 * sc.G ^ 5 / sc.e) (sc.e / sc.T) ∧
      sc.ω.AuxNs6603 sc.e fun P => dist (w.aux_sym_27 P (x ⊞₂ y)) (w.aux_sym_27 P x ⊞₂ w.aux_sym_27 P y) ≤ 2 * sc.e := by
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he := sc.aux_sym_1729
  have h_step_41466 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one h_step_41466]; linarith)
  have hG : 100 ≤ sc.G := hT.trans h_step_41943
  have h_step_41509 : 0 < sc.G := by linarith
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have aux_sym_4071 : w.aux_sym_9065 ≤ sc.G := hc.trans h_step_41943
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith
  set e₀ := sc.e / sc.T ^ 2 with h_step_43766
  set S : ℝ := 2 * (sc.G + 2) with h_step_38171
  have he₀ : 0 < e₀ := by positivity
  have aux_sym_10464 : 10000 ≤ sc.T ^ 2 := by nlinarith
  have h_step_14258 : e₀ ≤ 1 := by rw [h_step_43766, div_le_one (by positivity)]; linarith
  have hS0 : 0 < S := by rw [h_step_38171]; positivity
  have h_step_6083 : 2 * S ≤ 5 * sc.G := by rw [h_step_38171]; linarith
  have aux_sym_6639 : S ≤ 3 * sc.G := by rw [h_step_38171]; linarith
  have aux_sym_1386 : 1 ≤ 2 * S / e₀ := by rw [le_div_iff₀ he₀]; nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg aux_sym_1386
  have aux_sym_5417 : Real.log (2 * S / e₀) ≤ 5 * sc.G ^ 3 / sc.e := by
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos aux_sym_1386)
    have h2 : 2 * S / e₀ = 2 * S * sc.T ^ 2 / sc.e := by rw [h_step_43766, div_div_eq_mul_div]
    have h_step_23329 : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ h_step_41466.le h_step_41943 2
    have h3 : 2 * S * sc.T ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc 2 * S * sc.T ^ 2 ≤ (5 * sc.G) * sc.G ^ 2 :=
            mul_le_mul h_step_6083 h_step_23329 (by positivity) (by positivity)
        _ = 5 * sc.G ^ 3 := by ring
    have h4 : 2 * S * sc.T ^ 2 / sc.e ≤ 5 * sc.G ^ 3 / sc.e := div_le_div_of_nonneg_right h3 he.le
    linarith
  set H : ℝ := 2 * sc.G + w.aux_sym_9065 * 2 * S * Real.log (2 * S / e₀) with h_step_41540
  have h_step_8519 : 0 ≤ H := by rw [h_step_41540]; positivity
  have hH : H ≤ 27 * sc.G ^ 5 / sc.e := by
    have aux_sym_6163 : sc.G ≤ sc.G ^ 5 / sc.e := by
      rw [le_div_iff₀ he]
      have : sc.G ≤ sc.G ^ 5 := by
        calc sc.G = sc.G ^ 1 := (pow_one _).symm
          _ ≤ sc.G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have hm : w.aux_sym_9065 * 2 * S ≤ sc.G * (5 * sc.G) := by
      calc w.aux_sym_9065 * 2 * S = w.aux_sym_9065 * (2 * S) := by ring
        _ ≤ sc.G * (5 * sc.G) := mul_le_mul aux_sym_4071       h_step_6083 (by positivity) h_step_41509.le
    have hb : w.aux_sym_9065 * 2 * S * Real.log (2 * S / e₀) ≤ sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) :=
      mul_le_mul hm aux_sym_5417 h_step_46413 (by positivity)
    have hb' : sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) = 25 * (sc.G ^ 5 / sc.e) := by ring
    have : 27 * sc.G ^ 5 / sc.e = 27 * (sc.G ^ 5 / sc.e) := by ring
    rw [h_step_41540]; linarith
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.fld_1990
    have hy : 100 ≤ sc.G / sc.e := hG.trans (le_div_self h_step_41509.le he he1)
    have hnum : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) ≤
        sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) := by
      have aux_sym_7472 : 8 * S * (2 : ℝ) ^ 3 * H ≤ 8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e) := by
        have : 8 * S * (2 : ℝ) ^ 3 * H = 8 * S * 8 * H := by norm_num
        rw [this]
        have h_step_21241 : 8 * S * 8 ≤ 8 * (3 * sc.G) * 8 := by linarith
        exact mul_le_mul h_step_21241 hH h_step_8519 (by positivity)
      exact mul_le_mul (hdc.trans aux_sym_4071) aux_sym_7472 (by positivity) h_step_41509.le
    have heq : sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 =
        5184 * (sc.G ^ 7 / sc.e ^ 4) := by ring
    have h7 : sc.G ^ 7 / sc.e ^ 4 ≤ (sc.G / sc.e) ^ 7 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one he.le he1 (by norm_num))
    have h_step_41701 : 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 20 := by
      have hy0 : 0 ≤ sc.G / sc.e := by linarith
      have h13 : (5184 : ℝ) ≤ (sc.G / sc.e) ^ 13 := by
        calc (5184 : ℝ) ≤ 100 ^ 13 := by norm_num
          _ ≤ (sc.G / sc.e) ^ 13 := pow_le_pow_left₀ (by norm_num) hy 13
      calc 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 13 * (sc.G / sc.e) ^ 7 :=
            mul_le_mul_of_nonneg_right h13 (pow_nonneg hy0 7)
        _ = (sc.G / sc.e) ^ 20 := by ring
    calc (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3
        ≤ sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 5184 * (sc.G ^ 7 / sc.e ^ 4) := heq
      _ ≤ 5184 * (sc.G / sc.e) ^ 7 := by linarith
      _ ≤ _ := h_step_41701
  have hsum := w.dist_log_le_of_nnreal_lem_2 (ι := Fin 2) Finset.univ (N := 2) (by simp) (by norm_num) ![x, y]
    (fun _ => 1) sc.ω hω (R₀ := sc.G) (B₀ := sc.G) (e₀ := e₀) (e₁ := sc.e) (S := S)
    (fun i _ => by fin_cases i <;> simpa) (fun i _ => by fin_cases i <;> simpa)
    (fun _ _ => le_rfl) (by linarith) h_step_41509.le he₀ h_step_14258 he (by rw [h_step_38171]; push_cast; ring)
    (by push_cast; exact hΛ)
  have aux_sym_903 : (aux_sym_4518 Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • (![x, y] : Fin 2 → w.W.M.F) i) = x ⊞₂ y := by
    rw [aux_sym_9833.finset_eq_lem_139]; simp
  have h_step_52869 : ∀ P, (aux_sym_4518 Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • w.aux_sym_27 P ((![x, y] : Fin 2 → w.W.M.F) i)) =
      w.aux_sym_27 P x ⊞₂ w.aux_sym_27 P y := fun P => by rw [aux_sym_9833.finset_eq_lem_139]; simp
  obtain ⟨h1, h2⟩ := hsum
  push_cast at h1 h2
  have h_step_34188 : 40 / sc.T ≤ 1 := by rw [div_le_one h_step_41466]; linarith
  have hE : 40 * e₀ ≤ sc.e / sc.T := by
    rw [h_step_43766, show 40 * (sc.e / sc.T ^ 2) = sc.e / sc.T * (40 / sc.T) by ring]
    exact mul_le_of_le_one_right (by positivity) h_step_34188
  have h_step_42058 : 40 * e₀ ≤ sc.e := hE.trans (div_le_self he.le (by linarith))
  have h_step_47210 := hH
  rw [h_step_41540] at h_step_47210
  have hfin : 27 * sc.G ^ 5 / sc.e ≤ 100 * sc.G ^ 5 / sc.e :=
    div_le_div_of_nonneg_right (by nlinarith [pow_pos h_step_41509 5]) he.le
  refine ⟨?_, ?_⟩
  · rw [aux_sym_903] at h1
    exact aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.mono w h1 (by linarith) (by linarith) (by linarith)
  · refine AuxNs26.AuxNs6603.mono sc.ω h2 le_rfl fun P _ hP => ?_
    rw [aux_sym_903, h_step_52869] at hP
    linarith
end aux_sym_10207.AuxNs205.MeasureGaloisNs187
