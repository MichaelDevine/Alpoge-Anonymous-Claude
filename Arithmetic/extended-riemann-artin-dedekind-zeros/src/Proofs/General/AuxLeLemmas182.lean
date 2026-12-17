module
public import Proofs.Finset.FinsetCardSumEq20
import Proofs.General.AuxEqLemmas47

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs4213

open scoped BigOperators

variable {e al aux_sym_4184 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem aux_le_lem_7703 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) (hi : i < n) :
    1 / 2 ≤ auxDef_6431 e al aux_sym_4184 ω n i ∧ 1 / 2 ≤ auxDef_6884 e al aux_sym_4184 ω n i ∧ auxDef_6884 e al aux_sym_4184 ω n i ≤ auxDef_6431 e al aux_sym_4184 ω n i ∧
      auxDef_6431 e al aux_sym_4184 ω n (i + 1) ≤ auxDef_6884 e al aux_sym_4184 ω n i := by
  have hY : auxDef_6884 e al aux_sym_4184 ω n i = aux_sym_181 e al aux_sym_4184 ω n i := AuxNs6219.aux_eq_lem_10082 h i
  have hXY : auxDef_6884 e al aux_sym_4184 ω n i ≤ auxDef_6431 e al aux_sym_4184 ω n i := by
    rw [hY]
    cases i with
    | zero =>
      simp only [auxDef_6431]
      exact AuxNs6219.aux_le_lem_8169 h
    | succ j =>
      rw [AuxNs6219.aux_lem_29178 h j]
      exact AuxNs6219.aux_le_lem_2985 h j
  have hm := AuxNs6219.aux_le_lem_4466 h i
  refine ⟨by linarith, by rw [hY]; exact hm, hXY, (AuxNs6219.aux_lem_29178 h i).le.trans hY.ge⟩

theorem aux_eq_lem_8896 (h : AuxNs327 e al aux_sym_4184 ω n i₀) : auxDef_6431 e al aux_sym_4184 ω n n = 1 / 2 := by
  have hn := h.fld_2754
  have he := h.aux_sym_1729
  have hn3 : i₀ + 3 ≤ n := by
    have : (0 : ℝ) < 1 / (2 * e) := by positivity
    exact_mod_cast (show ((i₀ + 3 : ℕ) : ℝ) ≤ n by push_cast; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hTm : T e al aux_sym_4184 ω m = 0 := (aux_eq_zero_lem_1415 h).2 m (by omega)
  have h_step_29577 : T e al aux_sym_4184 ω (m + 1) = 0 := (aux_eq_zero_lem_1415 h).2 (m + 1) (by omega)
  rw [AuxNs6219.aux_lem_29178 h m, AuxNs6219.aux_sym_5814 h m, hTm, h_step_29577, AuxNs6219.aux_eq_zero_lem_1160 h h_step_29577, h.aux_sym_954 m (by omega),
    h.aux_sym_954 (m + 1) (by omega)]
  norm_num

theorem aux_eq_lem_10562 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) (hi : i < n) :
    max (auxDef_6431 e al aux_sym_4184 ω n i - aux_sym_5344 e) 0 = aux_sym_3582 e al aux_sym_4184 ω n i ∧ max (auxDef_6884 e al aux_sym_4184 ω n i - aux_sym_5344 e) 0 = aux_sym_9477 e al aux_sym_4184 ω n i := by
  refine ⟨?_, by rw [AuxNs6219.aux_eq_lem_10082 h i]; exact AuxNs6219.aux_eq_lem_9666 h i⟩
  cases i with
  | zero =>
    simp only [auxDef_6431]
    exact AuxNs6219.aux_eq_lem_2446 h
  | succ j => rw [AuxNs6219.aux_lem_29178 h j, AuxNs6219.aux_eq_lem_9666 h j, AuxNs6219.aux_lem_25894 h j]

theorem aux_lem_18731 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) (hi : i < n) : 0 ≤ d e al aux_sym_4184 ω n i ∧ d e al aux_sym_4184 ω n i ≤ 1 := by
  rw [AuxNs6219.aux_eq_lem_131]
  have hk := AuxNs6219.aux_le_lem_2314 h i
  have hT := AuxNs6219.aux_sym_10381 h i
  have hb := (aux_le_lem_2357 h i).1
  have hs := (aux_le_lem_413 h i).1
  unfold aux_sym_358
  constructor <;> linarith

theorem aux_sym_9308 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) (hi : i < n) {r : ℝ} (hr : 0 ≤ r) (hra : min 1 r = al) :
    max (2 * min (d e al aux_sym_4184 ω n i) r - d e al aux_sym_4184 ω n i - 2 * aux_sym_4184) 0 =
      aux_sym_358 e al aux_sym_4184 ω i + aux_sym_768 e al aux_sym_4184 ω i - aux_sym_4699 e ω i := by
  have hd := aux_lem_18731 h i hi
  have aux_sym_2099 : min (d e al aux_sym_4184 ω n i) r = min (d e al aux_sym_4184 ω n i) al := by
    rcases le_total r 1 with h1 | h1
    · congr 1
      rw [← hra, min_eq_right h1]
    · have aux_sym_8854 : al = 1 := by rw [← hra, min_eq_left h1]
      rw [min_eq_left (hd.2.trans  h1)]
      exact (min_eq_left (hd.2.trans aux_sym_8854.ge)).symm
  rw [aux_sym_2099, (AuxNs6219.aux_lem_16506 h i hd.2).1]
  ring

theorem aux_le_lem_414 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) (hi : i < n) (ht : 0 < aux_sym_358 e al aux_sym_4184 ω i) :
    aux_sym_10288 e al aux_sym_4184 ω i = aux_sym_4184 ∧ d e al aux_sym_4184 ω n i ≤ al :=
  (AuxNs6219.aux_lem_16506 h i (aux_lem_18731 h i hi).2).2 ht

end aux_sym_9833.AuxNs4213
