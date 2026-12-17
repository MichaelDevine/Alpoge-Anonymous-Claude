import Proofs.NumberField.NumberFieldPlaceMatrix51
import Proofs.NumberField.NumberFieldPlaceMatrixEq17
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem aux_ne_zero_lem_434 (hn : 2 ≤ n) {x : Fin (n + 1) → K}
    (hx : finsetSumDef_128 x) (i : Fin (n + 1)) : x i ≠ 0 := by
  have aux_sym_8036 : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simpa using hx {i} (Finset.singleton_nonempty i) aux_sym_8036

omit [NumberField K] in
private theorem ne_zero_of_sum_lem_5 (hn : 2 ≤ n) {x : Fin (n + 1) → K} (hs : ∑ i, x i = 0)
    (hx : finsetSumDef_128 x) (r : Fin (n + 1)) :
    auxDef_12414 n r ⬝ᵥ (fun j : Fin n => x j.succ) ≠ 0 := by
  cases r using Fin.cases with
  | zero =>
    have e : auxDef_12414 (K := K) n 0 ⬝ᵥ (fun j : Fin n => x j.succ) = -x 0 := by
      have h2 := hs
      rw [Fin.sum_univ_succ] at h2
      simp only [auxDef_12414, dotProduct, true_or, ite_true, one_mul]
      linear_combination h2
    rw [e]
    exact neg_ne_zero.mpr (aux_ne_zero_lem_434 hn hx 0)
  | succ k =>
    have e : auxDef_12414 (K := K) n k.succ ⬝ᵥ (fun j : Fin n => x j.succ) = x k.succ := by
      simp [auxDef_12414, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
    rw [e]
    exact aux_ne_zero_lem_434 hn hx _

private theorem aux_lem_30352 :
    expDef_13 (fun r j => ((1 : ℕ) : K) * auxDef_12414 (K := K) n r j)
      (((0 : ℕ) : ℝ) * (1 + aux_sym_2782 (auxDef_12414 (K := K) n))) := by
  intro r j
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Nat.cast_one, one_mul]
  unfold auxDef_12414
  split_ifs
  · exact ⟨isIntegral_one, by simpa using (house_intCast (K := K) 1).le⟩
  · refine ⟨isIntegral_zero, ?_⟩
    have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    rw [h0]
    exact zero_le_one

theorem aux_lem_8481 : auxDef_4958 := by
  intro G C₃ C₇ h_step_39155 hMin hMk h_step_50854 hSP h_step_3341 hSub n d t hn K _ _ hd x hs h_step_48919 hA T h_step_14247 aux_sym_5389 hF
  have hy : (fun j : Fin n => x j.succ) ≠ 0 := fun h =>
    aux_ne_zero_lem_434 hn h_step_48919 (Fin.succ ⟨0, by omega⟩) (congrFun h ⟨0, by omega⟩)
  rcases aux_sym_9455 G C₃ C₇ (fun _ _ _ => 0) h_step_39155 hMin hMk h_step_50854 hSP h_step_3341 hn hd
      (auxDef_12414 n) (fun _ => 1) (fun _ => Nat.one_pos) aux_lem_30352 (fun _ => by simp)
      T h_step_14247 aux_sym_5389 hF hy hA with ⟨r, -, hr⟩ | ⟨U, hU, hyU⟩ | h
  · exact absurd hr (ne_zero_of_sum_lem_5 hn hs h_step_48919 r)
  · exact absurd h_step_48919 (hSub n K U hU x hs hyU)
  · exact h

end aux_sym_4781.AuxNs4098
