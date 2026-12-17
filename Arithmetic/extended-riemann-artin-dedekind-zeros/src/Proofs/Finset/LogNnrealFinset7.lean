module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Topology.FilterExpLogIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs259

open Classical in
def finsetDef_351 (η : ℝ) (i₀ aux_sym_2565 : ℕ) : Finset ℕ :=
  (Finset.range (i₀ + aux_sym_2565)).filter fun i => expDef_75 η ((i : ℤ) - i₀)

theorem eq_of_log_lem_3 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) {m : ℕ} (hm : 1 ≤ m) (i₀ aux_sym_2565 : ℕ)
    (h_step_22961 : aux_sym_2565 = ⌈Real.log 2 / η⌉₊) (i : ℕ) :
    (auxDef_12788 η m i).aux_sym_3831 h η = aux_sym_142.nnrealFinsetIndicatorDef_2 (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565) (finsetDef_351 η i₀ aux_sym_2565) m i := by
  rw [eq_of_finset_lem_143 hh hη aux_sym_600 i₀ aux_sym_2565]
  congr 1
  funext j k
  by_cases hb : expDef_75 η k
  · have aux_sym_6142 : 0 ≤ k := by
      by_contra hneg
      have hk : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hneg))
      have h_step_20961 : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.mpr h_step_20961
      linarith [hb.1]
    have aux_sym_6640 : k < aux_sym_2565 := by
      have hl := Real.log_le_log (Real.exp_pos _) hb.2
      rw [Real.log_exp] at hl
      have h2 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have h3 : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]; linarith
      have h4 : Real.log 2 / η ≤ (aux_sym_2565 : ℝ) := by
        rw [h_step_22961]; exact Nat.le_ceil _
      have h5 : ((k + 1 : ℤ) : ℝ) < ((aux_sym_2565 : ℤ) : ℝ) := by push_cast; linarith
      have aux_sym_10106 : k + 1 < (aux_sym_2565 : ℤ) := by exact_mod_cast h5
      omega
    have hU : (k + (i₀ : ℤ)).toNat ∈ finsetDef_351 η i₀ aux_sym_2565 := by
      simp only [finsetDef_351, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
      rw [e]; exact hb
    unfold auxDef_12788 nnrealFinsetDef_2
    rw [if_pos hb, if_pos ⟨by omega, by omega, hU⟩]
    exact (nnreal_eq_lem_45 hm i j k).symm
  · unfold auxDef_12788 nnrealFinsetDef_2
    rw [if_neg hb, if_neg]
    rintro ⟨h0, -, hU⟩
    simp only [finsetDef_351, Finset.mem_filter, Finset.mem_range] at hU
    apply hb
    have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
    have h3 := hU.2
    rw [e] at h3
    exact h3

end aux_sym_10207.Base.AuxNs1530
