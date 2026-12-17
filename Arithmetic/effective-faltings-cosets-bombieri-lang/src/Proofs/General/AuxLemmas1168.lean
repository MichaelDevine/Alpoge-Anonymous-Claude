module
public import Proofs.Prime.PrimeProd
public import Proofs.General.AuxLeLemmas117

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_5167.AuxNs3164.AuxNs4384 in
theorem aux_lem_17090 : auxDef_12844 := by
  intro c hT k hk N t ht
  have aux_sym_3163 : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  have hB : 0 ≤ (auxDef_2569 k : ℝ) / (t : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) aux_sym_3163.le
  have hstart : 1 ≤ auxDef_6470 c k := by simp [auxDef_6470]
  have key := aux_le_lem_3847
    (fun m => Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i))
    ((auxDef_2569 k : ℝ) / (t : ℝ) ^ k) hB (auxDef_6470 c k) hstart (fun x hx => by
      calc _ ≤ (auxDef_2569 k : ℝ) * x / (t : ℝ) ^ k := hT k hk x t hx ht
        _ = (auxDef_2569 k : ℝ) / (t : ℝ) ^ k * x := by ring) N
  calc _ ≤ 2 * ((auxDef_2569 k : ℝ) / (t : ℝ) ^ k) * N := key
    _ = 2 * (auxDef_2569 k : ℝ) * N / (t : ℝ) ^ k := by ring

end aux_sym_5167.AuxNs3164.AuxNs3439
