module
public import Proofs.ZMod.ZmodCard
public import Proofs.ZMod.ZmodFinsetSum

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem zmod_sum_le_lem_5 (n k m : ℕ) [NeZero m] (hk : k ≤ n) (a c : ℤ) (ℓ H : ℕ → aux_sym_1797 → ℤ) (ε : ℕ → ℝ)
    {w : ℝ} (hw : 0 ≤ w)
    (hY : ∀ j < n + 1, ∃ (Q : ℕ) (_ : NeZero Q) (Y : aux_sym_1797 → ZMod Q), AuxNs2909 Y ∧ ℓ j = aux_sym_1850 Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n + 1, Indep (ℓ j) (auxDef_10455 (n + 1) ℓ (j + 1)))
    (aux_sym_8976 : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n →
      aux_sym_297 (fun ω => H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) ≤ w) :
    ∃ E : aux_sym_1797 → (Fin (n + 1) → ZMod m), AuxNs2909 E ∧
      aux_sym_297 (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ aux_sym_4713 m (H j) ω) ≤
        ∑ j : Fin (n + 1), ε j + n * w := by
  obtain ⟨G, h_step_38913, h_step_23409⟩ := zmod_le_lem_23 (n + 1) m ℓ ε hY hI
  refine ⟨fun ω => aux_sym_9805 n k m a c (G ω), of_zmod_lem_178 h_step_38913, ?_⟩
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ aux_sym_9805 n k m a c (G ω) j ≠ aux_sym_4713 m (H j) ω) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ aux_sym_4713 m (ℓ j) ω) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) := by
    intro ω ⟨j, hjk, aux_sym_8036⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply aux_sym_8036
    have hjl := j.isLt
    by_cases hjn : (j : ℕ) = n
    · have aux_sym_11025 : k < n := by omega
      have hH : H j = ℓ j := by   rw [hjn]; exact htop aux_sym_11025
      simp only [aux_sym_9805]
      rw [if_pos (Or.inr hjn),    h1 j (Finset.mem_univ _), hH]
    · by_cases h_step_10954 : (j : ℕ) < k
      · simp only [aux_sym_9805]
        rw [if_pos (Or.inl (by omega)), h1 j (Finset.mem_univ _), aux_sym_8976 j h_step_10954]
      · have hkj : k < j := by omega
        have h_step_54661 : (j : ℕ) < n := by omega
        simp only [aux_sym_9805]
        rw [if_neg (by omega)]
        refine zmod_eq_lem_219          (G ω) (fun i => ℓ i ω) (fun i => H i ω) ?_ ?_ ?_ hkj h_step_54661
        · rw [h1 (Fin.last n) (Finset.mem_univ _)]
          simp only [aux_sym_4713, Fin.val_last]
          rw [htop (by omega)]
        · intro i hi hki
          rw [h1 ⟨i, by omega⟩ (Finset.mem_univ _)]
          rfl
        · intro i hki aux_sym_7472
          exact h2 i (Finset.mem_Ioo.mpr ⟨hki, aux_sym_7472⟩)
  calc aux_sym_297 (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ aux_sym_9805 n k m a c (G ω) j ≠ aux_sym_4713 m (H j) ω)
      ≤ aux_sym_297 (fun ω => (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ aux_sym_4713 m (ℓ j) ω) ∨
          (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω))) :=
        AuxNs325.aux_le_lem_3747 hsub
    _ ≤ aux_sym_297 (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ aux_sym_4713 m (ℓ j) ω) +
          aux_sym_297 (fun ω => ∃ j ∈ Finset.Ioo k n,
            H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) :=
        AuxNs325.aux_le_lem_2945 fun ω h1 h2 h => h.elim h1 h2
    _ ≤ ∑ j : Fin (n + 1), ε j + ∑ j ∈ Finset.Ioo k n, w :=
        add_le_add (le_trans (sum_le_lem_174 _ _) (Finset.sum_le_sum fun j _ => h_step_23409 j))
          (le_trans (sum_le_lem_174 _ _) (Finset.sum_le_sum fun j hj =>
            hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2))
    _ ≤ ∑ j : Fin (n + 1), ε j + n * w := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
        gcongr
        exact_mod_cast (by omega : n - k - 1 ≤ n)

end aux_sym_9833
