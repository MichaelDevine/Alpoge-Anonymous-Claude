module
public import Proofs.General.Sqrt3

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs1416

theorem prime_iff_lem_8 (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem iff_of_prime_lem_3 {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ primeDef_179 z (m + i) := by
  rw [prime_iff_lem_8]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem iff_of_prime_lem_17 (aux_sym_3898 : AuxNs6030) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ auxDef_9466 m = g) ↔ auxDef_7945 z g m := by
  have e := iff_of_prime_lem_3 H
  have e0 : Squarefree m ↔ primeDef_179 z m := by simpa using e 0 (Nat.zero_le g)
  rw [aux_sym_3898 m g hg, auxDef_7945, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem aux_le_lem_1145 (P Q B : ℕ → Prop) (N : ℕ) (h : ∀ m, ¬ B m → P m → Q m) :
    {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m}.ncard + {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by
  have hsub : {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m} ⊆
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m} ∪ {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m} := by
    rintro m ⟨h1, h2, hP⟩
    by_cases hB : B m
    · exact Or.inr ⟨h1, h2, hB⟩
    · exact Or.inl ⟨h1, h2, h m hB hP⟩
  have hfin : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m} ∪ {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}).Finite :=
    (Set.finite_Iic N).subset fun m hm => hm.elim (fun h => h.2.1) fun h => h.2.1
  exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)

end AuxNs1416

open AuxNs1416 in
theorem aux_lem_2759 : AuxNs1416 := by
  intro aux_sym_3898 h_step_37040 z g N hz hg
  set B : ℕ → Prop := fun m => ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i
  have h1 := aux_le_lem_1145 (fun m => Squarefree m ∧ auxDef_9466 m = g) (auxDef_7945 z g) B N
    fun m hB hP => (iff_of_prime_lem_17 aux_sym_3898 hg hB).1 hP
  have h2 := aux_le_lem_1145 (auxDef_7945 z g) (fun m => Squarefree m ∧ auxDef_9466 m = g) B N
    fun m hB hP => (iff_of_prime_lem_17 aux_sym_3898 hg hB).2 hP
  have hB := h_step_37040 z g N hz
  have c1 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ auxDef_7945 z g m}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h1
  have c2 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ auxDef_7945 z g m}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end aux_sym_5167.AuxNs3164.AuxNs3439
