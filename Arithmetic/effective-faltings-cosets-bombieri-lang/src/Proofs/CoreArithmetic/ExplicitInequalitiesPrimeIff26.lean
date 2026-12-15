module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCombinatoricsGraphNs1026

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs734

theorem prime_iff_lem_26 (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem core_arithmetic_iff_of_prime_lem_4 {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ IsPrimeLePred120 z (m + i) := by
  rw [prime_iff_lem_26]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem core_arithmetic_iff_of_prime_lem_10 (val_fld_2332 : CoreArithmeticNs3524) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ IsAbsLePred136 m = g) ↔ IsCoreArithmeticLePred280 z g m := by
  have e := core_arithmetic_iff_of_prime_lem_4 H
  have e0 : Squarefree m ↔ IsPrimeLePred120 z m := by simpa using e 0 (Nat.zero_le g)
  rw [val_fld_2332 m g hg, IsCoreArithmeticLePred280, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem ncard_abs_le_lem_4 (P Q B : ℕ → Prop) (N : ℕ) (h : ∀ m, ¬ B m → P m → Q m) :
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

end CoreArithmeticNs734

open CoreArithmeticNs734 in
theorem core_arithmetic_eq_lem_2022 : CoreArithmeticNs734 := by
  intro val_fld_2332 h_eq_hyp_6426 z g N hz hg
  set B : ℕ → Prop := fun m => ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i
  have h1 := ncard_abs_le_lem_4 (fun m => Squarefree m ∧ IsAbsLePred136 m = g) (IsCoreArithmeticLePred280 z g) B N
    fun m hB hP => (core_arithmetic_iff_of_prime_lem_10 val_fld_2332 hg hB).1 hP
  have h2 := ncard_abs_le_lem_4 (IsCoreArithmeticLePred280 z g) (fun m => Squarefree m ∧ IsAbsLePred136 m = g) B N
    fun m hB hP => (core_arithmetic_iff_of_prime_lem_10 val_fld_2332 hg hB).2 hP
  have hB := h_eq_hyp_6426 z g N hz
  have c1 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ IsCoreArithmeticLePred280 z g m}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h1
  have c2 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ IsCoreArithmeticLePred280 z g m}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
