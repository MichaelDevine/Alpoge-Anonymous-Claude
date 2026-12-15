import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

open Equiv Equiv.Perm Function Finset Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.ConvexMeasureConeNs2.CombinatoricsGraphBasicNs

section Basic
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

theorem combinatorics_graph_eq_lem_4512 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε w (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).1

theorem combinatorics_graph_eq_lem_3182 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε w (g * h) = derivDef_8 ε w g * derivDef_8 ε (combinatoricsGraphDef_16 ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).2

theorem combinatorics_graph_eq_lem_112 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (w : V) : combinatoricsGraphDef_16 ε w 1 = w := (hW d V ε w).2.1

theorem combinatorics_graph_eq_lem_2404 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (w : V) : derivDef_8 ε w 1 = 1 := (hW d V ε w).2.2.1

theorem combinatorics_graph_eq_lem_5230 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (w : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε w (derivDef_8 ε w g) = combinatoricsGraphDef_16 ε w g := ((hW d V ε w).2.2.2.2 g).2.1

noncomputable def combinatoricsGraphDef_108 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (g : Order.CoreArithmeticNs212 (d + 2)) : Perm V where
  toFun w := combinatoricsGraphDef_16 ε w g
  invFun w := combinatoricsGraphDef_16 ε w g⁻¹
  left_inv w := by
    show combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε w g) g⁻¹ = w
    rw [← combinatorics_graph_eq_lem_4512 hW, mul_inv_cancel, combinatorics_graph_eq_lem_112 hW]
  right_inv w := by
    show combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε w g⁻¹) g = w
    rw [← combinatorics_graph_eq_lem_4512 hW, inv_mul_cancel, combinatorics_graph_eq_lem_112 hW]

theorem combinatorics_graph_mem_lem_200 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (g : Order.CoreArithmeticNs212 (d + 2)) (w : V) :
    combinatoricsGraphDef_108 hW ε g w = combinatoricsGraphDef_16 ε w g := rfl

theorem combinatorics_graph_eq_lem_638 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (g : Order.CoreArithmeticNs212 (d + 2)) (n : ℕ) (w : V) :
    (combinatoricsGraphDef_108 hW ε g ^ n) w = combinatoricsGraphDef_16 ε w (g ^ n) := by
  induction n generalizing w with
  | zero => simp [combinatorics_graph_eq_lem_112 hW]
  | succ n ih => rw [pow_succ, Perm.mul_apply, ih, combinatorics_graph_mem_lem_200, ← combinatorics_graph_eq_lem_4512 hW, ← pow_succ']

theorem combinatorics_graph_eq_lem_698 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (g : Order.CoreArithmeticNs212 (d + 2)) (n : ℕ)
    (w : V) : (combinatoricsGraphDef_108 hW ε g)^[n] w = combinatoricsGraphDef_16 ε w (g ^ n) := by
  rw [Equiv.Perm.iterate_eq_pow, combinatorics_graph_eq_lem_638]

theorem combinatorics_graph_eq_lem_1288 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (g : Order.CoreArithmeticNs212 (d + 2)) (n : ℤ) (w : V) :
    (combinatoricsGraphDef_108 hW ε g ^ n) w = combinatoricsGraphDef_16 ε w (g ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, combinatorics_graph_eq_lem_638]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, Perm.inv_eq_iff_eq, combinatorics_graph_eq_lem_638, ← combinatorics_graph_eq_lem_4512 hW, inv_mul_cancel,
      combinatorics_graph_eq_lem_112 hW]

theorem combinatorics_graph_eq_lem_3408 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (g : Order.CoreArithmeticNs212 (d + 2)) (w : V)
    (h : combinatoricsGraphDef_16 ε w g = w) (n : ℕ) : derivDef_8 ε w (g ^ n) = derivDef_8 ε w g ^ n := by
  induction n with
  | zero => simp [combinatorics_graph_eq_lem_2404 hW]
  | succ n ih =>
    have hd : combinatoricsGraphDef_16 ε w (g ^ n) = w := by
      rw [← combinatorics_graph_eq_lem_638 hW]
      exact Perm.pow_apply_eq_self_of_apply_eq_self h n
    rw [pow_succ, combinatorics_graph_eq_lem_3182 hW, ih, hd, pow_succ]

theorem mono_abs_le_lem_8 : coreArithmeticDef_36 (∅ : Finset (Fin (d + 2))) = 1 := by
  simp [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]

theorem abs_le_of_mono_lem_10 {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    ∀ l : List (Fin (d + 2)), l.Pairwise (· ≤ ·) →
      l.filter (· ∈ ({j | col j < t + 1} : Finset (Fin (d + 2)))) =
        l.filter (· ∈ ({j | col j < t} : Finset (Fin (d + 2)))) ++
          l.filter (· ∈ ({j | col j = t} : Finset (Fin (d + 2)))) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    have IsSumExistsPred28 : ∀ b ∈ l, col a ≤ col b := fun b hb => hcol (hp.1 b hb)
    have ih := ih hp.2
    simp only [List.filter_cons, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Nat.lt_succ_iff] at ih ⊢
    by_cases h1 : col a < t
    · simp [h1, h1.le, Nat.ne_of_lt h1, ih]
    · by_cases h2 : col a = t
      · have hnil : l.filter (fun j => decide (col j < t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have := IsSumExistsPred28 b hb
          simp
          omega
        simp [h2, ih, hnil]
      · have h3 : ¬col a ≤ t := by omega
        simp [h1, h2, h3, ih]

theorem abs_lt_of_mono_lem {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    coreArithmeticDef_36 ({j | col j < t + 1} : Finset (Fin (d + 2))) =
      coreArithmeticDef_36 ({j | col j < t} : Finset (Fin (d + 2))) * coreArithmeticDef_36 ({j | col j = t} : Finset (Fin (d + 2))) := by
  unfold coreArithmeticDef_36
  rw [abs_le_of_mono_lem_10 hcol t _ (List.pairwise_le_finRange _)]
  simp [abs_sum_exists_of_deg_lem]

theorem abs_lt_lem_218 {col : Fin (d + 2) → ℕ} {T : ℕ} (hT : ∀ j, col j < T) :
    coreArithmeticDef_36 ({j | col j < T} : Finset (Fin (d + 2))) = coreArithmeticDef_36 univ := by
  have h : ({j | col j < T} : Finset (Fin (d + 2))) = univ := by
    ext j
    simp [hT j]
  rw [h]

theorem card_le_lem_136 (hW : IsCombinatoricsGraphMemPred) {ε : Fin (d + 2) → Sym2 V} (hr : IsCombinatoricsGraphExistsPred4 ε) (u : V) (n : ℕ)
    (hn : 0 < n) (h : combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 univ ^ n) = u) : Fintype.card V ≤ n := by
  classical
  have hp : IsPeriodicPt (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 univ)) n u := by
    show _ = _
    rw [combinatorics_graph_eq_lem_698]
    exact h
  have hsub : (univ : Finset V) ⊆ (range n).image (fun m => (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 univ))^[m] u) := by
    intro x _
    obtain ⟨m, hm⟩ := hr.2 u x
    rw [mem_image]
    exact ⟨m % n, mem_range.2 (Nat.mod_lt _ hn), by rw [hp.iterate_mod_apply, combinatorics_graph_eq_lem_698, hm]⟩
  rw [← card_univ]
  exact (card_le_card hsub).trans (card_image_le.trans (card_range n).le)

theorem combinatorics_graph_not_lem_68 (hW : IsCombinatoricsGraphMemPred) {ε : Fin (d + 2) → Sym2 V} (hr : IsCombinatoricsGraphExistsPred4 ε) {v : V}
    (core_arithmetic_eq_lem_15176 : ¬Closed2 ε univ v) (w : V) : ¬Closed2 ε univ w := by
  rintro ⟨m, hm, h_step_hyp_28732⟩
  obtain ⟨n, rfl⟩ := hr.2 v w
  set δ : Order.CoreArithmeticNs212 (d + 2) := coreArithmeticDef_36 univ
  set τ := combinatoricsGraphDef_108 hW ε δ
  have hw : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v (δ ^ n)) (δ ^ m) = combinatoricsGraphDef_16 ε v (δ ^ n) := by
    rw [← combinatorics_graph_eq_lem_5230 hW, h_step_hyp_28732, combinatorics_graph_eq_lem_112 hW]
  have hv' : combinatoricsGraphDef_16 ε v (δ ^ m) = v := by
    rw [← combinatorics_graph_eq_lem_638 hW, ← combinatorics_graph_eq_lem_638 hW, ← Perm.mul_apply, ← pow_add, Nat.add_comm m n, pow_add,
      Perm.mul_apply] at hw
    rw [← combinatorics_graph_eq_lem_638 hW]
    exact (τ ^ n).injective hw
  have h1 : derivDef_8 ε v (δ ^ (n + m)) = derivDef_8 ε v (δ ^ n) := by
    rw [pow_add, combinatorics_graph_eq_lem_3182 hW, h_step_hyp_28732, mul_one]
  have h2 : derivDef_8 ε v (δ ^ (n + m)) = derivDef_8 ε v (δ ^ m) * derivDef_8 ε v (δ ^ n) := by
    rw [Nat.add_comm n m, pow_add, combinatorics_graph_eq_lem_3182 hW, hv']
  have h3 : derivDef_8 ε v (δ ^ m) = 1 := mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)
  exact core_arithmetic_eq_lem_15176 ⟨m, hm, h3⟩

theorem core_arithmetic_prop_lem_494 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V)
    (h : Closed2 ε S w) : Closed2 ε S (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S)) := by
  obtain ⟨n, hn, h_step_hyp_28732⟩ := h
  refine ⟨n, hn, ?_⟩
  have hd : combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S ^ n) = w := by rw [← combinatorics_graph_eq_lem_5230 hW, h_step_hyp_28732, combinatorics_graph_eq_lem_112 hW]
  have h1 : derivDef_8 ε w (coreArithmeticDef_36 S ^ (n + 1)) = derivDef_8 ε w (coreArithmeticDef_36 S) := by
    rw [pow_succ, combinatorics_graph_eq_lem_3182 hW, h_step_hyp_28732, hd, one_mul]
  have h2 : derivDef_8 ε w (coreArithmeticDef_36 S ^ (n + 1)) = derivDef_8 ε w (coreArithmeticDef_36 S) * derivDef_8 ε (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S)) (coreArithmeticDef_36 S ^ n) := by
    rw [pow_succ', combinatorics_graph_eq_lem_3182 hW]
  exact mul_left_cancel ((h2.symm.trans h1).trans (mul_one _).symm)

end Basic

end Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.ConvexMeasureConeNs2.CombinatoricsGraphBasicNs
