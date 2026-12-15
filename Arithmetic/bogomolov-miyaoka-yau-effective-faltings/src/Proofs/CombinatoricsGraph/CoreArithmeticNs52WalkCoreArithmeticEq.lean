import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs578CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs372CoreArithmeticEq

open Equiv Equiv.Perm Function

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open _root_.Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CombinatoricsGraphNs578
  Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CoreArithmeticNs372

section Walk
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem core_arithmetic_eq_lem_20422 (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) : combinatoricsGraphDef_16 ε v (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem convex_measure_eq_of_diff_lem (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε v (g * h) = derivDef_8 ε v g * derivDef_8 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem core_arithmetic_eq_lem_11000 (v : V) : combinatoricsGraphDef_16 ε v 1 = v := (hW d V ε v).2.1

private theorem core_arithmetic_eq_lem_6592 (v : V) : derivDef_8 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem core_arithmetic_mem_lem_1068 (v : V) (i : Fin (d + 2)) : combinatoricsGraphDef_16 ε v (gen i) = matrix_lt_lem (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem core_arithmetic_mem_lem_1078 (v : V) (i : Fin (d + 2)) : derivDef_8 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private noncomputable def combinatoricsGraphDef_108 (g : Order.CoreArithmeticNs212 (d + 2)) : Perm V where
  toFun v := combinatoricsGraphDef_16 ε v g
  invFun v := combinatoricsGraphDef_16 ε v g⁻¹
  left_inv v := by
    change combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g) g⁻¹ = v
    rw [← core_arithmetic_eq_lem_20422 hW, mul_inv_cancel, core_arithmetic_eq_lem_11000 hW]
  right_inv v := by
    change combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g⁻¹) g = v
    rw [← core_arithmetic_eq_lem_20422 hW, inv_mul_cancel, core_arithmetic_eq_lem_11000 hW]

private theorem combinatorics_graph_mem_lem_200 (g : Order.CoreArithmeticNs212 (d + 2)) (v : V) : combinatoricsGraphDef_108 hW ε g v = combinatoricsGraphDef_16 ε v g := rfl

private theorem combinatorics_graph_mem_lem_188 (S : Finset (Fin (d + 2))) (ρ : V → Order.CoreArithmeticNs212 (d + 2))
    (hρ : ∀ i ∈ S, ∀ v, derivDef_8 ε v (gen i) = (ρ v)⁻¹ * ρ (combinatoricsGraphDef_16 ε v (gen i))) :
    ∀ g ∈ core_arithmetic_prop_lem_12 S, ∀ v, derivDef_8 ε v g = (ρ v)⁻¹ * ρ (combinatoricsGraphDef_16 ε v g) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hρ i hi
  | one => intro v; rw [core_arithmetic_eq_lem_6592 hW, core_arithmetic_eq_lem_11000 hW, inv_mul_cancel]
  | mul x y _ _ hx hy => intro v; rw [convex_measure_eq_of_diff_lem hW, core_arithmetic_eq_lem_20422 hW, hx, hy]; group
  | inv x _ hx =>
    intro v
    have h1 : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v x⁻¹) x = v := by rw [← core_arithmetic_eq_lem_20422 hW, inv_mul_cancel, core_arithmetic_eq_lem_11000 hW]
    have h2 := convex_measure_eq_of_diff_lem hW ε v x⁻¹ x
    rw [inv_mul_cancel, core_arithmetic_eq_lem_6592 hW, hx, h1] at h2
    rw [eq_inv_of_mul_eq_one_left h2.symm]
    group

end Walk

private theorem core_arithmetic_eq_lem_5416 {n : ℕ} (i : Fin n) : (gen i : Order.CoreArithmeticNs212 n) * gen i = 1 :=
  PresentedGroup.one_of_mem (x := FreeGroup.of i * FreeGroup.of i) ⟨i, rfl⟩

private theorem core_arithmetic_eq_lem_11158 {n : ℕ} (i : Fin n) : (gen i : Order.CoreArithmeticNs212 n)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (core_arithmetic_eq_lem_5416 i)

private theorem combinatorics_graph_mem_lem_162 {V : Type} [DecidableEq V] (x y : V) : matrix_lt_lem s(x, y) = swap x y := rfl

private theorem combinatorics_graph_mem_lem_352 {n : ℕ} (S : Finset (Fin n)) : coreArithmeticDef_36 S ∈ core_arithmetic_prop_lem_12 S := by
  unfold coreArithmeticDef_36 abs_sum_exists_of_deg_lem core_arithmetic_prop_lem_12
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

private theorem linear_recurrence_eq_lem_316 {n : ℕ} : coreArithmeticDef_36 (∅ : Finset (Fin n)) = 1 := by
  simp [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]

private theorem combinatorics_graph_eq_lem_4584 {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (h : ∀ x ∈ S, x < a) :
    coreArithmeticDef_36 (insert a S) = coreArithmeticDef_36 S * gen a := by
  have hs : ∀ P : Finset (Fin n), ((List.finRange n).filter (· ∈ P)).Pairwise (· < ·) :=
    fun P => (List.pairwise_lt_finRange n).filter _
  have hl : (List.finRange n).filter (· ∈ insert a S) = (List.finRange n).filter (· ∈ S) ++ [a] := by
    symm
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))
      ?_ (hs _) ?_
    · rw [List.pairwise_append]
      refine ⟨hs S, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
      simp only [List.mem_singleton] at hy
      exact hy ▸ h x hx
    · rw [List.perm_ext_iff_of_nodup _ ((hs _).imp ne_of_lt)]
      · intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
          List.mem_append, List.mem_singleton]
        tauto
      · refine List.Pairwise.imp ne_of_lt ?_
        rw [List.pairwise_append]
        refine ⟨hs S, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
        simp only [List.mem_singleton] at hy
        exact hy ▸ h x hx
  simp only [coreArithmeticDef_36, hl, abs_sum_exists_of_deg_lem, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

section Induction
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V)

private def CoreArithmeticNs3170 (S : Finset (Fin (d + 2))) : Prop :=
  (∃ ρ : V → Order.CoreArithmeticNs212 (d + 2), ∀ i ∈ S, ∀ v, derivDef_8 ε v (gen i) = (ρ v)⁻¹ * ρ (combinatoricsGraphDef_16 ε v (gen i))) ∧
    ∀ i ∈ S, ∀ v, (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)).SameCycle v (combinatoricsGraphDef_16 ε v (gen i))

private theorem combinatorics_graph_lt_lem_770 (S : Finset (Fin (d + 2))) : cardDef_74 ε S = cardDef_96 (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) := by
  unfold cardDef_74
  exact card_eq_lem_296 (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S))

private theorem combinatorics_graph_eq_lem_4560 (a : Fin (d + 2)) (S : Finset (Fin (d + 2))) (h : ∀ x ∈ S, x < a) (x y : V)
    (hxy : ε a = s(x, y)) : combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 (insert a S)) = swap x y * combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S) := by
  ext v
  rw [Perm.mul_apply, combinatorics_graph_mem_lem_200, combinatorics_graph_mem_lem_200, combinatorics_graph_eq_lem_4584 a S h, core_arithmetic_eq_lem_20422 hW, core_arithmetic_mem_lem_1068 hW, hxy,
    combinatorics_graph_mem_lem_162]

private theorem combinatorics_graph_eq_lem_2932 (S : Finset (Fin (d + 2))) (hG : CoreArithmeticNs3170 hW ε S) (v : V) : Closed2 ε S v := by
  obtain ⟨ρ, hρ⟩ := hG.1
  refine ⟨(Fintype.card V).factorial, Nat.factorial_pos _, ?_⟩
  have hc : coreArithmeticDef_36 S ^ (Fintype.card V).factorial ∈ core_arithmetic_prop_lem_12 S := Subgroup.pow_mem _ (combinatorics_graph_mem_lem_352 S) _
  rw [combinatorics_graph_mem_lem_188 hW ε S ρ hρ _ hc v, ((hW d V ε v).2.2.2.2 (coreArithmeticDef_36 S)).2.2.2.2.1, inv_mul_cancel]

private theorem card_le_lem_494 (hε : ∀ i, ¬(ε i).IsDiag) (S : Finset (Fin (d + 2))) :
    Fintype.card V ≤ S.card + cardDef_74 ε S ∧ (S.card + cardDef_74 ε S = Fintype.card V → CoreArithmeticNs3170 hW ε S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have h1 : combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 ∅) = 1 := by
      ext v
      rw [combinatorics_graph_mem_lem_200, linear_recurrence_eq_lem_316, core_arithmetic_eq_lem_11000 hW, Perm.one_apply]
    rw [combinatorics_graph_lt_lem_770 hW, h1, card_eq_lem_440]
    exact ⟨by simp, fun _ => ⟨⟨1, by simp⟩, by simp⟩⟩
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (ε a)
    have hxy' : ε a = s(x, y) := hxy.symm
    have coeff_ne_zero_of_val_lem : x ≠ y := by
      have := hε a
      rw [hxy', Sym2.mk_isDiag_iff] at this
      exact this
    have hP := combinatorics_graph_eq_lem_4560 hW ε a S ha x y hxy'
    rw [Finset.card_insert_of_notMem haS, combinatorics_graph_lt_lem_770 hW, hP]
    rw [combinatorics_graph_lt_lem_770 hW] at ih
    set τ := combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S) with hτ
    by_cases h : τ.SameCycle x y
    · have h2 := combinatorics_graph_eq_lem_2868 (combinatorics_graph_not_lem_36 coeff_ne_zero_of_val_lem h)
      rw [swap_mul_self_mul] at h2
      refine ⟨by omega, fun h3 => ?_⟩
      omega
    · have h2 := combinatorics_graph_eq_lem_2868 h
      refine ⟨by omega, fun h3 => ?_⟩
      obtain ⟨⟨ρ, hρ⟩, hcomp⟩ := ih.2 (by omega)
      have hyx : ¬τ.SameCycle y x := fun h' => h h'.symm
      have hgen : ∀ v, combinatoricsGraphDef_16 ε v (gen a) = swap x y v := fun v => by rw [core_arithmetic_mem_lem_1068 hW, hxy', combinatorics_graph_mem_lem_162]
      refine ⟨⟨fun w => if τ.SameCycle y w then ρ x * gen a * (ρ y)⁻¹ * ρ w else ρ w, ?_⟩, ?_⟩
      · intro i hi v
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [core_arithmetic_mem_lem_1078 hW, hgen, hxy']
          beta_reduce
          by_cases hvx : v = x
          · subst hvx
            simp [swap_apply_left, hyx, SameCycle.refl]
          by_cases hvy : v = y
          · subst hvy
            simp [swap_apply_right, hyx, SameCycle.refl, core_arithmetic_eq_lem_11158]
          · have core_arithmetic_eq_lem_15176 : v ∉ s(x, y) := by simp [hvx, hvy]
            rw [swap_apply_of_ne_of_ne hvx    hvy, ite_eq_right core_arithmetic_eq_lem_15176, inv_mul_cancel]
        · have hc := hcomp i hi v
          have hiff : τ.SameCycle y v ↔ τ.SameCycle y (combinatoricsGraphDef_16 ε v (gen i)) :=
            ⟨fun h' => h'.trans hc, fun h' => h'.trans hc.symm⟩
          rw [hρ i hi v]
          beta_reduce
          by_cases hyv : τ.SameCycle y v
          · rw [ite_eq_left hyv, ite_eq_left (hiff.1 hyv)]
            group
          · rw [ite_eq_right hyv, ite_eq_right (fun h' => hyv (hiff.2 h'))]
      · intro i hi v
        rw [hP]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hgen]
          by_cases hvx : v = x
          · subst hvx
            rw [swap_apply_left]
            exact combinatorics_graph_eq_lem_1014 h
          by_cases hvy : v = y
          · subst hvy
            rw [swap_apply_right]
            exact (combinatorics_graph_eq_lem_1014 h).symm
          · rw [swap_apply_of_ne_of_ne hvx hvy]
        · exact combinatorics_graph_prop_lem_158 h (hcomp i hi v)

end Induction

theorem combinatorics_graph_eq_lem_5862 : IsCoreArithmeticEqPred198 := by
  intro hN hB hW _ hC d V _ _ ε S hε
  constructor
  · intro h
    exact combinatorics_graph_eq_lem_2932 hW ε S ((card_le_lem_494 hW ε hε S).2 h)
  · intro polynomial_rings_eq_lem_148
    set σ := combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S) with hσ
    have key := sum_eq_lem_194 σ
      (fun v => ((sum_exists_of_lin_indep_lem (derivDef_8 ε v (coreArithmeticDef_36 S))).length : ℤ) - 2) (-2) (fun v => by
        rw [Finset.sum_sub_distrib]
        have := sum_mem_lem_918 hN hB hW hC ε hε S v (polynomial_rings_eq_lem_148 v)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show (⇑σ) = fun w => combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S) from rfl, this]
        ring)
    have hsum := (hC d V ε S).2 hε Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    have hS : ({i ∈ S | ∃ v ∈ (Finset.univ : Finset V), v ∈ ε i} : Finset _) = S := by
      apply Finset.filter_true_of_mem
      intro i _
      induction ε i using Sym2.ind with
      | h p q => exact ⟨p, Finset.mem_univ _, Sym2.mem_mk_left p q⟩
    rw [hS] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    rw [combinatorics_graph_lt_lem_770 hW, ← hσ]
    have hsum' : ∑ v : V, ((sum_exists_of_lin_indep_lem (derivDef_8 ε v (coreArithmeticDef_36 S))).length : ℤ) = 2 * S.card := by exact_mod_cast hsum
    rw [hsum'] at key
    omega

end Arithmetic2.MilnorWood.CoreArithmeticNs52
