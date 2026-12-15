import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5
import Proofs.CoreArithmetic.CoreArithmeticNs3066CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs208CoreArithmeticEq

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open Arithmetic2.MilnorWood.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma core_arithmetic_eq_lem_5416 (i : Fin d) : gen i * gen i = (1 : Order.CoreArithmeticNs212 d) := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma core_arithmetic_eq_lem_11158 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.CoreArithmeticNs212 d) :=
  inv_eq_of_mul_eq_one_left (core_arithmetic_eq_lem_5416 i)

private lemma core_arithmetic_eq_lem_13094 (l : List (Fin d)) : abs_sum_exists_of_deg_lem l.reverse = (abs_sum_exists_of_deg_lem l)⁻¹ := by
  rw [abs_sum_exists_of_deg_lem, abs_sum_exists_of_deg_lem, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, core_arithmetic_eq_lem_11158]

private lemma core_arithmetic_eq_lem_23168 {l : List (Fin d)} (h : PolynomialRingsNs6 l) : PolynomialRingsNs6 l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma core_arithmetic_eq_lem_19626 (hN : DyadicSignedPlaquetteExpansion) (g : Order.CoreArithmeticNs212 d) : PolynomialRingsNs6 (sum_exists_of_lin_indep_lem g) ∧ abs_sum_exists_of_deg_lem (sum_exists_of_lin_indep_lem g) = g :=
  Classical.epsilon_spec (p := fun l => PolynomialRingsNs6 l ∧ abs_sum_exists_of_deg_lem l = g) (hN d g).exists

private lemma core_arithmetic_eq_lem_5228 (hN : DyadicSignedPlaquetteExpansion) {l : List (Fin d)} (hl : PolynomialRingsNs6 l) {g : Order.CoreArithmeticNs212 d}
    (h : abs_sum_exists_of_deg_lem l = g) : sum_exists_of_lin_indep_lem g = l :=
  (hN d g).unique (core_arithmetic_eq_lem_19626 hN g) ⟨hl, h⟩

private lemma core_arithmetic_le_lem_1958 (hN : DyadicSignedPlaquetteExpansion) (g : Order.CoreArithmeticNs212 d) : sum_exists_of_lin_indep_lem g⁻¹ = (sum_exists_of_lin_indep_lem g).reverse :=
  core_arithmetic_eq_lem_5228 hN (core_arithmetic_eq_lem_23168 (core_arithmetic_eq_lem_19626 hN g).1) (by rw [core_arithmetic_eq_lem_13094, (core_arithmetic_eq_lem_19626 hN g).2])

private lemma core_arithmetic_le_lem_1246 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (sum_eq_lem_1714 ε v l).2.length ≤ l.length := by
  induction l generalizing v with
  | nil => simp [sum_eq_lem_1714]
  | cons i l ih =>
    rw [sum_eq_lem_1714]
    split_ifs
    · simpa using ih _
    · exact (ih v).trans (Nat.le_succ _)

private lemma core_arithmetic_mem_lem_220 (ε : Fin d → Sym2 V) (v : V) (i : Fin d) (l : List (Fin d))
    (h : (sum_eq_lem_1714 ε v (i :: l)).2 = i :: l) : v ∈ ε i := by
  by_contra core_arithmetic_eq_lem_15176
  have hl := core_arithmetic_le_lem_1246 ε v l
  rw [sum_eq_lem_1714, ite_eq_right core_arithmetic_eq_lem_15176] at h
  have := congrArg List.length h
  simp at this
  omega

private theorem core_arithmetic_mem_lem_376 (hN : DyadicSignedPlaquetteExpansion) (hW : IsCombinatoricsGraphMemPred) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) (hg : g ∈ core_arithmetic_prop_lem_12 S) :
    (∀ i, (sum_exists_of_lin_indep_lem (derivDef_8 ε v g)).head? = some i → v ∈ ε i) ∧
    (∀ i, (sum_exists_of_lin_indep_lem (derivDef_8 ε v g)).getLast? = some i → combinatoricsGraphDef_16 ε v g ∈ ε i) ∧ ∀ i ∈ sum_exists_of_lin_indep_lem (derivDef_8 ε v g), i ∈ S := by
  have head : ∀ (w : V) (k : Order.CoreArithmeticNs212 (d + 2)) i, (sum_exists_of_lin_indep_lem (derivDef_8 ε w k)).head? = some i → w ∈ ε i := by
    intro w k i hi
    have hk := ((hW d V ε w).2.2.2.2 k).2.2.2.1
    cases h : sum_exists_of_lin_indep_lem (derivDef_8 ε w k) with
    | nil => simp [h] at hi
    | cons j l =>
      rw [h] at hi hk
      simp only [List.head?_cons, Option.some.injEq] at hi
      subst hi
      exact core_arithmetic_mem_lem_220 ε w j l hk
  refine ⟨head v g, ?_, ?_⟩
  · intro i hi
    have hmul := ((hW d V ε v).2.2.2.2 g).1 g⁻¹
    rw [mul_inv_cancel, (hW d V ε v).2.1, (hW d V ε v).2.2.1] at hmul
    have hinv : derivDef_8 ε (combinatoricsGraphDef_16 ε v g) g⁻¹ = (derivDef_8 ε v g)⁻¹ := eq_inv_of_mul_eq_one_right hmul.2.symm
    apply head (combinatoricsGraphDef_16 ε v g) g⁻¹ i
    rw [hinv, core_arithmetic_le_lem_1958 hN, List.head?_reverse]
    exact hi
  · intro i hi
    have h1 := ((hW d V ε v).2.2.2.2 g).2.2.2.2.2 S hg
    exact (((hW d V ε v).2.2.2.2 (derivDef_8 ε v g)).2.2.2.2.2 S h1.1).2 i hi

theorem core_arithmetic_mem_lem_680 : IsCoreArithmeticEqPred2672 := by
  intro hN hB hS hW d V _ _ ε a b φ ε' hφ h1 h2
  refine ⟨fun w => if w ∈ ε b ∧ w ∉ ε a then -1 else 0, fun v g hg => ?_⟩
  obtain ⟨h_step_hyp_33272, h_step_hyp_28732⟩ := ConvexMeasureNs1032.CoreArithmeticNs826.CoreArithmeticNs3066.core_arithmetic_mem_lem_1050 hW ε ε' a b φ hφ h1 h2 v g hg
  refine ⟨h_step_hyp_33272, ?_⟩
  rw [h_step_hyp_28732]
  obtain ⟨hhead, hlast, h_step_hyp_62560⟩ := core_arithmetic_mem_lem_376 hN hW ε {a, b} v g hg
  have h_mem_hyp_3284 : ∀ i ∈ sum_exists_of_lin_indep_lem (derivDef_8 ε v g), i = a ∨ i = b := fun i hi => by simpa using h_step_hyp_62560 i hi
  obtain ⟨D2, MatrixLinearNs238, D1⟩ := ConvexMeasureNs1032.CoreArithmeticNs826.CoreArithmeticNs208.core_arithmetic_ne_lem_182 hN hB φ hφ (derivDef_8 ε v g) h_mem_hyp_3284
  by_cases hx : derivDef_8 ε v g = 1
  · have hw : combinatoricsGraphDef_16 ε v g = v := by
      have := ((hW d V ε v).2.2.2.2 g).2.1
      rw [hx, (hW d V ε v).2.1] at this
      exact this.symm
    rw [hx, hw, map_one, mul_one]
    split_ifs <;> simp [core_arithmetic_eq_lem_11158, core_arithmetic_eq_lem_5416]
  have coeff_ne_zero_of_val_lem : sum_exists_of_lin_indep_lem (derivDef_8 ε v g) ≠ [] := by
    intro h
    apply hx
    rw [← (core_arithmetic_eq_lem_19626 hN (derivDef_8 ε v g)).2, h]
    rfl
  have h_eq_hyp_6100 : v ∉ ε a → (sum_exists_of_lin_indep_lem (derivDef_8 ε v g)).head? = some b := by
    intro hva
    rcases hi : (sum_exists_of_lin_indep_lem (derivDef_8 ε v g)).head? with _ | i
    · exact absurd (List.head?_eq_none_iff.1 hi) coeff_ne_zero_of_val_lem
    · rcases h_mem_hyp_3284 i (List.mem_of_mem_head? hi) with rfl | rfl
      · exact absurd (hhead _ hi) hva
      · rfl
  have h_card_le_hyp_212 : combinatoricsGraphDef_16 ε v g ∉ ε a → (sum_exists_of_lin_indep_lem (derivDef_8 ε v g)).getLast? = some b := by
    intro hwa
    rcases hi : (sum_exists_of_lin_indep_lem (derivDef_8 ε v g)).getLast? with _ | i
    · exact absurd (List.getLast?_eq_none_iff.1 hi) coeff_ne_zero_of_val_lem
    · rcases h_mem_hyp_3284 i (List.mem_of_mem_getLast? hi) with rfl | rfl
      · exact absurd (hlast _ hi) hwa
      · rfl
  by_cases core_arithmetic_eq_lem_15176 : v ∈ ε b ∧ v ∉ ε a <;> by_cases hw : combinatoricsGraphDef_16 ε v g ∈ ε b ∧ combinatoricsGraphDef_16 ε v g ∉ ε a
  · obtain ⟨hw1, core_arithmetic_exists_lem_718⟩ := D1 (h_eq_hyp_6100 core_arithmetic_eq_lem_15176.2) (h_card_le_hyp_212 hw.2)
    simp only [ite_eq_left core_arithmetic_eq_lem_15176, ite_eq_left hw, core_arithmetic_eq_lem_11158]
    exact ⟨⟨fun h => absurd h core_arithmetic_exists_lem_718, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, core_arithmetic_exists_lem_718⟩ := D2 (h_eq_hyp_6100 core_arithmetic_eq_lem_15176.2)
    simp only [ite_eq_left core_arithmetic_eq_lem_15176, ite_eq_right hw, core_arithmetic_eq_lem_11158, mul_one]
    exact ⟨⟨fun h => absurd h core_arithmetic_exists_lem_718, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, core_arithmetic_exists_lem_718⟩ := MatrixLinearNs238 (h_card_le_hyp_212 hw.2)
    simp only [ite_eq_right core_arithmetic_eq_lem_15176, ite_eq_left hw, inv_one, one_mul]
    exact ⟨⟨fun h => absurd h core_arithmetic_exists_lem_718, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · simp only [ite_eq_right core_arithmetic_eq_lem_15176, ite_eq_right hw, inv_one, one_mul, mul_one]
    exact ⟨MulEquiv.map_eq_one_iff φ, by rw [hS _ a b φ hφ]; ring⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs52
