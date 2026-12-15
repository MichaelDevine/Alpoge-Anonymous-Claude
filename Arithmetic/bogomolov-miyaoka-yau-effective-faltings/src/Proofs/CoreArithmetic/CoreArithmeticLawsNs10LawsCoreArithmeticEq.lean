import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52.CoreArithmeticLawsNs10
open Arithmetic2.MilnorWood.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

lemma core_arithmetic_eq_lem_5416 (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

lemma matrix_linear_prop_lem_332 (x : Fin d) (l : List (Fin d)) : abs_sum_exists_of_deg_lem (x :: l) = gen x * abs_sum_exists_of_deg_lem l := by
  simp [abs_sum_exists_of_deg_lem]

lemma core_arithmetic_eq_lem_20256 (l m : List (Fin d)) : abs_sum_exists_of_deg_lem (l ++ m) = abs_sum_exists_of_deg_lem l * abs_sum_exists_of_deg_lem m := by
  simp [abs_sum_exists_of_deg_lem]

lemma core_arithmetic_eq_lem_19626 (hN : DyadicSignedPlaquetteExpansion) (g : CoreArithmeticNs212 d) : PolynomialRingsNs6 (sum_exists_of_lin_indep_lem g) ∧ abs_sum_exists_of_deg_lem (sum_exists_of_lin_indep_lem g) = g :=
  Classical.epsilon_spec (hN d g).exists

lemma core_arithmetic_eq_lem_5228 (hN : DyadicSignedPlaquetteExpansion) {g : CoreArithmeticNs212 d} {l : List (Fin d)} (hl : PolynomialRingsNs6 l) (h : abs_sum_exists_of_deg_lem l = g) :
    sum_exists_of_lin_indep_lem g = l :=
  (hN d g).unique (core_arithmetic_eq_lem_19626 hN g) ⟨hl, h⟩

lemma core_arithmetic_eq_lem_11620 (hN : DyadicSignedPlaquetteExpansion) : sum_exists_of_lin_indep_lem (1 : CoreArithmeticNs212 d) = [] :=
  core_arithmetic_eq_lem_5228 hN List.isChain_nil (by simp [abs_sum_exists_of_deg_lem])

lemma core_arithmetic_eq_lem_946 (hN : DyadicSignedPlaquetteExpansion) {l : List (Fin d)} (hl : PolynomialRingsNs6 l) (h : abs_sum_exists_of_deg_lem l = 1) :
    l = [] := by
  rw [← core_arithmetic_eq_lem_5228 hN hl h, core_arithmetic_eq_lem_11620 hN]

lemma core_arithmetic_eq_lem_4308 (g : CoreArithmeticNs212 d) : coreArithmeticDef_330 g = coreArithmeticDef_2112 (sum_exists_of_lin_indep_lem g) := rfl

lemma core_arithmetic_eq_lem_14924 (hN : DyadicSignedPlaquetteExpansion) {l : List (Fin d)} (hl : PolynomialRingsNs6 l) : coreArithmeticDef_330 (abs_sum_exists_of_deg_lem l) = coreArithmeticDef_2112 l := by
  rw [core_arithmetic_eq_lem_4308, core_arithmetic_eq_lem_5228 hN hl rfl]

lemma core_arithmetic_eq_lem_19240 (e : Sym2 V) (σ : Perm V) : matrix_lt_lem (e.map σ) = σ * matrix_lt_lem e * σ⁻¹ := by
  induction e using Sym2.ind with
  | h p q => simp [matrix_lt_lem, Sym2.map_mk, Sym2.lift_mk, swap_apply_apply]

lemma tensor_liouville_eq_lem_16 (e : Sym2 V) (v : V) : matrix_lt_lem e (matrix_lt_lem e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [matrix_lt_lem, Sym2.lift_mk, swap_apply_self]

lemma abs_eq_lem_720 {e : Sym2 V} {v : V} (core_arithmetic_eq_lem_15176 : v ∉ e) : matrix_lt_lem e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at core_arithmetic_eq_lem_15176
    simp [matrix_lt_lem, Sym2.lift_mk, swap_apply_of_ne_of_ne core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2]

section Laws
variable [Fintype V] (hw : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V)
include hw

lemma core_arithmetic_eq_lem_20422 (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) : combinatoricsGraphDef_16 ε v (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

lemma convex_measure_eq_of_diff_lem (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε v (g * h) = derivDef_8 ε v g * derivDef_8 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

lemma core_arithmetic_eq_lem_11000 (v : V) : combinatoricsGraphDef_16 ε v 1 = v := (hw d V ε v).2.1

lemma core_arithmetic_eq_lem_6592 (v : V) : derivDef_8 ε v 1 = 1 := (hw d V ε v).2.2.1

lemma core_arithmetic_mem_lem_1068 (v : V) (i : Fin (d + 2)) : combinatoricsGraphDef_16 ε v (gen i) = matrix_lt_lem (ε i) v :=
  ((hw d V ε v).2.2.2.1 i).1

lemma core_arithmetic_mem_lem_1078 (v : V) (i : Fin (d + 2)) : derivDef_8 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hw d V ε v).2.2.2.1 i).2

lemma core_arithmetic_mem_lem_632 {v : V} {g : Order.CoreArithmeticNs212 (d + 2)} (h : derivDef_8 ε v g = 1) : combinatoricsGraphDef_16 ε v g = v := by
  rw [← ((hw d V ε v).2.2.2.2 g).2.1, h, core_arithmetic_eq_lem_11000 hw]

lemma core_arithmetic_mem_lem_60 {S : Finset (Fin (d + 2))} {v : V} {g : Order.CoreArithmeticNs212 (d + 2)} (hg : g ∈ core_arithmetic_prop_lem_12 S) :
    derivDef_8 ε v g ∈ core_arithmetic_prop_lem_12 S ∧ ∀ i ∈ sum_exists_of_lin_indep_lem (derivDef_8 ε v g), i ∈ S := by
  have h1 := (((hw d V ε v).2.2.2.2 g).2.2.2.2.2 S hg).1
  exact ⟨h1, (((hw d V ε v).2.2.2.2 (derivDef_8 ε v g)).2.2.2.2.2 S h1).2⟩

end Laws

section Swap
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

lemma core_arithmetic_eq_lem_3788 (hN : DyadicSignedPlaquetteExpansion) (hw : IsCombinatoricsGraphMemPred) (hφ : IsCoreArithmeticEqPred504 a b φ) (hb : ε' b = ε a)
    (ha : ε' a = (ε b).map (matrix_lt_lem (ε a))) (ho : ∀ i, i ≠ a → i ≠ b → ε' i = ε i) (v : V)
    (g : Order.CoreArithmeticNs212 (d + 2)) : combinatoricsGraphDef_16 ε' v (φ g) = combinatoricsGraphDef_16 ε v g := by
  have hgen : ∀ (i : Fin (d + 2)) (v : V), combinatoricsGraphDef_16 ε' v (φ (gen i)) = matrix_lt_lem (ε i) v := by
    intro i v
    by_cases hia : i = a
    · subst hia
      rw [hφ.2.1, core_arithmetic_mem_lem_1068 hw, hb]
    by_cases hib : i = b
    · subst hib
      rw [hφ.2.2.1, core_arithmetic_eq_lem_20422 hw, core_arithmetic_eq_lem_20422 hw, core_arithmetic_mem_lem_1068 hw, core_arithmetic_mem_lem_1068 hw, core_arithmetic_mem_lem_1068 hw, hb, ha, core_arithmetic_eq_lem_19240]
      simp [Perm.mul_apply, tensor_liouville_eq_lem_16]
    rw [(hφ.2.2.2 i hia hib), core_arithmetic_mem_lem_1068 hw, ho i hia hib]
  have key : ∀ (l : List (Fin (d + 2))) (v : V), combinatoricsGraphDef_16 ε' v (φ (abs_sum_exists_of_deg_lem l)) = combinatoricsGraphDef_16 ε v (abs_sum_exists_of_deg_lem l) := by
    intro l
    induction l with
    | nil => intro v; simp [abs_sum_exists_of_deg_lem, core_arithmetic_eq_lem_11000 hw]
    | cons i l ih =>
      intro v
      rw [matrix_linear_prop_lem_332, map_mul, core_arithmetic_eq_lem_20422 hw, core_arithmetic_eq_lem_20422 hw, hgen, core_arithmetic_mem_lem_1068 hw, ih]
  rw [← (core_arithmetic_eq_lem_19626 hN g).2]
  exact key _ v

end Swap

end Arithmetic2.MilnorWood.CoreArithmeticNs52.CoreArithmeticLawsNs10
