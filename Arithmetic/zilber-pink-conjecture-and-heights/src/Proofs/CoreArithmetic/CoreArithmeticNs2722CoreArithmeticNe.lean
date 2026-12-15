module

public import Proofs.CoreArithmetic.CoreArithmeticNs2722CoreArithmetic448Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2722CardAbsEq

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]
variable (F : LogPlacedTensorCost P) (w : J → G) {T : (V → X) → ℚ} (u : V) (c : X → I) (y : V → P) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
theorem core_arithmetic_ne_zero_lem_376 (h0 : T ≠ 0) : coreArithmeticDef_448 T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), ?_⟩
  simpa [coreArithmeticDef_448] using hx

theorem log_card_le_lem_108 [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 (A j) T u c) u c) (coreArithmeticDef_2770 p y))) :
    s + F.g (coreArithmeticDef_2770 p y) * Real.log (Fintype.card J) ≤ F.val (core_arithmetic_eq_lem_4396 (mvpolyPolyDef_18 w T u c) (coreArithmeticDef_588 p p y)) := by
  have chain := F.log_card_sum_le_lem (X := fun _ => X × I) (fun j => coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 (A j) T u c) u c) (coreArithmeticDef_2770 p y) univ
    univ_nonempty h (Classical.arbitrary J)
  have hg : (F.g fun v : (univ : Finset (Option V)) => coreArithmeticDef_2770 p y v) = F.g (coreArithmeticDef_2770 p y) :=
    F.tensor_liouville_eq_lem_158 (by ext b; simp)
  have hy : coreArithmeticDef_588 p p y = coreArithmeticDef_2770 p y ∘ Option.join := by
    ext (_ | _ | v) <;> rfl
  rw [hg] at chain
  rw [hy]
  refine chain.trans (F.tensor_liouville_le_of_prod_lem (X := fun _ => (X × I) × J) Option.join _ _
    (fun o a => o.elim (if a.1.2 ∈ A a.2 then 1 else 0) fun v => if v = u ∧ c a.1.1 ∉ A a.2 then 0 else 1)
    (fun o a => o.elim ((a.1.1, w a.2 • a.1.2), a.2) fun _ => a) (fun z => ?_) _)
  have prod : (∏ v : V, if v = u ∧ c (z (some v)).1.1 ∉ A (z (some v)).2 then (0 : ℚ) else 1) =
      if c (z (some u)).1.1 ∈ A (z (some u)).2 then 1 else 0 := by
    rw [prod_eq_single u (fun v _ core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]) (by simp)]
    simp
  rw [sum_eq_single (z (some u)).2 (fun j _ hj => ite_eq_right fun hz => hj (hz.1 _ (mem_univ _)).symm) (by simp)]
  simp only [Fintype.prod_option, Option.elim, prod, mvpolyPolyDef_18, coreArithmeticDef_448, core_arithmetic_prop_of_tendsto_lem_2, Option.join_some, Option.join_none,
    mem_univ, forall_const, Option.forall, not_true_eq_false, IsEmpty.forall_iff, and_true]
  by_cases hi : c (z (some u)).1.1 = (z none).1.2
  · by_cases hj : (z none).2 = (z (some u)).2
    · simp only [hi, hj, true_and, and_true, ite_true]
      split_ifs <;> simp
    · have := hinj (z (some u)).2 (z none).2 (z none).1.2
      simp only [hi, hj, false_and, ite_false, true_and]
      split_ifs with h₁ h₂ h₃ <;> first | exact absurd (this h₂ h₁ h₃.2).symm hj | simp
  · simp [hi]

theorem log_ne_zero_of_card_lem [Nonempty I] [MulAction.IsPretransitive G I] (hG : ConvexMeasureNs1152 G T u c) (h0 : T ≠ 0) {A : Finset I}
    (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R) (y' : Option V → P) :
    coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 A T u c) u c ≠ 0 ∧ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) y') - F.g y' * Real.log R ≤
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := core_arithmetic_prop_lem_2340 G hA hR
  choose r hT hc using hG
  let part (k : Fin R) := coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 {i | κ i = k} T u c) u c
  have hsum : ∑ k, part k = coreArithmeticDef_448 T u c := by
    ext z
    simp only [part, coreArithmeticDef_448, core_arithmetic_prop_of_tendsto_lem_2, Finset.sum_apply, mem_filter, mem_univ, true_and]
    split_ifs <;> simp
  have hres : ∀ k, TensorRestricts (part k) (coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 A T u c) u c) := by
    intro k
    refine TensorRestricts.core_arithmetic_prop_lem_12 (fun o a => o.elim 1 fun v => if v = u ∧ κ (c a.1) ≠ k then 0 else 1)
      (fun o a => o.elim (a.1, g k • a.2) fun v => (r (g k) v a.1, a.2)) fun z => ?_
    have prod : (∏ v : V, if v = u ∧ κ (c (z (some v)).1) ≠ k then (0 : ℚ) else 1) =
        if κ (c (z (some u)).1) = k then 1 else 0 := by
      rw [prod_eq_single u (fun v _ core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]) (by simp)]
      simp
    simp only [Fintype.prod_option, Option.elim, prod, part, coreArithmeticDef_448, core_arithmetic_prop_of_tendsto_lem_2, mem_filter, mem_univ, true_and, hc,
      hT, smul_left_cancel_iff, one_mul]
    by_cases hk : κ (c (z (some u)).1) = k
    · simp [hk, hk ▸ hκ (c (z (some u)).1)]
    · simp [hk]
  have coeff_ne_zero_of_val_lem : ∑ k, part k ≠ 0 := hsum ▸ core_arithmetic_ne_zero_lem_376 u c h0
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
  refine ⟨(hres k).matrix_linear_ne_zero_lem_18 hk, ?_⟩
  have := F.log_card_sum_le_lem_2 part y' (fun k _ => F.tensor_liouville_le_lem_2 (hres k) y') coeff_ne_zero_of_val_lem
  rw [hsum, Fintype.card_fin] at this
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
