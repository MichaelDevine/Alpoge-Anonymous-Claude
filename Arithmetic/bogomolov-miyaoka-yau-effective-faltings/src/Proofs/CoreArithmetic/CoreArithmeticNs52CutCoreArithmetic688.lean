import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5
import Proofs.CoreArithmetic.CoreArithmeticLawsNs10LawsCoreArithmeticEq

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open Arithmetic2.MilnorWood.Order Equiv CoreArithmeticLawsNs10

variable {d : ℕ} {V : Type} [DecidableEq V]

section Cut
variable [Fintype V] {a b : Fin (d + 2)}

private def coreArithmeticDef_688 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))) (w : V) (t : Order.CoreArithmeticNs212 (d + 2)) :
    List (Fin (d + 2)) :=
  sum_exists_of_lin_indep_lem (derivDef_8 E w (ψ t))

private def absDef_72 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))) :
    List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2)) → List (Fin (d + 2))
  | [] => []
  | (w, t, x) :: s => absDef_72 E ψ s ++ coreArithmeticDef_688 E ψ w t ++ [x]

private def IsAbsPropPred32 (ε : Fin (d + 2) → Sym2 V) (v : V) : V → List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2)) → Prop
  | w, [] => w = v
  | w, (w₀, t₀, x) :: s => w = matrix_lt_lem (ε x) (combinatoricsGraphDef_16 ε w₀ t₀) ∧ IsAbsPropPred32 ε v w₀ s

private def ConvexMeasureNs98 (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.CoreArithmeticNs212 (d + 2))
    (s : List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2))) (w : V) (t : Order.CoreArithmeticNs212 (d + 2)) : Prop :=
  t ∈ core_arithmetic_prop_lem_12 {a, b} ∧ (∀ e ∈ s, e.2.1 ∈ core_arithmetic_prop_lem_12 {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) ∧ IsAbsPropPred32 ε v w s ∧
    combinatoricsGraphDef_16 ε v g = combinatoricsGraphDef_16 ε w t

private def IsCoreArithmeticPropPred74 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))) (v : V) (g : Order.CoreArithmeticNs212 (d + 2))
    (s : List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2))) (w : V) (t : Order.CoreArithmeticNs212 (d + 2)) : Prop :=
  derivDef_8 E v (ψ g) = abs_sum_exists_of_deg_lem (absDef_72 E ψ s ++ coreArithmeticDef_688 E ψ w t) ∧ PolynomialRingsNs6 (absDef_72 E ψ s ++ coreArithmeticDef_688 E ψ w t)

private def IsAbsPropPred62 (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) : V → List (Fin (d + 2)) → ℤ
  | _, [] => 0
  | v, i :: l => (if i = a ∨ i = b then u (matrix_lt_lem (ε i) v) - u v else 0) + IsAbsPropPred62 a b ε u (matrix_lt_lem (ε i) v) l

private def IsCoreArithmeticIffPred30 (a b : Fin (d + 2)) (ε E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))) : Prop :=
  (∀ w g, combinatoricsGraphDef_16 E w (ψ g) = combinatoricsGraphDef_16 ε w g) ∧ (∀ t ∈ core_arithmetic_prop_lem_12 {a, b}, ψ t ∈ core_arithmetic_prop_lem_12 {a, b}) ∧
    (∀ x, x ≠ a → x ≠ b → ψ (gen x) = gen x ∧ E x = ε x) ∧
    ∀ w, ∀ t ∈ core_arithmetic_prop_lem_12 {a, b}, (derivDef_8 E w (ψ t) = 1 ↔ derivDef_8 ε w t = 1)

private def IsCoreArithmeticNePred6 (a b : Fin (d + 2)) (o : Option (Fin (d + 2))) : Prop := ∀ x, o = some x → x ≠ a ∧ x ≠ b

private def IsCoreArithmeticExistsPred196 (a b : Fin (d + 2)) (o o' : Option (Fin (d + 2))) : Prop :=
  (o = o' ∧ IsCoreArithmeticNePred6 a b o) ∨ ∃ p q, o = some p ∧ o' = some q ∧ (p = a ∨ p = b) ∧ (q = a ∨ q = b)

omit [Fintype V] in
private lemma core_arithmetic_eq_lem_12548 (ε : Fin (d + 2) → Sym2 V) : IsCoreArithmeticIffPred30 a b ε ε 1 :=
  ⟨fun _ _ => rfl, fun _ ht => ht, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => Iff.rfl⟩

omit [Fintype V] in
private lemma core_arithmetic_eq_lem_24478 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.CoreArithmeticNs212 (d + 2)))
    (s : List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2))) : (absDef_72 E ψ s).getLast? = s.head?.map fun e => e.2.2 := by
  cases s with
  | nil => rfl
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [absDef_72]

omit [Fintype V] in
private lemma core_arithmetic_iff_lem_84 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.CoreArithmeticNs212 (d + 2)))
    (s : List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2))) : absDef_72 E ψ s = [] ↔ s = [] := by
  cases s with
  | nil => simp [absDef_72]
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [absDef_72]

omit [Fintype V] in
private lemma core_arithmetic_eq_lem_19048 (hN : DyadicSignedPlaquetteExpansion) (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))) (w : V)
    (t : Order.CoreArithmeticNs212 (d + 2)) : abs_sum_exists_of_deg_lem (coreArithmeticDef_688 E ψ w t) = derivDef_8 E w (ψ t) :=
  (core_arithmetic_eq_lem_19626 hN _).2

private lemma core_arithmetic_mem_lem_888 (hw : IsCombinatoricsGraphMemPred) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))}
    (hc : IsCoreArithmeticIffPred30 a b ε E ψ) {w : V} {t : Order.CoreArithmeticNs212 (d + 2)} (ht : t ∈ core_arithmetic_prop_lem_12 {a, b}) :
    ∀ x ∈ coreArithmeticDef_688 E ψ w t, x = a ∨ x = b := by
  intro x hx
  have := (core_arithmetic_mem_lem_60 hw E (v := w) (hc.2.1 t ht)).2 x hx
  simpa using this

omit [Fintype V] in
private lemma core_arithmetic_iff_lem_862 (hN : DyadicSignedPlaquetteExpansion) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))}
    (hc : IsCoreArithmeticIffPred30 a b ε E ψ) {w : V} {t : Order.CoreArithmeticNs212 (d + 2)} (ht : t ∈ core_arithmetic_prop_lem_12 {a, b}) :
    coreArithmeticDef_688 E ψ w t = [] ↔ derivDef_8 ε w t = 1 := by
  rw [← hc.2.2.2 w t ht]
  constructor
  · intro h
    rw [← core_arithmetic_eq_lem_19048 hN E ψ w t, h]
    simp [abs_sum_exists_of_deg_lem]
  · intro h
    simp only [coreArithmeticDef_688, h, core_arithmetic_eq_lem_11620 hN]

private lemma core_arithmetic_ne_lem_90 {i : Fin (d + 2)} (hi : i = a ∨ i = b) : gen i ∈ core_arithmetic_prop_lem_12 ({a, b} : Finset (Fin (d + 2))) :=
  Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

omit [Fintype V] in
private lemma core_arithmetic_ne_lem_184 {E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))}
    {s : List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2))}
    (hs : ∀ e ∈ s, e.2.1 ∈ core_arithmetic_prop_lem_12 {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) :
    ∀ x ∈ (absDef_72 E ψ s).getLast?, x ≠ a ∧ x ≠ b := by
  intro x hx
  rw [core_arithmetic_eq_lem_24478] at hx
  cases s with
  | nil => simp at hx
  | cons e s =>
    simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (hs e (by simp)).2

private lemma core_arithmetic_ne_lem_98 {P R : List (Fin (d + 2))} (h : PolynomialRingsNs6 (P ++ R)) : PolynomialRingsNs6 P :=
  (List.isChain_append.mp h).1

private lemma core_arithmetic_prop_lem_674 {P R : List (Fin (d + 2))} (hP : PolynomialRingsNs6 P)
    (h_step_hyp_27410 : ∀ x ∈ P.getLast?, x ≠ a ∧ x ≠ b) (hR : PolynomialRingsNs6 R) (h_mem_hyp_2704 : ∀ y ∈ R, y = a ∨ y = b) : PolynomialRingsNs6 (P ++ R) := by
  refine List.isChain_append.mpr ⟨hP, hR, fun x hx y hy => ?_⟩
  have h1 := h_step_hyp_27410 x hx
  have h2 := h_mem_hyp_2704 y (List.mem_of_mem_head? hy)
  rcases h2 with rfl | rfl
  · exact h1.1
  · exact h1.2

section CoreArithmeticNs908
variable (hN : DyadicSignedPlaquetteExpansion) (hw : IsCombinatoricsGraphMemPred) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))}
  (hc : IsCoreArithmeticIffPred30 a b ε E ψ) {v : V} {g : Order.CoreArithmeticNs212 (d + 2)} {s : List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2))}
  {w : V} {t : Order.CoreArithmeticNs212 (d + 2)} (hB : ConvexMeasureNs98 a b ε v g s w t) (hG : IsCoreArithmeticPropPred74 E ψ v g s w t) {i : Fin (d + 2)}
include hN hw hc hB hG

private lemma core_arithmetic_eq_lem_8346 (hi : i = a ∨ i = b) : IsCoreArithmeticPropPred74 E ψ v (g * gen i) s w (t * gen i) := by
  have hd : combinatoricsGraphDef_16 E v (ψ g) = combinatoricsGraphDef_16 E w (ψ t) := by rw [hc.1, hc.1, hB.2.2.2]
  have ht' : t * gen i ∈ core_arithmetic_prop_lem_12 {a, b} := mul_mem hB.1 (core_arithmetic_ne_lem_90 hi)
  refine ⟨?_, ?_⟩
  · rw [core_arithmetic_eq_lem_20256, core_arithmetic_eq_lem_19048 hN, map_mul, map_mul, convex_measure_eq_of_diff_lem hw, convex_measure_eq_of_diff_lem hw, hG.1, core_arithmetic_eq_lem_20256, core_arithmetic_eq_lem_19048 hN, hd,
      mul_assoc]
  · exact core_arithmetic_prop_lem_674 (core_arithmetic_ne_lem_98 hG.2) (core_arithmetic_ne_lem_184 hB.2.1) (core_arithmetic_eq_lem_19626 hN _).1 (core_arithmetic_mem_lem_888 hw hc ht')

omit hN in
private lemma core_arithmetic_eq_lem_9310 (hia : i ≠ a) (hib : i ≠ b) (hy : combinatoricsGraphDef_16 ε w t ∉ ε i) : IsCoreArithmeticPropPred74 E ψ v (g * gen i) s w t := by
  have hψ := hc.2.2.1 i hia hib
  refine ⟨?_, hG.2⟩
  rw [map_mul, convex_measure_eq_of_diff_lem hw, hψ.1, core_arithmetic_mem_lem_1078 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_right_of_eq_false _ _ (eq_false hy), mul_one, hG.1]

private lemma core_arithmetic_prop_lem_3318 (hia : i ≠ a) (hib : i ≠ b) (hy : combinatoricsGraphDef_16 ε w t ∈ ε i)
    (hn : ¬(derivDef_8 ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i)) :
    IsCoreArithmeticPropPred74 E ψ v (g * gen i) ((w, t, i) :: s) (matrix_lt_lem (ε i) (combinatoricsGraphDef_16 ε w t)) 1 := by
  have hψ := hc.2.2.1 i hia hib
  have h_step_hyp_58646 : coreArithmeticDef_688 E ψ (matrix_lt_lem (ε i) (combinatoricsGraphDef_16 ε w t)) 1 = [] := by
    simp only [coreArithmeticDef_688, map_one, core_arithmetic_eq_lem_6592 hw, core_arithmetic_eq_lem_11620 hN]
  have hL : absDef_72 E ψ ((w, t, i) :: s) ++ coreArithmeticDef_688 E ψ (matrix_lt_lem (ε i) (combinatoricsGraphDef_16 ε w t)) 1 =
      (absDef_72 E ψ s ++ coreArithmeticDef_688 E ψ w t) ++ [i] := by
    rw [h_step_hyp_58646, List.append_nil]
    rfl
  unfold IsCoreArithmeticPropPred74
  rw [hL]
  refine ⟨?_, ?_⟩
  · rw [map_mul, convex_measure_eq_of_diff_lem hw, hψ.1, core_arithmetic_mem_lem_1078 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), hG.1, core_arithmetic_eq_lem_20256 (_ ++ _)]
    simp [abs_sum_exists_of_deg_lem]
  · refine List.isChain_append.mpr ⟨hG.2, List.isChain_singleton _, fun x hx y hy' => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy'
    subst hy'
    by_cases hr : coreArithmeticDef_688 E ψ w t = []
    · have h1 : derivDef_8 ε w t = 1 := (core_arithmetic_iff_lem_862 hN hc hB.1).mp hr
      rw [hr, List.append_nil, core_arithmetic_eq_lem_24478] at hx
      intro hxi
      subst hxi
      exact hn ⟨h1, hx⟩
    · rw [List.getLast?_append_of_ne_nil _ hr] at hx
      rcases core_arithmetic_mem_lem_888 hw hc hB.1 x (List.mem_of_getLast? hx) with rfl | rfl
      · exact fun h => hia h.symm
      · exact fun h => hib h.symm

private lemma core_arithmetic_prop_lem_2822 (hia : i ≠ a) (hib : i ≠ b) (hy : combinatoricsGraphDef_16 ε w t ∈ ε i) (h1 : derivDef_8 ε w t = 1) {w₀ : V}
    {t₀ : Order.CoreArithmeticNs212 (d + 2)} {s₀ : List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    IsCoreArithmeticPropPred74 E ψ v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  have hψ := hc.2.2.1 i hia hib
  have hr : coreArithmeticDef_688 E ψ w t = [] := (core_arithmetic_iff_lem_862 hN hc hB.1).mpr h1
  have val_fld_2938 := hG.1
  have val_fld_4718 := hG.2
  simp only [absDef_72, hr, List.append_nil] at val_fld_2938 val_fld_4718
  refine ⟨?_, core_arithmetic_ne_lem_98 val_fld_4718⟩
  rw [map_mul, convex_measure_eq_of_diff_lem hw, hψ.1, core_arithmetic_mem_lem_1078 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), val_fld_2938, core_arithmetic_eq_lem_20256 (_ ++ _)]
  simp [abs_sum_exists_of_deg_lem, mul_assoc, core_arithmetic_eq_lem_5416]

end CoreArithmeticNs908

section h_step_hyp_38718
variable (hw : IsCombinatoricsGraphMemPred) {ε : Fin (d + 2) → Sym2 V} {v : V} {g : Order.CoreArithmeticNs212 (d + 2)}
  {s : List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2))} {w : V} {t : Order.CoreArithmeticNs212 (d + 2)} (hB : ConvexMeasureNs98 a b ε v g s w t)
  {i : Fin (d + 2)}
include hw hB

private lemma core_arithmetic_eq_lem_22306 (hi : i = a ∨ i = b) : ConvexMeasureNs98 a b ε v (g * gen i) s w (t * gen i) := by
  refine ⟨mul_mem hB.1 (core_arithmetic_ne_lem_90 hi), hB.2.1, hB.2.2.1, ?_⟩
  rw [core_arithmetic_eq_lem_20422 hw, core_arithmetic_eq_lem_20422 hw, hB.2.2.2]

private lemma core_arithmetic_ne_lem_138 (hy : combinatoricsGraphDef_16 ε w t ∉ ε i) : ConvexMeasureNs98 a b ε v (g * gen i) s w t := by
  refine ⟨hB.1, hB.2.1, hB.2.2.1, ?_⟩
  rw [core_arithmetic_eq_lem_20422 hw, core_arithmetic_mem_lem_1068 hw, hB.2.2.2, abs_eq_lem_720 hy]

private lemma core_arithmetic_prop_lem_1078 (hia : i ≠ a) (hib : i ≠ b) :
    ConvexMeasureNs98 a b ε v (g * gen i) ((w, t, i) :: s) (matrix_lt_lem (ε i) (combinatoricsGraphDef_16 ε w t)) 1 := by
  refine ⟨one_mem _, ?_, ⟨rfl, hB.2.2.1⟩, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hB.1, hia, hib⟩
    · exact hB.2.1 e he
  · rw [core_arithmetic_eq_lem_20422 hw, core_arithmetic_mem_lem_1068 hw, hB.2.2.2, core_arithmetic_eq_lem_11000 hw]

private lemma core_arithmetic_prop_lem_3524 (h1 : derivDef_8 ε w t = 1) {w₀ : V} {t₀ : Order.CoreArithmeticNs212 (d + 2)}
    {s₀ : List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    ConvexMeasureNs98 a b ε v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  obtain ⟨hw0, hch⟩ := hB.2.2.1
  have he := hB.2.1 (w₀, t₀, i) (by simp)
  refine ⟨he.1, fun e matrix_linear_eq_zero_lem_1192 => hB.2.1 e (List.mem_cons_of_mem _ matrix_linear_eq_zero_lem_1192), hch, ?_⟩
  rw [core_arithmetic_eq_lem_20422 hw, core_arithmetic_mem_lem_1068 hw, hB.2.2.2, core_arithmetic_mem_lem_632 hw ε h1, hw0, CoreArithmeticLawsNs10.tensor_liouville_eq_lem_16]

end h_step_hyp_38718

private lemma core_arithmetic_eq_lem_3450 {m n : ℤ} (h : (0 < m ∧ 0 < n) ∨ (m < 0 ∧ n < 0)) :
    Int.sign m = Int.sign n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2]
  · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2]

private lemma core_arithmetic_eq_lem_23052 (hab : (b : ℕ) = a + 1) {o o' r : Option (Fin (d + 2))} (h : IsCoreArithmeticExistsPred196 a b o o')
    (hr : IsCoreArithmeticNePred6 a b r) : matrix_linear_eq_lem_192 o r = matrix_linear_eq_lem_192 o' r := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases r with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := hr x rfl
    have h_step_hyp_20434 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have h_step_hyp_18494 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((x : ℕ) : ℤ) - (p : ℕ)) = Int.sign (((x : ℕ) : ℤ) - (q : ℕ))
    apply core_arithmetic_eq_lem_3450
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma core_arithmetic_eq_lem_16652 (hab : (b : ℕ) = a + 1) {o r r' : Option (Fin (d + 2))} (ho : IsCoreArithmeticNePred6 a b o)
    (h : IsCoreArithmeticExistsPred196 a b r r') : matrix_linear_eq_lem_192 o r = matrix_linear_eq_lem_192 o r' := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases o with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := ho x rfl
    have h_step_hyp_20434 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have h_step_hyp_18494 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((p : ℕ) : ℤ) - (x : ℕ)) = Int.sign (((q : ℕ) : ℤ) - (x : ℕ))
    apply core_arithmetic_eq_lem_3450
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma core_arithmetic_eq_lem_11792 (h_subset_hyp_210 : MatrixLinearNs118) (L : List (Fin (d + 2))) (i : Fin (d + 2)) :
    coreArithmeticDef_2112 (L ++ [i]) = coreArithmeticDef_2112 L + matrix_linear_eq_lem_192 L.getLast? (some i) := by
  rw [(h_subset_hyp_210 (d + 2)).2.1 L [i]]
  rw [List.head?_cons, show coreArithmeticDef_2112 [i] = 0 from rfl, add_zero]

private lemma core_arithmetic_prop_lem_3312 (hN : DyadicSignedPlaquetteExpansion) (hw : IsCombinatoricsGraphMemPred) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))} (hc : IsCoreArithmeticIffPred30 a b ε E ψ) {w : V} {t : Order.CoreArithmeticNs212 (d + 2)}
    (ht : t ∈ core_arithmetic_prop_lem_12 {a, b}) : IsCoreArithmeticExistsPred196 a b (coreArithmeticDef_688 ε 1 w t).head? (coreArithmeticDef_688 E ψ w t).head? := by
  by_cases h : derivDef_8 ε w t = 1
  · rw [(core_arithmetic_iff_lem_862 hN (core_arithmetic_eq_lem_12548 ε) ht).mpr h, (core_arithmetic_iff_lem_862 hN hc ht).mpr h]
    exact Or.inl ⟨rfl, fun x hx => by cases hx⟩
  · rcases hr : coreArithmeticDef_688 ε 1 w t with _ | ⟨p, L⟩
    · exact absurd ((core_arithmetic_iff_lem_862 hN (core_arithmetic_eq_lem_12548 ε) ht).mp hr) h
    rcases hr' : coreArithmeticDef_688 E ψ w t with _ | ⟨q, L'⟩
    · exact absurd ((core_arithmetic_iff_lem_862 hN hc ht).mp hr') h
    refine Or.inr ⟨p, q, rfl, rfl, core_arithmetic_mem_lem_888 hw (core_arithmetic_eq_lem_12548 ε) ht p (by rw [hr]; simp),
      core_arithmetic_mem_lem_888 hw hc ht q (by rw [hr']; simp)⟩

private lemma core_arithmetic_prop_lem_2112 (hN : DyadicSignedPlaquetteExpansion) (hw : IsCombinatoricsGraphMemPred) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))} (hc : IsCoreArithmeticIffPred30 a b ε E ψ) {v : V} {g : Order.CoreArithmeticNs212 (d + 2)}
    {s : List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2))} {w : V} {t : Order.CoreArithmeticNs212 (d + 2)} (hB : ConvexMeasureNs98 a b ε v g s w t) :
    IsCoreArithmeticExistsPred196 a b (absDef_72 ε 1 s ++ coreArithmeticDef_688 ε 1 w t).getLast? (absDef_72 E ψ s ++ coreArithmeticDef_688 E ψ w t).getLast? := by
  have ht := hB.1
  by_cases h : derivDef_8 ε w t = 1
  · rw [(core_arithmetic_iff_lem_862 hN (core_arithmetic_eq_lem_12548 ε) ht).mpr h, (core_arithmetic_iff_lem_862 hN hc ht).mpr h, List.append_nil,
      List.append_nil, core_arithmetic_eq_lem_24478, core_arithmetic_eq_lem_24478]
    refine Or.inl ⟨rfl, fun x hx => ?_⟩
    cases s with
    | nil => cases hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  · have h1 : coreArithmeticDef_688 ε 1 w t ≠ [] := fun h' => h ((core_arithmetic_iff_lem_862 hN (core_arithmetic_eq_lem_12548 ε) ht).mp h')
    have h2 : coreArithmeticDef_688 E ψ w t ≠ [] := fun h' => h ((core_arithmetic_iff_lem_862 hN hc ht).mp h')
    rw [List.getLast?_append_of_ne_nil _ h1, List.getLast?_append_of_ne_nil _ h2,
      List.getLast?_eq_some_getLast h1, List.getLast?_eq_some_getLast h2]
    exact Or.inr ⟨_, _, rfl, rfl, core_arithmetic_mem_lem_888 hw (core_arithmetic_eq_lem_12548 ε) ht _ (List.getLast_mem h1),
      core_arithmetic_mem_lem_888 hw hc ht _ (List.getLast_mem h2)⟩

private lemma core_arithmetic_eq_lem_21956 (hw : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) (l m : List (Fin (d + 2))) (v : V) :
    IsAbsPropPred62 a b ε u v (l ++ m) = IsAbsPropPred62 a b ε u v l + IsAbsPropPred62 a b ε u (combinatoricsGraphDef_16 ε v (abs_sum_exists_of_deg_lem l)) m := by
  induction l generalizing v with
  | nil => simp [IsAbsPropPred62, abs_sum_exists_of_deg_lem, core_arithmetic_eq_lem_11000 hw]
  | cons i l ih =>
    rw [List.cons_append]
    simp only [IsAbsPropPred62]
    rw [ih, matrix_linear_prop_lem_332, core_arithmetic_eq_lem_20422 hw, core_arithmetic_mem_lem_1068 hw]
    ring

end Cut

section Main
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

private lemma core_arithmetic_eq_lem_8898 (h_subset_hyp_210 : MatrixLinearNs118) (hab : (b : ℕ) = a + 1) {L L' : List (Fin (d + 2))} {i : Fin (d + 2)}
    (h : IsCoreArithmeticExistsPred196 a b L.getLast? L'.getLast?) (hia : i ≠ a) (hib : i ≠ b) :
    coreArithmeticDef_2112 (L' ++ [i]) - coreArithmeticDef_2112 (L ++ [i]) = coreArithmeticDef_2112 L' - coreArithmeticDef_2112 L := by
  rw [core_arithmetic_eq_lem_11792 h_subset_hyp_210, core_arithmetic_eq_lem_11792 h_subset_hyp_210,
    core_arithmetic_eq_lem_23052 hab h (fun x hx => by cases hx; exact ⟨hia, hib⟩)]
  ring

private lemma core_arithmetic_prop_lem_322 (hN : DyadicSignedPlaquetteExpansion) (hw : IsCombinatoricsGraphMemPred) (h_subset_hyp_210 : MatrixLinearNs118) (hab : (b : ℕ) = a + 1)
    (hc : IsCoreArithmeticIffPred30 a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ core_arithmetic_prop_lem_12 {a, b}, coreArithmeticDef_330 (derivDef_8 ε' w (φ t)) = coreArithmeticDef_330 (derivDef_8 ε w t) + u (combinatoricsGraphDef_16 ε w t) - u w)
    {v : V} {g : Order.CoreArithmeticNs212 (d + 2)} {s : List (V × Order.CoreArithmeticNs212 (d + 2) × Fin (d + 2))} {w : V}
    {t : Order.CoreArithmeticNs212 (d + 2)} (hB : ConvexMeasureNs98 a b ε v g s w t) {i : Fin (d + 2)} (hi : i = a ∨ i = b) :
    coreArithmeticDef_2112 (absDef_72 ε' φ s ++ coreArithmeticDef_688 ε' φ w (t * gen i)) - coreArithmeticDef_2112 (absDef_72 ε 1 s ++ coreArithmeticDef_688 ε 1 w (t * gen i)) =
      coreArithmeticDef_2112 (absDef_72 ε' φ s ++ coreArithmeticDef_688 ε' φ w t) - coreArithmeticDef_2112 (absDef_72 ε 1 s ++ coreArithmeticDef_688 ε 1 w t) +
        (u (matrix_lt_lem (ε i) (combinatoricsGraphDef_16 ε w t)) - u (combinatoricsGraphDef_16 ε w t)) := by
  have hout : IsCoreArithmeticNePred6 a b (absDef_72 ε 1 s).getLast? := by
    rw [core_arithmetic_eq_lem_24478]
    intro x hx
    cases s with
    | nil => simp at hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  have hti : t * gen i ∈ core_arithmetic_prop_lem_12 {a, b} :=
    mul_mem hB.1 (Subgroup.subset_closure ⟨i, by rcases hi with rfl | rfl <;> simp, rfl⟩)
  have hl : (absDef_72 ε' φ s).getLast? = (absDef_72 ε 1 s).getLast? := by rw [core_arithmetic_eq_lem_24478, core_arithmetic_eq_lem_24478]
  have core_arithmetic_eq_lem_1284 : ∀ t', coreArithmeticDef_2112 (coreArithmeticDef_688 ε 1 w t') = coreArithmeticDef_330 (derivDef_8 ε w t') := fun t' => rfl
  have polynomial_rings_eq_lem_2624 : ∀ t', coreArithmeticDef_2112 (coreArithmeticDef_688 ε' φ w t') = coreArithmeticDef_330 (derivDef_8 ε' w (φ t')) := fun t' => rfl
  have hsplit : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))) (t' : Order.CoreArithmeticNs212 (d + 2)),
      coreArithmeticDef_2112 (absDef_72 E ψ s ++ coreArithmeticDef_688 E ψ w t') = coreArithmeticDef_2112 (absDef_72 E ψ s) + matrix_linear_eq_lem_192 (absDef_72 E ψ s).getLast? (coreArithmeticDef_688 E ψ w t').head? +
        coreArithmeticDef_2112 (coreArithmeticDef_688 E ψ w t') := fun E ψ t' => (h_subset_hyp_210 (d + 2)).2.1 _ _
  rw [hsplit, hsplit, hsplit, hsplit, hl,
    ← core_arithmetic_eq_lem_16652 hab hout (core_arithmetic_prop_lem_3312 hN hw hc hti), ← core_arithmetic_eq_lem_16652 hab hout (core_arithmetic_prop_lem_3312 hN hw hc hB.1),
    core_arithmetic_eq_lem_1284, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624, polynomial_rings_eq_lem_2624, hu w _ hti, hu w _ hB.1, core_arithmetic_eq_lem_20422 hw, core_arithmetic_mem_lem_1068 hw]
  ring

private lemma deriv_exists_of_mvpoly_poly_lem_14 (hN : DyadicSignedPlaquetteExpansion) (hw : IsCombinatoricsGraphMemPred) (h_subset_hyp_210 : MatrixLinearNs118) (hab : (b : ℕ) = a + 1)
    (hc : IsCoreArithmeticIffPred30 a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ core_arithmetic_prop_lem_12 {a, b}, coreArithmeticDef_330 (derivDef_8 ε' w (φ t)) = coreArithmeticDef_330 (derivDef_8 ε w t) + u (combinatoricsGraphDef_16 ε w t) - u w)
    (v : V) (l : List (Fin (d + 2))) : ∃ s w t, ConvexMeasureNs98 a b ε v (abs_sum_exists_of_deg_lem l) s w t ∧ IsCoreArithmeticPropPred74 ε 1 v (abs_sum_exists_of_deg_lem l) s w t ∧
      IsCoreArithmeticPropPred74 ε' φ v (abs_sum_exists_of_deg_lem l) s w t ∧
      coreArithmeticDef_2112 (absDef_72 ε' φ s ++ coreArithmeticDef_688 ε' φ w t) - coreArithmeticDef_2112 (absDef_72 ε 1 s ++ coreArithmeticDef_688 ε 1 w t) = IsAbsPropPred62 a b ε u v l := by
  induction l using List.reverseRecOn with
  | nil =>
    have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))), coreArithmeticDef_688 E ψ v 1 = [] := by
      intro E ψ
      simp [coreArithmeticDef_688, core_arithmetic_eq_lem_6592 hw, core_arithmetic_eq_lem_11620 hN]
    refine ⟨[], v, 1, ⟨one_mem _, by simp, rfl, by simp [abs_sum_exists_of_deg_lem]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [absDef_72, hr, abs_sum_exists_of_deg_lem, core_arithmetic_eq_lem_6592 hw]
    · simp [absDef_72, hr, PolynomialRingsNs6]
    · simp [absDef_72, hr, abs_sum_exists_of_deg_lem, core_arithmetic_eq_lem_6592 hw]
    · simp [absDef_72, hr, PolynomialRingsNs6]
    · simp [absDef_72, hr, IsAbsPropPred62, coreArithmeticDef_2112]
  | append_singleton l i ih =>
    obtain ⟨s, w, t, hB, val_fld_2938, val_fld_4718, hT⟩ := ih
    have h_step_hyp_38392 : abs_sum_exists_of_deg_lem (l ++ [i]) = abs_sum_exists_of_deg_lem l * gen i := by rw [core_arithmetic_eq_lem_20256]; simp [abs_sum_exists_of_deg_lem]
    have h_step_hyp_24056 : IsAbsPropPred62 a b ε u v (l ++ [i]) = IsAbsPropPred62 a b ε u v l +
        (if i = a ∨ i = b then u (matrix_lt_lem (ε i) (combinatoricsGraphDef_16 ε w t)) - u (combinatoricsGraphDef_16 ε w t) else 0) := by
      rw [core_arithmetic_eq_lem_21956 hw, hB.2.2.2]
      simp [IsAbsPropPred62]
    rw [h_step_hyp_38392, h_step_hyp_24056]
    by_cases hi : i = a ∨ i = b
    · refine ⟨s, w, t * gen i, core_arithmetic_eq_lem_22306 hw hB hi, core_arithmetic_eq_lem_8346 hN hw (core_arithmetic_eq_lem_12548 ε) hB val_fld_2938 hi,
        core_arithmetic_eq_lem_8346 hN hw hc hB val_fld_4718 hi, ?_⟩
      rw [core_arithmetic_prop_lem_322 hN hw h_subset_hyp_210 hab hc u hu hB hi, hT]
      simp only [hi, ↓reduceIte]
    simp only [hi, ↓reduceIte, add_zero]
    have hia : i ≠ a := fun h => hi (Or.inl h)
    have hib : i ≠ b := fun h => hi (Or.inr h)
    by_cases hy : combinatoricsGraphDef_16 ε w t ∈ ε i
    · by_cases hp : derivDef_8 ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i
      · obtain ⟨h1, hs⟩ := hp
        cases s with
        | nil => simp at hs
        | cons e s₀ =>
          obtain ⟨w₀, t₀, x⟩ := e
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hs
          subst hs
          have hB' := core_arithmetic_prop_lem_3524 hw hB h1 rfl
          refine ⟨s₀, w₀, t₀, hB', core_arithmetic_prop_lem_2822 hN hw (core_arithmetic_eq_lem_12548 ε) hB val_fld_2938 hia hib hy h1 rfl,
            core_arithmetic_prop_lem_2822 hN hw hc hB val_fld_4718 hia hib hy h1 rfl, ?_⟩
          rw [← hT, absDef_72, absDef_72, (core_arithmetic_iff_lem_862 hN (core_arithmetic_eq_lem_12548 ε) hB.1).2 h1, (core_arithmetic_iff_lem_862 hN hc hB.1).2 h1,
            List.append_nil, List.append_nil, core_arithmetic_eq_lem_8898 h_subset_hyp_210 hab (core_arithmetic_prop_lem_2112 hN hw hc hB') hia hib]
      · refine ⟨(w, t, i) :: s, matrix_lt_lem (ε i) (combinatoricsGraphDef_16 ε w t), 1, core_arithmetic_prop_lem_1078 hw hB hia hib,
          core_arithmetic_prop_lem_3318 hN hw (core_arithmetic_eq_lem_12548 ε) hB val_fld_2938 hia hib hy hp, core_arithmetic_prop_lem_3318 hN hw hc hB val_fld_4718 hia hib hy hp, ?_⟩
        have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))) (w' : V), coreArithmeticDef_688 E ψ w' 1 = [] := by
          intro E ψ w'
          simp [coreArithmeticDef_688, core_arithmetic_eq_lem_6592 hw, core_arithmetic_eq_lem_11620 hN]
        rw [← hT, absDef_72, absDef_72, hr, hr, List.append_nil, List.append_nil,
          core_arithmetic_eq_lem_8898 h_subset_hyp_210 hab (core_arithmetic_prop_lem_2112 hN hw hc hB) hia hib]
    · exact ⟨s, w, t, core_arithmetic_ne_lem_138 hw hB hy, core_arithmetic_eq_lem_9310 hw (core_arithmetic_eq_lem_12548 ε) hB val_fld_2938 hia hib hy,
        core_arithmetic_eq_lem_9310 hw hc hB val_fld_4718 hia hib hy, hT⟩

end Main

theorem core_arithmetic_eq_lem_16862 : IsCoreArithmeticEqPred1878 := by
  intro hN h_subset_hyp_210 hS hw hSB d V _ _ ε a b φ ε' hφ hb ha ho
  obtain ⟨u, hu⟩ := hSB d V ε a b φ ε' hφ hb ha
  have hab : (b : ℕ) = a + 1 := hφ.1
  have h_step_hyp_33272 := core_arithmetic_eq_lem_3788 hN hw hφ hb ha ho
  have hle : core_arithmetic_prop_lem_12 {a, b} ≤ (core_arithmetic_prop_lem_12 {a, b}).comap φ.toMonoidHom := by
    rw [core_arithmetic_prop_lem_12, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hga : gen a ∈ core_arithmetic_prop_lem_12 {a, b} := Subgroup.subset_closure ⟨a, by simp, rfl⟩
    have hgb : gen b ∈ core_arithmetic_prop_lem_12 {a, b} := Subgroup.subset_closure ⟨b, by simp, rfl⟩
    rcases hx with rfl | rfl
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.1]
      exact hgb
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.2.1]
      exact mul_mem (mul_mem hgb hga) hgb
  have hc : IsCoreArithmeticIffPred30 a b ε ε' φ :=
    ⟨h_step_hyp_33272, fun t ht => hle ht, fun x h1 h2 => ⟨hφ.2.2.2 x h1 h2, ho x h1 h2⟩, fun w t ht => (hu w t ht).2.1⟩
  have h_lin_indep_hyp_34 : ∀ w, ∀ t ∈ core_arithmetic_prop_lem_12 {a, b}, coreArithmeticDef_330 (derivDef_8 ε' w (φ t)) = coreArithmeticDef_330 (derivDef_8 ε w t) + u (combinatoricsGraphDef_16 ε w t) - u w :=
    fun w t ht => (hu w t ht).2.2
  have hD : ∀ v l, coreArithmeticDef_330 (derivDef_8 ε' v (φ (abs_sum_exists_of_deg_lem l))) - coreArithmeticDef_330 (derivDef_8 ε v (abs_sum_exists_of_deg_lem l)) = IsAbsPropPred62 a b ε u v l := by
    intro v l
    obtain ⟨s, w, t, -, val_fld_2938, val_fld_4718, hT⟩ := deriv_exists_of_mvpoly_poly_lem_14 hN hw h_subset_hyp_210 hab hc u h_lin_indep_hyp_34 v l
    have h1 := val_fld_2938.1
    simp only [MulAut.one_apply] at h1
    rw [val_fld_4718.1, h1, core_arithmetic_eq_lem_14924 hN val_fld_4718.2, core_arithmetic_eq_lem_14924 hN val_fld_2938.2, hT]
  have matrix_linear_le_lem_796 : ∀ v g, (derivDef_8 ε' v (φ g) = 1 ↔ derivDef_8 ε v g = 1) := by
    intro v g
    obtain ⟨s, w, t, hB, val_fld_2938, val_fld_4718, -⟩ := deriv_exists_of_mvpoly_poly_lem_14 hN hw h_subset_hyp_210 hab hc u h_lin_indep_hyp_34 v (sum_exists_of_lin_indep_lem g)
    rw [(core_arithmetic_eq_lem_19626 hN g).2] at hB val_fld_2938 val_fld_4718
    have key : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))), IsCoreArithmeticIffPred30 a b ε E ψ →
        IsCoreArithmeticPropPred74 E ψ v g s w t → (derivDef_8 E v (ψ g) = 1 ↔ s = [] ∧ derivDef_8 ε w t = 1) := by
      intro E ψ hc' hG
      rw [hG.1, ← core_arithmetic_iff_lem_84 E ψ s, ← core_arithmetic_iff_lem_862 hN hc' hB.1, ← List.append_eq_nil_iff]
      exact ⟨core_arithmetic_eq_lem_946 hN hG.2, fun h => by rw [h]; simp [abs_sum_exists_of_deg_lem]⟩
    have linear_recurrence_eq_lem_486 := key ε 1 (core_arithmetic_eq_lem_12548 ε) val_fld_2938
    simp only [MulAut.one_apply] at linear_recurrence_eq_lem_486
    rw [key ε' φ hc val_fld_4718, linear_recurrence_eq_lem_486]
  refine ⟨?_, fun v g => ⟨h_step_hyp_33272 v g, matrix_linear_le_lem_796 v g, fun h => ?_⟩⟩
  · rw [((hS (d + 2) a b).2 φ hφ).1 Finset.univ (fun _ => Finset.mem_univ _), Finset.map_univ_equiv]
  · have e1 : derivDef_8 ε v h = derivDef_8 ε v g * derivDef_8 ε (combinatoricsGraphDef_16 ε v g) (g⁻¹ * h) := by
      rw [← convex_measure_eq_of_diff_lem hw, mul_inv_cancel_left]
    have e2 : derivDef_8 ε' v (φ h) = derivDef_8 ε' v (φ g) * derivDef_8 ε' (combinatoricsGraphDef_16 ε v g) (φ (g⁻¹ * h)) := by
      rw [← h_step_hyp_33272 v g, ← convex_measure_eq_of_diff_lem hw, ← map_mul, mul_inv_cancel_left]
    have m1 : (derivDef_8 ε v g)⁻¹ * derivDef_8 ε v h = derivDef_8 ε (combinatoricsGraphDef_16 ε v g) (g⁻¹ * h) := by
      rw [e1, inv_mul_cancel_left]
    have log_sum_prod_exists_lem : (derivDef_8 ε' v (φ g))⁻¹ * derivDef_8 ε' v (φ h) = derivDef_8 ε' (combinatoricsGraphDef_16 ε v g) (φ (g⁻¹ * h)) := by
      rw [e2, inv_mul_cancel_left]
    unfold coreArithmeticDef_2784
    rw [m1, log_sum_prod_exists_lem]
    have Dg := hD v (sum_exists_of_lin_indep_lem g)
    have idealDerivDef_2 := hD (combinatoricsGraphDef_16 ε v g) (sum_exists_of_lin_indep_lem (g⁻¹ * h))
    have contDerivSumDef := hD v (sum_exists_of_lin_indep_lem g ++ sum_exists_of_lin_indep_lem (g⁻¹ * h))
    rw [(core_arithmetic_eq_lem_19626 hN g).2] at Dg
    rw [(core_arithmetic_eq_lem_19626 hN (g⁻¹ * h)).2] at idealDerivDef_2
    rw [core_arithmetic_eq_lem_21956 hw, core_arithmetic_eq_lem_20256, (core_arithmetic_eq_lem_19626 hN g).2, (core_arithmetic_eq_lem_19626 hN (g⁻¹ * h)).2, mul_inv_cancel_left] at contDerivSumDef
    linarith

end Arithmetic2.MilnorWood.CoreArithmeticNs52
