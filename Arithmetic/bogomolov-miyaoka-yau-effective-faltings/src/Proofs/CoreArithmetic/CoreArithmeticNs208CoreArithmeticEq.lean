import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs826.CoreArithmeticNs208
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52

variable {d : ℕ}

private lemma core_arithmetic_eq_lem_5416 (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

private lemma core_arithmetic_eq_lem_6164 (x : Fin d) (g : CoreArithmeticNs212 d) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, core_arithmetic_eq_lem_5416, one_mul]

private lemma core_arithmetic_ne_lem_70 : abs_sum_exists_of_deg_lem ([] : List (Fin d)) = 1 := by simp [abs_sum_exists_of_deg_lem]

private lemma matrix_linear_prop_lem_332 (x : Fin d) (l : List (Fin d)) : abs_sum_exists_of_deg_lem (x :: l) = gen x * abs_sum_exists_of_deg_lem l := by
  simp [abs_sum_exists_of_deg_lem]

private lemma core_arithmetic_eq_lem_20256 (l m : List (Fin d)) : abs_sum_exists_of_deg_lem (l ++ m) = abs_sum_exists_of_deg_lem l * abs_sum_exists_of_deg_lem m := by
  simp [abs_sum_exists_of_deg_lem]

private lemma core_arithmetic_eq_lem_17008 (x : Fin d) (l : List (Fin d)) :
    coreArithmeticDef_2112 (x :: l) = matrix_linear_eq_lem_192 (some x) l.head? + coreArithmeticDef_2112 l := by
  cases l <;> rfl

private def wittSubspaceDef_10 (a b i : Fin d) : Fin d := if i = a then b else a

private def coreArithmeticDef_1324 (b : Fin d) (o : Option (Fin d)) : ℤ := if o = some b then 1 else 0

private lemma core_arithmetic_eq_zero_lem_300 (b : Fin d) : coreArithmeticDef_1324 b (some b) = 1 := by simp [coreArithmeticDef_1324]

private lemma core_arithmetic_eq_zero_lem_108 {a b : Fin d} (h : a ≠ b) : coreArithmeticDef_1324 b (some a) = 0 := by
  simp [coreArithmeticDef_1324, h]

private lemma core_arithmetic_ne_lem_148 (a b : Fin d) : wittSubspaceDef_10 a b a = b := by simp [wittSubspaceDef_10]

private lemma core_arithmetic_eq_lem_15282 {a b : Fin d} (h : a ≠ b) : wittSubspaceDef_10 a b b = a := by
  simp [wittSubspaceDef_10, Ne.symm h]

private lemma core_arithmetic_eq_lem_23434 {a b : Fin d} (hab : (b : ℕ) = a + 1) : matrix_linear_eq_lem_192 (some a) (some b) = 1 := by
  show Int.sign (((b : ℕ) : ℤ) - (a : ℕ)) = 1
  rw [hab]; push_cast; simp

private lemma core_arithmetic_mem_lem_858 {a b : Fin d} (hab : (b : ℕ) = a + 1) : matrix_linear_eq_lem_192 (some b) (some a) = -1 := by
  show Int.sign (((a : ℕ) : ℤ) - (b : ℕ)) = -1
  rw [hab]; push_cast; simp

private lemma core_arithmetic_eq_lem_18952 {a b : Fin d} (hab : (b : ℕ) = a + 1) (l : List (Fin d)) (h : PolynomialRingsNs6 l)
    (hp : ∀ i ∈ l, i = a ∨ i = b) : coreArithmeticDef_2112 l = coreArithmeticDef_1324 b l.getLast? - coreArithmeticDef_1324 b l.head? := by
  have coeff_ne_zero_of_val_lem : a ≠ b := fun e => by rw [e] at hab; omega
  induction l with
  | nil => simp [coreArithmeticDef_2112, coreArithmeticDef_1324]
  | cons x t ih =>
    cases t with
    | nil => simp [coreArithmeticDef_2112, coreArithmeticDef_1324]
    | cons y l =>
      have h' := List.isChain_cons_cons.mp h
      rw [core_arithmetic_eq_lem_17008, ih h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))]
      simp only [List.head?_cons, List.getLast?_cons_cons]
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [core_arithmetic_eq_lem_23434 hab, core_arithmetic_eq_zero_lem_300, core_arithmetic_eq_zero_lem_108 coeff_ne_zero_of_val_lem]; ring
      · rw [core_arithmetic_mem_lem_858 hab, core_arithmetic_eq_zero_lem_300, core_arithmetic_eq_zero_lem_108 coeff_ne_zero_of_val_lem]; ring
      · exact absurd rfl h'.1

private lemma core_arithmetic_eq_of_abs_lem_54 {a b : Fin d} (coeff_ne_zero_of_val_lem : a ≠ b) : ∀ l : List (Fin d), PolynomialRingsNs6 l → (∀ i ∈ l, i = a ∨ i = b) →
    PolynomialRingsNs6 (l.map (wittSubspaceDef_10 a b))
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | x :: y :: l, h, hp => by
      have h' := List.isChain_cons_cons.mp h
      have ih := core_arithmetic_eq_of_abs_lem_54 coeff_ne_zero_of_val_lem (y :: l) h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      rw [List.map_cons] at ih ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [core_arithmetic_ne_lem_148, core_arithmetic_eq_lem_15282 coeff_ne_zero_of_val_lem]; exact Ne.symm coeff_ne_zero_of_val_lem
      · rw [core_arithmetic_ne_lem_148, core_arithmetic_eq_lem_15282 coeff_ne_zero_of_val_lem]; exact coeff_ne_zero_of_val_lem
      · exact absurd rfl h'.1

private lemma core_arithmetic_mem_lem_260 {a b : Fin d} (coeff_ne_zero_of_val_lem : a ≠ b) (l : List (Fin d)) (hp : ∀ i ∈ l, i = a ∨ i = b) :
    ∀ i ∈ l.map (wittSubspaceDef_10 a b), i = a ∨ i = b := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rcases hp j hj with h | h <;> rw [h]
  · rw [core_arithmetic_ne_lem_148]; exact Or.inr rfl
  · rw [core_arithmetic_eq_lem_15282 coeff_ne_zero_of_val_lem]; exact Or.inl rfl

private lemma core_arithmetic_eq_of_abs_lem_44 {a b : Fin d} (coeff_ne_zero_of_val_lem : a ≠ b) (φ : MulAut (CoreArithmeticNs212 d)) (ha : φ (gen a) = gen b)
    (hb : φ (gen b) = gen b * gen a * gen b) : ∀ l : List (Fin d), (∀ i ∈ l, i = a ∨ i = b) →
    gen b * φ (abs_sum_exists_of_deg_lem l) * gen b = abs_sum_exists_of_deg_lem (l.map (wittSubspaceDef_10 a b))
  | [], _ => by simp [core_arithmetic_ne_lem_70, core_arithmetic_eq_lem_5416]
  | x :: l, hp => by
      have hx : gen b * φ (gen x) * gen b = gen (wittSubspaceDef_10 a b x) := by
        rcases hp x (by simp) with h | h <;> rw [h]
        · rw [ha, core_arithmetic_ne_lem_148, mul_assoc, core_arithmetic_eq_lem_6164]
        · rw [hb, core_arithmetic_eq_lem_15282 coeff_ne_zero_of_val_lem]; simp only [mul_assoc, core_arithmetic_eq_lem_6164, core_arithmetic_eq_lem_5416, mul_one]
      rw [matrix_linear_prop_lem_332, map_mul, List.map_cons, matrix_linear_prop_lem_332,
        ← core_arithmetic_eq_of_abs_lem_44 coeff_ne_zero_of_val_lem φ ha hb l (fun i hi => hp i (List.mem_cons_of_mem _ hi)), ← hx]
      simp only [mul_assoc, core_arithmetic_eq_lem_6164]

theorem core_arithmetic_ne_lem_182 (hN : DyadicSignedPlaquetteExpansion) (hB : MatrixLinearNs118) {a b : Fin d}
    (φ : MulAut (Order.CoreArithmeticNs212 d)) (hφ : IsCoreArithmeticEqPred504 a b φ) (x : Order.CoreArithmeticNs212 d) (hl : ∀ i ∈ sum_exists_of_lin_indep_lem x, i = a ∨ i = b) :
    ((sum_exists_of_lin_indep_lem x).head? = some b → coreArithmeticDef_330 (gen b * φ x) = coreArithmeticDef_330 x + 1 ∧ gen b * φ x ≠ 1) ∧
    ((sum_exists_of_lin_indep_lem x).getLast? = some b → coreArithmeticDef_330 (φ x * gen b) = coreArithmeticDef_330 x - 1 ∧ φ x * gen b ≠ 1) ∧
    ((sum_exists_of_lin_indep_lem x).head? = some b → (sum_exists_of_lin_indep_lem x).getLast? = some b →
      coreArithmeticDef_330 (gen b * φ x * gen b) = coreArithmeticDef_330 x ∧ gen b * φ x * gen b ≠ 1) := by
  obtain ⟨hab, ha, hb, -⟩ := hφ
  have coeff_ne_zero_of_val_lem : a ≠ b := fun e => by rw [e] at hab; omega
  have hspec : PolynomialRingsNs6 (sum_exists_of_lin_indep_lem x) ∧ abs_sum_exists_of_deg_lem (sum_exists_of_lin_indep_lem x) = x := Classical.epsilon_spec (hN d x).exists
  have hwx : coreArithmeticDef_330 x = coreArithmeticDef_2112 (sum_exists_of_lin_indep_lem x) := rfl
  generalize sum_exists_of_lin_indep_lem x = r at hspec hwx hl
  obtain ⟨hr, hx⟩ := hspec
  have h_lin_indep_hyp_34 : ∀ l, PolynomialRingsNs6 l → (∀ i ∈ l, i = a ∨ i = b) →
      coreArithmeticDef_330 (abs_sum_exists_of_deg_lem l) = coreArithmeticDef_1324 b l.getLast? - coreArithmeticDef_1324 b l.head? := fun l h hp => by
    rw [(hB d).1 l h, core_arithmetic_eq_lem_18952 hab l h hp]
  have matrix_linear_le_lem_796 : ∀ l : List (Fin d), PolynomialRingsNs6 l → abs_sum_exists_of_deg_lem l = 1 → l = [] := fun l h hw =>
    (hN d 1).unique ⟨h, hw⟩ ⟨List.isChain_nil, core_arithmetic_ne_lem_70⟩
  have hconj : gen b * φ x * gen b = abs_sum_exists_of_deg_lem (r.map (wittSubspaceDef_10 a b)) := by rw [← hx]; exact core_arithmetic_eq_of_abs_lem_44 coeff_ne_zero_of_val_lem φ ha hb r hl
  rw [hwx, core_arithmetic_eq_lem_18952 hab r hr hl]
  have hy1 : gen b * φ x = abs_sum_exists_of_deg_lem (r.map (wittSubspaceDef_10 a b)) * gen b := by
    rw [← hconj, mul_assoc _ (gen b) (gen b), core_arithmetic_eq_lem_5416, mul_one]
  have hy2 : φ x * gen b = gen b * abs_sum_exists_of_deg_lem (r.map (wittSubspaceDef_10 a b)) := by
    rw [← hconj]; simp only [mul_assoc, core_arithmetic_eq_lem_6164]
  have h_le_hyp_10594 := core_arithmetic_eq_of_abs_lem_54 coeff_ne_zero_of_val_lem r hr hl
  have hmp := core_arithmetic_mem_lem_260 coeff_ne_zero_of_val_lem r hl
  refine ⟨fun hh => ?_, fun hl' => ?_, fun hh hl' => ?_⟩
  · rw [hy1]
    rcases hlast : r.getLast? with _ | z
    · rw [List.getLast?_eq_none_iff] at hlast; simp [hlast] at hh
    obtain ⟨abelianHeightsDef_526, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr0 : abelianHeightsDef_526 ≠ [] := by rintro rfl; simp at hh; exact coeff_ne_zero_of_val_lem hh
      have hc := List.isChain_append.mp hr
      have hp0 : ∀ i ∈ abelianHeightsDef_526, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have h_step_hyp_37658 : abelianHeightsDef_526.getLast? = some b := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr0)
        rw [hw]
        rcases hp0 w (List.mem_of_getLast? hw) with e | e
        · exact absurd e (hc.2.2 w (by simp [hw]) z (by simp))
        · rw [e]
      have h_step_hyp_7308 : abelianHeightsDef_526.head? = some b := by
        cases abelianHeightsDef_526 with
        | nil => exact absurd rfl hr0
        | cons w t => simpa using hh
      rw [List.map_append, core_arithmetic_eq_lem_20256, List.map_singleton, core_arithmetic_ne_lem_148, mul_assoc, matrix_linear_prop_lem_332, core_arithmetic_ne_lem_70,
        mul_one, core_arithmetic_eq_lem_5416, mul_one]
      have hm0 := core_arithmetic_eq_of_abs_lem_54 coeff_ne_zero_of_val_lem abelianHeightsDef_526 hc.1 hp0
      refine ⟨?_, fun e => ?_⟩
      · rw [h_lin_indep_hyp_34 _ hm0 (core_arithmetic_mem_lem_260 coeff_ne_zero_of_val_lem abelianHeightsDef_526 hp0), List.getLast?_map, List.head?_map, h_step_hyp_37658, h_step_hyp_7308]
        simp only [hh, Option.map_some, core_arithmetic_eq_lem_15282 coeff_ne_zero_of_val_lem, core_arithmetic_eq_zero_lem_300, core_arithmetic_eq_zero_lem_108 coeff_ne_zero_of_val_lem]
        norm_num
      · exact (List.map_eq_nil_iff.mp (matrix_linear_le_lem_796 _ hm0 e)) |> hr0
    ·
      have h_step_hyp_26672 : PolynomialRingsNs6 ((abelianHeightsDef_526 ++ [z]).map (wittSubspaceDef_10 a z) ++ [z]) := by
        refine List.isChain_append.mpr ⟨h_le_hyp_10594, List.isChain_singleton _, fun p hp q hq => ?_⟩
        rw [List.getLast?_map, hlast] at hp
        simp only [Option.map_some, core_arithmetic_eq_lem_15282 coeff_ne_zero_of_val_lem, Option.mem_def, Option.some.injEq] at hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        rw [← hp, ← hq]; exact coeff_ne_zero_of_val_lem
      have hw := h_lin_indep_hyp_34 _ h_step_hyp_26672 (fun i hi => by
        rcases List.mem_append.mp hi with h | h
        · exact hmp i h
        · exact Or.inr (List.mem_singleton.mp h))
      rw [core_arithmetic_eq_lem_20256, matrix_linear_prop_lem_332, core_arithmetic_ne_lem_70, mul_one] at hw
      refine ⟨?_, fun e => ?_⟩
      · rw [hw]
        simp only [hh, List.getLast?_concat, List.head?_append, List.head?_map, Option.map_some,
          core_arithmetic_eq_lem_15282 coeff_ne_zero_of_val_lem, Option.some_or, core_arithmetic_eq_zero_lem_300, core_arithmetic_eq_zero_lem_108 coeff_ne_zero_of_val_lem]
        norm_num
      · have e' : abs_sum_exists_of_deg_lem ((abelianHeightsDef_526 ++ [z]).map (wittSubspaceDef_10 a z) ++ [z]) = 1 := by
          rw [core_arithmetic_eq_lem_20256, matrix_linear_prop_lem_332, core_arithmetic_ne_lem_70, mul_one]; exact e
        simpa using matrix_linear_le_lem_796 _ h_step_hyp_26672 e'
  · rw [hy2]
    rcases hhead : r.head? with _ | z
    · rw [List.head?_eq_none_iff] at hhead; simp [hhead] at hl'
    obtain ⟨r1, rfl⟩ := List.head?_eq_some_iff.mp hhead
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr1 : r1 ≠ [] := by rintro rfl; simp at hl'; exact coeff_ne_zero_of_val_lem hl'
      have hc := List.isChain_cons.mp hr
      have hp1 : ∀ i ∈ r1, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have h_step_hyp_7966 : r1.head? = some b := by
        cases r1 with
        | nil => exact absurd rfl hr1
        | cons w t =>
          rcases hp1 w (by simp) with e | e
          · exact absurd e.symm (hc.1 w (by simp))
          · rw [e]; rfl
      have h_step_hyp_30362 : r1.getLast? = some b := by
        rw [List.getLast?_cons] at hl'
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr1)
        rw [hw] at hl' ⊢; simpa using hl'
      rw [List.map_cons, core_arithmetic_ne_lem_148, matrix_linear_prop_lem_332, core_arithmetic_eq_lem_6164]
      have hm1 := core_arithmetic_eq_of_abs_lem_54 coeff_ne_zero_of_val_lem r1 hc.2 hp1
      refine ⟨?_, fun e => ?_⟩
      · rw [h_lin_indep_hyp_34 _ hm1 (core_arithmetic_mem_lem_260 coeff_ne_zero_of_val_lem r1 hp1), List.getLast?_map, List.head?_map, h_step_hyp_30362, h_step_hyp_7966]
        simp only [hl', Option.map_some, core_arithmetic_eq_lem_15282 coeff_ne_zero_of_val_lem, core_arithmetic_eq_zero_lem_300, core_arithmetic_eq_zero_lem_108 coeff_ne_zero_of_val_lem]
        norm_num
      · exact (List.map_eq_nil_iff.mp (matrix_linear_le_lem_796 _ hm1 e)) |> hr1
    ·
      have h_step_hyp_26672 : PolynomialRingsNs6 (z :: (z :: r1).map (wittSubspaceDef_10 a z)) := by
        refine List.isChain_cons.mpr ⟨fun q hq => ?_, h_le_hyp_10594⟩
        simp only [List.map_cons, List.head?_cons, core_arithmetic_eq_lem_15282 coeff_ne_zero_of_val_lem, Option.mem_def, Option.some.injEq] at hq
        rw [← hq]; exact Ne.symm coeff_ne_zero_of_val_lem
      refine ⟨?_, fun e => ?_⟩
      · rw [← matrix_linear_prop_lem_332, (hB d).1 _ h_step_hyp_26672, core_arithmetic_eq_lem_17008, core_arithmetic_eq_lem_18952 hab _ h_le_hyp_10594 hmp, List.getLast?_map, List.head?_map]
        simp only [hl', hhead, Option.map_some, core_arithmetic_eq_lem_15282 coeff_ne_zero_of_val_lem, core_arithmetic_mem_lem_858 hab,
          core_arithmetic_eq_zero_lem_300, core_arithmetic_eq_zero_lem_108 coeff_ne_zero_of_val_lem]
        norm_num
      · rw [← matrix_linear_prop_lem_332] at e
        simpa using matrix_linear_le_lem_796 _ h_step_hyp_26672 e
  · rw [hconj]
    have hw := h_lin_indep_hyp_34 _ h_le_hyp_10594 hmp
    refine ⟨?_, fun e => ?_⟩
    · rw [hw, List.getLast?_map, List.head?_map]
      simp only [hh, hl', Option.map_some, core_arithmetic_eq_lem_15282 coeff_ne_zero_of_val_lem, core_arithmetic_eq_zero_lem_108 coeff_ne_zero_of_val_lem, core_arithmetic_eq_zero_lem_300]
      norm_num
    · have := matrix_linear_le_lem_796 _ h_le_hyp_10594 e
      rw [List.map_eq_nil_iff] at this
      simp [this] at hh

end Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs826.CoreArithmeticNs208
