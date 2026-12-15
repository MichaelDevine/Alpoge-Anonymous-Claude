import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open Arithmetic2.MilnorWood.Order Equiv MulOpposite

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem core_arithmetic_eq_lem_5416 (i : Fin d) : gen i * gen i = (1 : CoreArithmeticNs212 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem core_arithmetic_eq_lem_11158 (i : Fin d) : (gen i)⁻¹ = (gen i : CoreArithmeticNs212 d) :=
  inv_eq_of_mul_eq_one_right (core_arithmetic_eq_lem_5416 i)

private theorem matrix_linear_prop_lem_332 (i : Fin d) (l : List (Fin d)) : abs_sum_exists_of_deg_lem (i :: l) = gen i * abs_sum_exists_of_deg_lem l := by
  simp [abs_sum_exists_of_deg_lem]

private theorem core_arithmetic_eq_lem_20256 (l m : List (Fin d)) : abs_sum_exists_of_deg_lem (l ++ m) = abs_sum_exists_of_deg_lem l * abs_sum_exists_of_deg_lem m := by
  simp [abs_sum_exists_of_deg_lem]

private theorem core_arithmetic_eq_lem_13094 (l : List (Fin d)) : abs_sum_exists_of_deg_lem l.reverse = (abs_sum_exists_of_deg_lem l)⁻¹ := by
  induction l with
  | nil => simp [abs_sum_exists_of_deg_lem]
  | cons i l ih =>
    rw [List.reverse_cons, core_arithmetic_eq_lem_20256, ih, matrix_linear_prop_lem_332 i l, mul_inv_rev, core_arithmetic_eq_lem_11158]
    simp [abs_sum_exists_of_deg_lem]

private theorem core_arithmetic_eq_lem_24144 (e : Sym2 V) : matrix_lt_lem e * matrix_lt_lem e = 1 := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [matrix_lt_lem, Sym2.lift_mk]
  exact swap_mul_self p q

private theorem combinatorics_graph_eq_lem_326 {e : Sym2 V} {v : V} (h : v ∉ e) : matrix_lt_lem e v = v := by
  revert h
  refine Sym2.ind (fun p q h => ?_) e
  rw [Sym2.mem_iff, not_or] at h
  simp only [matrix_lt_lem, Sym2.lift_mk]
  exact swap_apply_of_ne_of_ne h.1 h.2

private theorem core_arithmetic_iff_lem_52 (e : Sym2 V) (v : V) : matrix_lt_lem e v ∈ e ↔ v ∈ e := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [matrix_lt_lem, Sym2.lift_mk, Sym2.mem_iff]
  by_cases hp : v = p
  · subst hp
    simp [swap_apply_left]
  · by_cases hq : v = q
    · subst hq
      simp [swap_apply_right]
    · simp [swap_apply_of_ne_of_ne hp hq, hp, hq]

private def coreArithmeticDef_380 (ε : Fin d → Sym2 V) (i : Fin d) (v : V) : CoreArithmeticNs212 d := if v ∈ ε i then gen i else 1

private def matrix_linear_eq_lem_192 (ε : Fin d → Sym2 V) (i : Fin d) (x : V × CoreArithmeticNs212 d) : V × CoreArithmeticNs212 d :=
  (matrix_lt_lem (ε i) x.1, x.2 * coreArithmeticDef_380 ε i x.1)

private theorem core_arithmetic_eq_lem_15024 (ε : Fin d → Sym2 V) (i : Fin d) : Function.Involutive (matrix_linear_eq_lem_192 ε i) := by
  rintro ⟨v, w⟩
  have h1 : matrix_lt_lem (ε i) (matrix_lt_lem (ε i) v) = v := by
    rw [← Perm.mul_apply, core_arithmetic_eq_lem_24144, Perm.one_apply]
  have h2 : coreArithmeticDef_380 ε i (matrix_lt_lem (ε i) v) = coreArithmeticDef_380 ε i v := by
    simp only [coreArithmeticDef_380, core_arithmetic_iff_lem_52]
  have h3 : coreArithmeticDef_380 ε i v * coreArithmeticDef_380 ε i v = 1 := by
    unfold coreArithmeticDef_380
    split_ifs <;> simp [core_arithmetic_eq_lem_5416]
  show (matrix_lt_lem (ε i) (matrix_lt_lem (ε i) v), w * coreArithmeticDef_380 ε i v * coreArithmeticDef_380 ε i (matrix_lt_lem (ε i) v)) = (v, w)
  rw [h1, h2, mul_assoc, h3, mul_one]

private def coreArithmeticDef_2800 (ε : Fin d → Sym2 V) (i : Fin d) : Perm (V × CoreArithmeticNs212 d) :=
  Function.Involutive.toPerm (matrix_linear_eq_lem_192 ε i) (core_arithmetic_eq_lem_15024 ε i)

private theorem core_arithmetic_eq_lem_22680 (ε : Fin d → Sym2 V) (i : Fin d) : coreArithmeticDef_2800 ε i * coreArithmeticDef_2800 ε i = 1 := by
  ext1 x
  rw [Perm.mul_apply, Perm.one_apply]
  exact core_arithmetic_eq_lem_15024 ε i x

private def coreArithmeticDef_1556 (ε : Fin d → Sym2 V) : CoreArithmeticNs212 d →* (Perm V)ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (matrix_lt_lem (ε i))) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, core_arithmetic_eq_lem_24144, op_one])

private def coreArithmeticDef_2562 (ε : Fin d → Sym2 V) : CoreArithmeticNs212 d →* (Perm (V × CoreArithmeticNs212 d))ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (coreArithmeticDef_2800 ε i)) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, core_arithmetic_eq_lem_22680, op_one])

private theorem core_arithmetic_eq_lem_838 (ε : Fin d → Sym2 V) (i : Fin d) : coreArithmeticDef_1556 ε (gen i) = op (matrix_lt_lem (ε i)) :=
  PresentedGroup.toGroup.of _

private theorem core_arithmetic_eq_lem_9648 (ε : Fin d → Sym2 V) (i : Fin d) : coreArithmeticDef_2562 ε (gen i) = op (coreArithmeticDef_2800 ε i) :=
  PresentedGroup.toGroup.of _

private theorem core_arithmetic_eq_lem_16298 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (coreArithmeticDef_1556 ε (abs_sum_exists_of_deg_lem l)).unop v = (sum_eq_lem_1714 ε v l).1 := by
  induction l generalizing v with
  | nil => simp [abs_sum_exists_of_deg_lem, sum_eq_lem_1714]
  | cons i l ih =>
    rw [matrix_linear_prop_lem_332, map_mul, unop_mul, Perm.mul_apply, core_arithmetic_eq_lem_838, unop_op, ih]
    by_cases core_arithmetic_eq_lem_15176 : v ∈ ε i
    · simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176]
    · simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, combinatorics_graph_eq_lem_326 core_arithmetic_eq_lem_15176]

private theorem core_arithmetic_eq_lem_17016 (ε : Fin d → Sym2 V) (v : V) (w : CoreArithmeticNs212 d) (l : List (Fin d)) :
    (coreArithmeticDef_2562 ε (abs_sum_exists_of_deg_lem l)).unop (v, w) = ((sum_eq_lem_1714 ε v l).1, w * abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε v l).2) := by
  induction l generalizing v w with
  | nil => simp [abs_sum_exists_of_deg_lem, sum_eq_lem_1714]
  | cons i l ih =>
    rw [matrix_linear_prop_lem_332, map_mul, unop_mul, Perm.mul_apply, core_arithmetic_eq_lem_9648, unop_op]
    show (coreArithmeticDef_2562 ε (abs_sum_exists_of_deg_lem l)).unop (matrix_lt_lem (ε i) v, w * coreArithmeticDef_380 ε i v) = _
    rw [ih]
    by_cases core_arithmetic_eq_lem_15176 : v ∈ ε i
    · simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, coreArithmeticDef_380, matrix_linear_prop_lem_332, mul_assoc]
    · simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, coreArithmeticDef_380, combinatorics_graph_eq_lem_326 core_arithmetic_eq_lem_15176]

private theorem core_arithmetic_eq_of_abs_lem_10 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    List.Sublist (sum_eq_lem_1714 ε v l).2 l := by
  induction l generalizing v with
  | nil => simp [sum_eq_lem_1714]
  | cons i l ih =>
    by_cases core_arithmetic_eq_lem_15176 : v ∈ ε i
    · simp only [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, ↓reduceIte]
      exact List.Sublist.cons_cons i (ih _)
    · simp only [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, ↓reduceIte]
      exact List.Sublist.cons i (ih v)

private theorem core_arithmetic_eq_lem_6608 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    sum_eq_lem_1714 ε v (sum_eq_lem_1714 ε v l).2 = sum_eq_lem_1714 ε v l := by
  induction l generalizing v with
  | nil => simp [sum_eq_lem_1714]
  | cons i l ih =>
    by_cases core_arithmetic_eq_lem_15176 : v ∈ ε i
    · simp only [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, ↓reduceIte, ih]
    · simp only [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, ↓reduceIte, ih]

private theorem artin_galois_exists_lem_590 (l : List (Fin d)) :
    ∃ l', PolynomialRingsNs6 l' ∧ abs_sum_exists_of_deg_lem l' = abs_sum_exists_of_deg_lem l ∧ l'.length ≤ l.length ∧ ∀ i ∈ l', i ∈ l := by
  induction l with
  | nil => exact ⟨[], List.isChain_nil, rfl, le_rfl, fun _ h => h⟩
  | cons i l ih =>
    obtain ⟨l', hr, hw, hlen, hmem⟩ := ih
    rcases l' with _ | ⟨j, r⟩
    · refine ⟨[i], List.isChain_singleton i, ?_, by simp, by simp⟩
      rw [matrix_linear_prop_lem_332, matrix_linear_prop_lem_332, ← hw]
    · by_cases hij : i = j
      · subst hij
        refine ⟨r, hr.tail, ?_, ?_, ?_⟩
        · rw [matrix_linear_prop_lem_332, ← hw, matrix_linear_prop_lem_332, ← mul_assoc, core_arithmetic_eq_lem_5416, one_mul]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          exact List.mem_cons_of_mem _ (hmem x (List.mem_cons_of_mem _ hx))
      · refine ⟨i :: j :: r, List.isChain_cons_cons.2 ⟨hij, hr⟩, ?_, ?_, ?_⟩
        · rw [matrix_linear_prop_lem_332, hw, matrix_linear_prop_lem_332]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem x hx)

private theorem core_arithmetic_mem_lem_202 {S : Finset (Fin d)} {l : List (Fin d)} (h : ∀ i ∈ l, i ∈ S) :
    abs_sum_exists_of_deg_lem l ∈ core_arithmetic_prop_lem_12 S := by
  induction l with
  | nil => simp [abs_sum_exists_of_deg_lem, (core_arithmetic_prop_lem_12 S).one_mem]
  | cons i l ih =>
    rw [matrix_linear_prop_lem_332]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem core_arithmetic_mem_lem_228 {S : Finset (Fin d)} {g : CoreArithmeticNs212 d} (hg : g ∈ core_arithmetic_prop_lem_12 S) :
    ∃ l : List (Fin d), (∀ i ∈ l, i ∈ S) ∧ abs_sum_exists_of_deg_lem l = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, by simp [abs_sum_exists_of_deg_lem]⟩
  | one => exact ⟨[], by simp, by simp [abs_sum_exists_of_deg_lem]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    exact ⟨l ++ m, fun i hi => (List.mem_append.1 hi).elim (hl i) (hm i), core_arithmetic_eq_lem_20256 l m⟩
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨l.reverse, fun i hi => hl i (List.mem_reverse.1 hi), core_arithmetic_eq_lem_13094 l⟩

private theorem core_arithmetic_eq_lem_19626 (hn : DyadicSignedPlaquetteExpansion) (g : CoreArithmeticNs212 d) : PolynomialRingsNs6 (sum_exists_of_lin_indep_lem g) ∧ abs_sum_exists_of_deg_lem (sum_exists_of_lin_indep_lem g) = g :=
  Classical.epsilon_spec (p := fun l => PolynomialRingsNs6 l ∧ abs_sum_exists_of_deg_lem l = g) (hn d g).exists

private theorem core_arithmetic_eq_lem_22442 (hn : DyadicSignedPlaquetteExpansion) {l : List (Fin d)} (hl : PolynomialRingsNs6 l) : sum_exists_of_lin_indep_lem (abs_sum_exists_of_deg_lem l) = l :=
  (hn d (abs_sum_exists_of_deg_lem l)).unique (core_arithmetic_eq_lem_19626 hn (abs_sum_exists_of_deg_lem l)) ⟨hl, rfl⟩

private theorem core_arithmetic_eq_lem_3738 (hn : DyadicSignedPlaquetteExpansion) (ε : Fin d → Sym2 V) (v : V) (g : CoreArithmeticNs212 d) :
    combinatoricsGraphDef_16 ε v g = (coreArithmeticDef_1556 ε g).unop v := by
  have h := core_arithmetic_eq_lem_16298 ε v (sum_exists_of_lin_indep_lem g)
  rw [(core_arithmetic_eq_lem_19626 hn g).2] at h
  exact h.symm

private theorem core_arithmetic_eq_lem_22530 (hn : DyadicSignedPlaquetteExpansion) (ε : Fin d → Sym2 V) (v : V) (w g : CoreArithmeticNs212 d) :
    (coreArithmeticDef_2562 ε g).unop (v, w) = (combinatoricsGraphDef_16 ε v g, w * derivDef_8 ε v g) := by
  have h := core_arithmetic_eq_lem_17016 ε v w (sum_exists_of_lin_indep_lem g)
  rw [(core_arithmetic_eq_lem_19626 hn g).2] at h
  exact h

theorem core_arithmetic_eq_lem_22486 : IsCoreArithmeticEqPred2566 := by
  intro hn
  unfold IsCombinatoricsGraphMemPred CoreArithmeticNs186
  intro d V _ _ ε v
  have h_step_hyp_38392 : ∀ l, combinatoricsGraphDef_16 ε v (abs_sum_exists_of_deg_lem l) = (sum_eq_lem_1714 ε v l).1 ∧ derivDef_8 ε v (abs_sum_exists_of_deg_lem l) = abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε v l).2 := by
    intro l
    have h := (core_arithmetic_eq_lem_22530 hn ε v 1 (abs_sum_exists_of_deg_lem l)).symm.trans (core_arithmetic_eq_lem_17016 ε v 1 l)
    simp only [Prod.mk.injEq, one_mul] at h
    exact h
  have matrix_linear_le_lem_796 := core_arithmetic_eq_lem_22530 hn ε v 1 1
  simp only [map_one, unop_one, Perm.one_apply, one_mul, Prod.mk.injEq] at matrix_linear_le_lem_796
  have h_diff_on_diff_hyp_6 : ∀ g, derivDef_8 ε v (derivDef_8 ε v g) = derivDef_8 ε v g := by
    intro g
    show derivDef_8 ε v (abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε v (sum_exists_of_lin_indep_lem g)).2) = abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε v (sum_exists_of_lin_indep_lem g)).2
    rw [(h_step_hyp_38392 _).2, core_arithmetic_eq_lem_6608]
  refine ⟨h_step_hyp_38392, matrix_linear_le_lem_796.1.symm, matrix_linear_le_lem_796.2.symm, fun i => ?_, fun g => ⟨fun h => ?_, ?_, h_diff_on_diff_hyp_6 g, ?_, ?_, fun S hg => ?_⟩⟩
  · have hi : abs_sum_exists_of_deg_lem [i] = gen i := by simp [abs_sum_exists_of_deg_lem]
    obtain ⟨h1, h2⟩ := h_step_hyp_38392 [i]
    rw [hi] at h1 h2
    rw [h1, h2]
    by_cases core_arithmetic_eq_lem_15176 : v ∈ ε i
    · simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, abs_sum_exists_of_deg_lem]
    · simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, abs_sum_exists_of_deg_lem, combinatorics_graph_eq_lem_326 core_arithmetic_eq_lem_15176]
  · have h3 := core_arithmetic_eq_lem_22530 hn ε v 1 (g * h)
    rw [map_mul, unop_mul, Perm.mul_apply, core_arithmetic_eq_lem_22530 hn, core_arithmetic_eq_lem_22530 hn] at h3
    simp only [one_mul, Prod.mk.injEq] at h3
    exact ⟨h3.1.symm, h3.2.symm⟩
  · show combinatoricsGraphDef_16 ε v (abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε v (sum_exists_of_lin_indep_lem g)).2) = (sum_eq_lem_1714 ε v (sum_exists_of_lin_indep_lem g)).1
    rw [(h_step_hyp_38392 _).1, core_arithmetic_eq_lem_6608]
  · have hsub := core_arithmetic_eq_of_abs_lem_10 ε v (sum_exists_of_lin_indep_lem (derivDef_8 ε v g))
    have hw : abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε v (sum_exists_of_lin_indep_lem (derivDef_8 ε v g))).2 = derivDef_8 ε v g := h_diff_on_diff_hyp_6 g
    obtain ⟨l', hl', h_step_hyp_50044, hlen, -⟩ := artin_galois_exists_lem_590 (sum_eq_lem_1714 ε v (sum_exists_of_lin_indep_lem (derivDef_8 ε v g))).2
    have submodule_le_lem_172 : sum_exists_of_lin_indep_lem (derivDef_8 ε v g) = l' := by rw [← hw, ← h_step_hyp_50044, core_arithmetic_eq_lem_22442 hn hl']
    exact hsub.eq_of_length_le ((congrArg List.length submodule_le_lem_172).trans_le hlen)
  · rw [core_arithmetic_eq_lem_3738 hn, map_pow, unop_pow, ← Fintype.card_perm, pow_card_eq_one, Perm.one_apply]
  · obtain ⟨l, h_mem_hyp_2646, rfl⟩ := core_arithmetic_mem_lem_228 hg
    obtain ⟨l', hl', h_step_hyp_50044, -, hmem⟩ := artin_galois_exists_lem_590 l
    have submodule_le_lem_172 : sum_exists_of_lin_indep_lem (abs_sum_exists_of_deg_lem l) = l' := by rw [← h_step_hyp_50044, core_arithmetic_eq_lem_22442 hn hl']
    have hS : ∀ i ∈ sum_exists_of_lin_indep_lem (abs_sum_exists_of_deg_lem l), i ∈ S := by
      rw [submodule_le_lem_172]
      exact fun i hi => h_mem_hyp_2646 i (hmem i hi)
    exact ⟨core_arithmetic_mem_lem_202 (l := (sum_eq_lem_1714 ε v (sum_exists_of_lin_indep_lem (abs_sum_exists_of_deg_lem l))).2) fun i hi => hS i ((core_arithmetic_eq_of_abs_lem_10 ε v _).subset hi), hS⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs52
