import Proofs.CoreArithmetic.CoreArithmeticNs2042CmfieldProperties

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
open _root_.Arithmetic2.MilnorWood.Order _root_.Arithmetic2.MilnorWood.CoreArithmeticNs52 Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma core_arithmetic_eq_lem_8888 (hW : IsCombinatoricsGraphMemPred) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.CoreArithmeticNs212 (d + 2)))
    (h : ∀ v i, combinatoricsGraphDef_16 ε v (φ (gen i)) = combinatoricsGraphDef_16 ε' v (φ (gen i))) (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε v g = combinatoricsGraphDef_16 ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.CoreArithmeticNs212 (d + 2)),
      combinatoricsGraphDef_16 η w (x * y) = combinatoricsGraphDef_16 η (combinatoricsGraphDef_16 η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have matrix_linear_le_lem_796 : ∀ (η : Fin (d + 2) → Sym2 V) w, combinatoricsGraphDef_16 η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, matrix_linear_le_lem_796, matrix_linear_le_lem_796]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc combinatoricsGraphDef_16 ε v (φ x)⁻¹ = combinatoricsGraphDef_16 ε' (combinatoricsGraphDef_16 ε' (combinatoricsGraphDef_16 ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, matrix_linear_le_lem_796]
      _ = combinatoricsGraphDef_16 ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, matrix_linear_le_lem_796]

omit [Fintype V] in
private lemma combinatorics_graph_eq_lem_326 {e : Sym2 V} {x : V} (hx : x ∉ e) : matrix_lt_lem e x = x := by
  induction e using Sym2.ind with
  | _ p q =>
    simp only [Sym2.mem_iff, not_or] at hx
    change swap p q x = x
    exact swap_apply_of_ne_of_ne hx.1 hx.2

omit [Fintype V] in
private lemma abs_eq_lem_120 {e : Sym2 V} (h : e.IsDiag) : matrix_lt_lem e = 1 := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    change swap p p = 1
    rw [swap_self]
    rfl

omit [Fintype V] in
private lemma abs_eq_lem_70 {e : Sym2 V} (h : matrix_lt_lem e = 1) : e.IsDiag := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff]
    have hp : swap p q p = p := by
      have := congrArg (fun σ : Perm V => σ p) h
      exact this
    rw [swap_apply_left] at hp
    exact hp.symm

omit [DecidableEq V] [Fintype V] in
private lemma abs_eq_lem_1058 {e : Sym2 V} {x : V} (h : e.IsDiag) (hx : x ∈ e) : e = s(x, x) := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    rw [Sym2.mem_iff, or_self] at hx
    rw [hx]

private lemma abs_ne_lem_26 (hC : IsPrimeEqPred8) {e e' : Sym2 V} (he : ¬e.IsDiag)
    (h : matrix_lt_lem e' = matrix_lt_lem e) : e' = e :=
  congrFun ((hC 0 V fun _ => e).2.2 (fun _ => e') (fun _ => he) fun _ => h) 0

private lemma core_arithmetic_eq_lem_3722 (hW : IsCombinatoricsGraphMemPred) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.CoreArithmeticNs212 (d + 2)) (k : Fin (d + 2)) (hx : matrix_lt_lem (η k) (combinatoricsGraphDef_16 η v c⁻¹) = combinatoricsGraphDef_16 η v c⁻¹) :
    combinatoricsGraphDef_16 η v (c⁻¹ * gen k * c) = v := by
  have hmul : ∀ w (x y : Order.CoreArithmeticNs212 (d + 2)), combinatoricsGraphDef_16 η w (x * y) = combinatoricsGraphDef_16 η (combinatoricsGraphDef_16 η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, ((hW d V η _).2.2.2.1 k).1, hx, ← hmul,
    inv_mul_cancel, (hW d V η v).2.1]

private lemma core_arithmetic_eq_lem_14256 (hW : IsCombinatoricsGraphMemPred) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.CoreArithmeticNs212 (d + 2)) (k : Fin (d + 2)) (hx : combinatoricsGraphDef_16 η v c⁻¹ ∉ η k) :
    derivDef_8 η v (c⁻¹ * gen k * c) = 1 := by
  have hmul : ∀ w (x y : Order.CoreArithmeticNs212 (d + 2)),
      derivDef_8 η w (x * y) = derivDef_8 η w x * derivDef_8 η (combinatoricsGraphDef_16 η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).2
  have h_step_hyp_33272 : ∀ w (x y : Order.CoreArithmeticNs212 (d + 2)), combinatoricsGraphDef_16 η w (x * y) = combinatoricsGraphDef_16 η (combinatoricsGraphDef_16 η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have hk := (hW d V η (combinatoricsGraphDef_16 η v c⁻¹)).2.2.2.1 k
  have h1 : derivDef_8 η (combinatoricsGraphDef_16 η v c⁻¹) (gen k) = 1 := by simp [hk.2, hx]
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, h1, one_mul, hk.1,
    combinatorics_graph_eq_lem_326 hx, ← hmul, inv_mul_cancel, (hW d V η v).2.2.1]

theorem core_arithmetic_eq_lem_9780 : IsCoreArithmeticEqPred390 := by
  intro IsCombinatoricsGraphIffPred16 d V _ _ ε π φ ε' hφ h_step_hyp_33272 h_eq_hyp_1346
  have hW := IsCombinatoricsGraphIffPred16.val_fld_4346
  have hC := IsCombinatoricsGraphIffPred16.val_fld_6370
  have h_step_hyp_42452 := IsCombinatoricsGraphIffPred16.val_fld_642
  have hSC := IsCombinatoricsGraphIffPred16.val_fld_5508
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', ConvexMeasureNs256 π ψ ∧ CoreArithmeticNs3616 ψ ε ε'' := by
    refine IsCombinatoricsGraphIffPred16.val_fld_2570 (d + 2) _ ⟨1, ε, ?_, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, h_eq_hyp_1168⟩
      obtain ⟨σ, hσ⟩ := (h_step_hyp_42452 (d + 2) a b).1 hab
      have coeff_ne_zero_of_val_lem : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (matrix_lt_lem (ε'' a))),
        ((h_step_hyp_42452 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_⟩
      refine ((hC d V ε).2.1 ψ ε'' h_eq_hyp_1168).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
      · rw [Function.update_of_ne coeff_ne_zero_of_val_lem.symm, Function.update_self]
      · rw [Function.update_self]
      · intro i hia hib
        rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, h_eq_hyp_1168⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have h_mem_hyp_1056 : ∀ v g, combinatoricsGraphDef_16 ε' v g = combinatoricsGraphDef_16 ε'' v g := by
    refine core_arithmetic_eq_lem_8888 hW φ fun v i => ?_
    rw [h_step_hyp_33272 v i, (h_eq_hyp_1168.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have h_eq_hyp_6898 : ∀ i, matrix_lt_lem (ε' i) = matrix_lt_lem (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, h_mem_hyp_1056]
  suffices h_step_hyp_6826 : ∀ i, ε' (π i) = ε'' (π i) by
    have : ε' = ε'' := funext fun k => by simpa using h_step_hyp_6826 (π⁻¹ k)
    rw [this]
    exact h_eq_hyp_1168
  intro i
  by_cases hnd : (ε'' (π i)).IsDiag
  swap
  · exact abs_ne_lem_26 hC hnd (h_eq_hyp_6898 _)
  have h_step_hyp_410 : (ε' (π i)).IsDiag := by
    by_contra h
    rw [abs_ne_lem_26 hC h (h_eq_hyp_6898 _).symm] at hnd
    exact h hnd
  obtain ⟨c, h_eq_hyp_890⟩ : ∃ c, φ (gen i) = c⁻¹ * gen (π i) * c := ⟨_, hφ i⟩
  have hdi : (ε i).IsDiag := by
    apply abs_eq_lem_70
    ext v
    rw [Perm.coe_one, id_eq, ← ((hW d V ε v).2.2.2.1 i).1, ← (h_eq_hyp_1168.2 v (gen i)).1, h_eq_hyp_890]
    refine core_arithmetic_eq_lem_3722 hW ε'' v c (π i) ?_
    rw [abs_eq_lem_120 hnd, Perm.coe_one, id_eq]
  obtain ⟨w, hwi⟩ : ∃ w, w ∈ ε i := by
    induction h : ε i using Sym2.ind with
    | _ p q => exact ⟨p, Sym2.mem_mk_left p q⟩
  have h' := h_eq_hyp_1346 i hdi w hwi
  have hgen : gen i ≠ (1 : Order.CoreArithmeticNs212 (d + 2)) := by
    intro h
    rw [h, map_one, (hW d V ε' w).2.2.1] at h'
    exact h' rfl
  have h'' : derivDef_8 ε'' w (φ (gen i)) ≠ 1 := by
    intro h
    have := ((h_eq_hyp_1168.2 w (gen i)).2.1).1 h
    simp only [((hW d V ε w).2.2.2.1 i).2, hwi, ↓reduceIte] at this
    exact hgen this
  have hx'' : combinatoricsGraphDef_16 ε'' w c⁻¹ ∈ ε'' (π i) := by
    by_contra hx
    exact h'' (h_eq_hyp_890 ▸ core_arithmetic_eq_lem_14256 hW ε'' w c (π i) hx)
  have hx' : combinatoricsGraphDef_16 ε'' w c⁻¹ ∈ ε' (π i) := by
    rw [← h_mem_hyp_1056]
    by_contra hx
    exact h' (h_eq_hyp_890 ▸ core_arithmetic_eq_lem_14256 hW ε' w c (π i) hx)
  rw [abs_eq_lem_1058 hnd hx'', abs_eq_lem_1058 h_step_hyp_410 hx']

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
