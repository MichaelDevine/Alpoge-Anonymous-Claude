import Proofs.MatrixLinear.NContSubmoduleExp

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace PureShimura.N.MatrixLinearNs444
open Filter Topology
variable {n : ℕ}

def card_iff_lem_18 (z : IsPolynomialRingsEqPred490 n ℤ) : IsPolynomialRingsEqPred490 n ℝ := matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 z)
theorem matrix_linear_iff_lem_1258 {U : MatrixLinearNs1520 n} {x : IsPolynomialRingsEqPred490 n ℚ} (h : x ∈ U) : matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U := Submodule.subset_span ⟨x, h, rfl⟩
theorem submodule_iff_lem_198 {U U' : MatrixLinearNs1520 n} (h : U ≤ U') : matrixLinearDef_666 U ≤ matrixLinearDef_666 U' := Submodule.span_mono (Set.image_mono h)
theorem matrix_linear_eq_lem_13676 (x y : IsPolynomialRingsEqPred490 n ℚ) : matrix_linear_prop_of_prime_lem_26 (x + y) = matrix_linear_prop_of_prime_lem_26 x + matrix_linear_prop_of_prime_lem_26 y := funext fun _ => Rat.cast_add _ _
theorem matrix_linear_exists_of_matrix_lem_18 (t : ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : matrix_linear_prop_of_prime_lem_26 (t • x) = (t : ℝ) • matrix_linear_prop_of_prime_lem_26 x := funext fun _ => Rat.cast_mul _ _

theorem artin_galois_exists_lem_8 {U : MatrixLinearNs1520 n} {x : IsPolynomialRingsEqPred490 n ℝ} (h : x ∈ matrixLinearDef_666 U) {O : Set (IsPolynomialRingsEqPred490 n ℝ)} (o : O ∈ 𝓝 x) :
    ∃ z, submoduleDef_248 z ∈ U ∧ ∃ s : ℝ, 0 < s ∧ s • card_iff_lem_18 z ∈ O := by
  have : x ∈ closure (matrix_linear_prop_of_prime_lem_26 '' (U : Set (IsPolynomialRingsEqPred490 n ℚ))) := by
    clear o
    induction h using Submodule.span_induction with
    | mem x hx => exact subset_closure hx
    | zero => exact subset_closure ⟨0, zero_mem U, funext fun _ => Rat.cast_zero⟩
    | add x y _ _ a b =>
      refine map_mem_closure₂ continuous_add a b ?_
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, add_mem hp hq, matrix_linear_eq_lem_13676 p q⟩
    | smul t x _ a =>
      refine map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_
      rintro _ ⟨p, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, U.smul_mem p hq, matrix_linear_exists_of_matrix_lem_18 p q⟩
  obtain ⟨_, a, q, hq, rfl⟩ := mem_closure_iff_nhds.1 this O o
  choose t ht using fun i => Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have d0 : 0 < ∏ i, (q i).den := Finset.prod_pos fun i _ => (q i).den_pos
  generalize ∏ i, (q i).den = d at ht d0
  have e : submoduleDef_248 (fun i => (q i).num * t i) = (d : ℚ) • q := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ht i, submoduleDef_248]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨_, e ▸ U.smul_mem _ hq, (d : ℝ)⁻¹, by positivity, ?_⟩
  rwa [card_iff_lem_18, e, matrix_linear_exists_of_matrix_lem_18, Rat.cast_natCast, inv_smul_smul₀ (by positivity)]

theorem matrix_linear_eq_zero_of_det_lem {W : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} {z u : IsPolynomialRingsEqPred490 n ℝ} {φ : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ z ≠ 0)
    (hu : u ∈ W ⊔ Submodule.span ℝ {z}) (u0 : φ u = 0) : u ∈ W := by
  obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, h w hw, zero_add, map_smul, smul_eq_zero] at u0
  rwa [u0.resolve_right z0, zero_smul, add_zero]
theorem matrix_linear_prop_lem_732 {W : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} {x : IsPolynomialRingsEqPred490 n ℝ} (h : x ∉ W) : ∃ φ : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] ℝ, φ x = 1 ∧ ∀ w ∈ W, φ w = 0 := by
  obtain ⟨φ, a, b⟩ := W.exists_le_ker_of_notMem h
  exact ⟨(φ x)⁻¹ • φ, inv_mul_cancel₀ a, fun w hw => mul_eq_zero_of_right _ (b hw)⟩
theorem sum_ne_zero_of_abs_lem (S x : IsPolynomialRingsEqPred490 n ℝ) {O : Set (IsPolynomialRingsEqPred490 n ℝ)} (o : O ∈ 𝓝 S) : ∃ t : ℝ, 0 < t ∧ O ∈ 𝓝 (S + t • x) := by
  have c : Tendsto (fun t : ℝ => S + t • x) (𝓝[>] 0) (𝓝 S) :=
    ((show Continuous fun t : ℝ => S + t • x by fun_prop).tendsto' 0 S (by simp)).mono_left nhdsWithin_le_nhds
  exact (Eventually.and (f := 𝓝[>] 0) self_mem_nhdsWithin (c.eventually (eventually_mem_nhds_iff.2 o))).exists
theorem submodule_abs_lt_lem_2 (φ : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] ℝ) {x : IsPolynomialRingsEqPred490 n ℝ} (h : 0 < φ x) : {y | 0 < φ y} ∈ 𝓝 x :=
  (isOpen_lt continuous_const φ.continuous_of_finiteDimensional).mem_nhds h

structure ComplexAnalyticNs18 {ι : Type} [Fintype ι] (W W' : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)) (N : ι → IsPolynomialRingsEqPred490 n ℤ) (c : ι → IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] ℝ) : Prop where
  one : ∀ j, c j (card_iff_lem_18 (N j)) = 1
  zero : ∀ i j, i ≠ j → c j (card_iff_lem_18 (N i)) = 0
  low : ∀ j, ∀ v ∈ W, c j v = 0
  rem : ∀ v ∈ W', v - ∑ j, c j v • card_iff_lem_18 (N j) ∈ W
def card_abs_prod_le_lem {ι : Type} [Fintype ι] (N : ι → IsPolynomialRingsEqPred490 n ℤ) (c : ι → IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] ℝ) : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 n ℝ :=
  LinearMap.id - ∑ j, (c j).smulRight (card_iff_lem_18 (N j))
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {W W₁ W' : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} {N : ι → IsPolynomialRingsEqPred490 n ℤ} {c : ι → IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] ℝ}
theorem matrix_linear_eq_lem_11444 (v : IsPolynomialRingsEqPred490 n ℝ) : card_abs_prod_le_lem N c v = v - ∑ j, c j v • card_iff_lem_18 (N j) := by simp [card_abs_prod_le_lem, LinearMap.sum_apply]
theorem ComplexAnalyticNs18.polynomial_rings_exists_lem (h : ComplexAnalyticNs18 W₁ W' N c) {v} (core_arithmetic_eq_lem_15176 : v ∈ W₁) : card_abs_prod_le_lem N c v = v := by simp [matrix_linear_eq_lem_11444, h.low _ v core_arithmetic_eq_lem_15176]
theorem ComplexAnalyticNs18.core_arithmetic_eq_lem_224 {N₀ : κ → IsPolynomialRingsEqPred490 n ℤ} {c₀ : κ → IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] ℝ} (h₀ : ComplexAnalyticNs18 W W₁ N₀ c₀) (h : ComplexAnalyticNs18 W₁ W' N c) (le : W ≤ W₁)
    (m : ∀ j, card_iff_lem_18 (N₀ j) ∈ W₁) : ComplexAnalyticNs18 W W' (Sum.elim N₀ N) (Sum.elim (fun j => c₀ j ∘ₗ card_abs_prod_le_lem N c) c) where
  one := Sum.forall.2 ⟨fun j => (congrArg (c₀ j) (h.polynomial_rings_exists_lem (m j))).trans (h₀.one j), h.one⟩
  zero := by
    rintro (i | i) (j | j) e
    · exact (congrArg (c₀ j) (h.polynomial_rings_exists_lem (m i))).trans (h₀.zero i j fun x => e (congrArg _ x))
    · exact h.low j _ (m i)
    · refine (congrArg (c₀ j) ?_).trans (map_zero _)
      rw [Sum.elim_inr, matrix_linear_eq_lem_11444, Finset.sum_eq_single i (fun j _ x => by rw [h.zero i j x.symm, zero_smul]) (by simp), h.one,
        one_smul, sub_self]
    · exact h.zero i j fun x => e (congrArg _ x)
  low := Sum.forall.2 ⟨fun j v core_arithmetic_eq_lem_15176 => (congrArg (c₀ j) (h.polynomial_rings_exists_lem (le core_arithmetic_eq_lem_15176))).trans (h₀.low j v core_arithmetic_eq_lem_15176), fun j v core_arithmetic_eq_lem_15176 => h.low j v (le core_arithmetic_eq_lem_15176)⟩
  rem v core_arithmetic_eq_lem_15176 := by
    have := h₀.rem _ (h.rem v core_arithmetic_eq_lem_15176)
    rw [Fintype.sum_sum_type, add_comm, ← sub_sub]
    simpa only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, matrix_linear_eq_lem_11444] using this
theorem matrix_linear_eq_lem_138 {z : IsPolynomialRingsEqPred490 n ℤ} {x : IsPolynomialRingsEqPred490 n ℝ} {φ : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ (card_iff_lem_18 z) ≠ 0) (x0 : φ x ≠ 0)
    (m : card_iff_lem_18 z ∈ W') (le : W' ≤ W ⊔ Submodule.span ℝ {x}) : ComplexAnalyticNs18 W W' (fun _ : Unit => z) fun _ => (φ (card_iff_lem_18 z))⁻¹ • φ where
  one _ := inv_mul_cancel₀ z0
  zero _ _ e := absurd rfl e
  low _ v core_arithmetic_eq_lem_15176 := mul_eq_zero_of_right _ (h v core_arithmetic_eq_lem_15176)
  rem v core_arithmetic_eq_lem_15176 := matrix_linear_eq_zero_of_det_lem h x0 (le (sub_mem core_arithmetic_eq_lem_15176 (sum_mem fun _ _ => W'.smul_mem _ m))) (by
    rw [Fintype.sum_unique, map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ z0, one_mul, sub_self])
end

theorem matrix_linear_eq_lem_192 (V' : MatrixLinearNs1520 n) (V : MatrixLinearNs1520 n) : V ≤ V' → ∀ S ∈ matrixLinearDef_666 V', S ∉ matrixLinearDef_666 V → ∀ O ∈ 𝓝 S, ∃ (ι : Type) (_ : Fintype ι)
    (N : ι → IsPolynomialRingsEqPred490 n ℤ) (c : _), ComplexAnalyticNs18 (matrixLinearDef_666 V) (matrixLinearDef_666 V') N c ∧ ∀ j, submoduleDef_248 (N j) ∈ V' ∧ (∃ s : ℝ, 0 < s ∧ s • card_iff_lem_18 (N j) ∈ O) ∧ 0 < c j S := by
  induction V using WellFoundedGT.induction with | ind V ih => ?_
  intro le S s1 s2 O o
  have sg : ∀ (φ : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] ℝ) {s : ℝ} {y}, 0 < s → 0 < φ (s • y) → 0 < φ y := fun φ s y a b =>
    (mul_pos_iff_of_pos_left a).1 (b.trans_eq (map_smul φ s y))
  by_cases h : matrixLinearDef_666 V' ≤ matrixLinearDef_666 V ⊔ Submodule.span ℝ {S}
  · obtain ⟨φ, a, b⟩ := matrix_linear_prop_lem_732 s2
    obtain ⟨z, matrix_linear_mem_lem_1776, s, s0, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := artin_galois_exists_lem_8 s1 (inter_mem o (submodule_abs_lt_lem_2 φ (a ▸ one_pos)))
    have := sg φ s0 matrix_linear_mem_lem_616
    exact ⟨Unit, _, _, _, matrix_linear_eq_lem_138 b this.ne' (a ▸ one_ne_zero) (matrix_linear_iff_lem_1258 matrix_linear_mem_lem_1776) h, fun _ =>
      ⟨matrix_linear_mem_lem_1776, ⟨s, s0, matrix_linear_ne_zero_lem_38⟩, mul_pos (inv_pos.2 this) (a ▸ one_pos)⟩⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨φ, a, b⟩ := matrix_linear_prop_lem_732 core_arithmetic_le_lem_5742
  have mvpoly_poly_eq_lem_1986 : ∀ w ∈ matrixLinearDef_666 V, φ w = 0 := fun w hw => b w (Submodule.mem_sup_left hw)
  have polynomial_rings_eq_lem_4406 : φ S = 0 := b S (Submodule.mem_sup_right (Submodule.mem_span_singleton_self S))
  obtain ⟨t, t0, core_arithmetic_prop_lem_698⟩ := sum_ne_zero_of_abs_lem S x o
  obtain ⟨z, matrix_linear_mem_lem_1776, s, s0, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := artin_galois_exists_lem_8 (add_mem s1 (Submodule.smul_mem _ t x1)) (inter_mem core_arithmetic_prop_lem_698 (submodule_abs_lt_lem_2 φ (by
    rwa [map_add, polynomial_rings_eq_lem_4406, map_smul, a, zero_add, smul_eq_mul, mul_one])))
  have p := sg φ s0 matrix_linear_mem_lem_616
  obtain ⟨ε, ε0, h_step_hyp_42858⟩ := sum_ne_zero_of_abs_lem S (-card_iff_lem_18 z) o
  have m0 : submoduleDef_248 z ∈ V ⊔ Submodule.span ℚ {submoduleDef_248 z} := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have m : card_iff_lem_18 z ∈ matrixLinearDef_666 (V ⊔ Submodule.span ℚ {submoduleDef_248 z}) := matrix_linear_iff_lem_1258 m0
  have up : matrixLinearDef_666 (V ⊔ Submodule.span ℚ {submoduleDef_248 z}) ≤ matrixLinearDef_666 V ⊔ Submodule.span ℝ {card_iff_lem_18 z} := Submodule.span_le.2 (by
    rintro _ ⟨_, hy, rfl⟩
    obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [matrix_linear_eq_lem_13676, matrix_linear_exists_of_matrix_lem_18]
    exact Submodule.add_mem_sup (matrix_linear_iff_lem_1258 hw) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have witt_subspace_eq_lem_2272 : S ∉ matrixLinearDef_666 (V ⊔ Submodule.span ℚ {submoduleDef_248 z}) := fun y => s2 (matrix_linear_eq_zero_of_det_lem mvpoly_poly_eq_lem_1986 p.ne' (up y) polynomial_rings_eq_lem_4406)
  obtain ⟨ι, _, N, c, B, hN⟩ := ih _ (lt_of_le_of_ne le_sup_left fun e => p.ne' (mvpoly_poly_eq_lem_1986 _ (matrix_linear_iff_lem_1258 (e.ge m0))))
    (sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 matrix_linear_mem_lem_1776)) (S + ε • -card_iff_lem_18 z)
    (add_mem s1 (Submodule.smul_mem _ ε (neg_mem (matrix_linear_iff_lem_1258 matrix_linear_mem_lem_1776))))
    (fun y => witt_subspace_eq_lem_2272 ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ ε (neg_mem m))).1 y)) _ (inter_mem h_step_hyp_42858 (submodule_abs_lt_lem_2 (-φ) (by
      rw [map_add, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, polynomial_rings_eq_lem_4406, neg_zero, zero_add, neg_neg]
      exact mul_pos ε0 p)))
  have cS : ∀ j, 0 < c j S := fun j => by
    have := (hN j).2.2
    rwa [map_add, B.low j _ (Submodule.smul_mem _ ε (neg_mem m)), add_zero] at this
  refine ⟨_, _, _, _, (matrix_linear_eq_lem_138 mvpoly_poly_eq_lem_1986 p.ne' p.ne' m up).core_arithmetic_eq_lem_224 B (submodule_iff_lem_198 le_sup_left) fun _ => m, Sum.forall.2
    ⟨fun _ => ⟨matrix_linear_mem_lem_1776, ⟨s, s0, matrix_linear_ne_zero_lem_38⟩, mul_pos (inv_pos.2 p) ?_⟩, fun j => ⟨(hN j).1, (hN j).2.1.imp fun _ y => ⟨y.1, y.2.1⟩, cS j⟩⟩⟩
  rw [matrix_linear_eq_lem_11444, map_sub, polynomial_rings_eq_lem_4406, zero_sub, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_iff_ne_empty.2 fun e => witt_subspace_eq_lem_2272 ?_)
  · obtain ⟨s, s0, -, y⟩ := (hN j).2.1
    rw [map_smul, ← smul_neg]
    exact mul_pos (cS j) (sg (-φ) s0 y)
  · simpa [e] using B.rem S s1

theorem cone_2 : IsDiffAbsExistsPred := by
  intro n r V S O mvpolyPolyDef_182 v0 h
  suffices H : ∃ (ι : Type) (_ : Fintype ι) (N : ι → IsPolynomialRingsEqPred490 n ℤ) (k : ι → ℕ) (c : _), ComplexAnalyticNs18 ⊥ (matrixLinearDef_666 (V r)) N c ∧
      ∀ j, k j < r ∧ submoduleDef_248 (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • card_iff_lem_18 (N j) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
        ∀ v ∈ matrixLinearDef_666 (V (k j)), c j v = 0 by
    obtain ⟨ι, _, N, k, c, B, H⟩ := H
    have e := (Fintype.equivFin ι).symm
    refine ⟨_, N ∘ e, k ∘ e, c ∘ e, (Fintype.linearIndependent_iff.2 fun a z j => ?_).comp _ e.injective, fun j => H (e j),
      fun v core_arithmetic_eq_lem_15176 => (sub_eq_zero.1 (B.rem v core_arithmetic_eq_lem_15176)).trans (e.sum_comp fun j => c j v • card_iff_lem_18 (N j)).symm⟩
    have : ∑ i, (a i : ℝ) • card_iff_lem_18 (N i) = 0 := funext fun l => by
      have := congrFun z l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Rat.cast_intCast] at this ⊢
      exact_mod_cast this
    have := congrArg (c j) this
    rw [map_sum, Finset.sum_eq_single j (fun i _ x => by rw [map_smul, B.zero i j x, smul_zero]) (by simp), map_smul, B.one,
      map_zero, smul_eq_mul, mul_one] at this
    exact_mod_cast this
  induction r with
  | zero =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, ⟨(·.elim), (·.elim), (·.elim), fun v core_arithmetic_eq_lem_15176 => ?_⟩, (·.elim)⟩
    rw [Fintype.sum_empty, sub_zero]
    refine Submodule.span_le.2 ?_ core_arithmetic_eq_lem_15176
    rintro _ ⟨x, hx, rfl⟩
    rw [v0] at hx
    obtain rfl : x = 0 := hx
    exact funext fun _ => Rat.cast_zero
  | succ r ih =>
    obtain ⟨ι, _, N, k, c, B, H⟩ := ih fun i hi => h i (by omega)
    obtain ⟨a1, a2, a3⟩ := h r r.lt_succ_self
    obtain ⟨ι', _, N', c', B', H'⟩ := matrix_linear_eq_lem_192 _ _ (mvpolyPolyDef_182 r.le_succ) _ a1 a2 _ a3
    refine ⟨_, _, _, Sum.elim k fun _ => r, _, B.core_arithmetic_eq_lem_224 B' bot_le fun j => matrix_linear_iff_lem_1258 (mvpolyPolyDef_182 (H j).1 (H j).2.1), Sum.forall.2
      ⟨fun j => ?_, fun j => ⟨r.lt_succ_self, (H' j).1, (H' j).2.1, (H' j).2.2, B'.low j⟩⟩⟩
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := H j
    exact ⟨mvpoly_poly_eq_lem_1986.trans r.lt_succ_self, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690.trans_eq (congrArg (c j) (B'.polynomial_rings_exists_lem (submodule_iff_lem_198 (mvpolyPolyDef_182 mvpoly_poly_eq_lem_1986) (h _ (by omega)).1))).symm,
      fun v core_arithmetic_eq_lem_15176 => (congrArg (c j) (B'.polynomial_rings_exists_lem (submodule_iff_lem_198 (mvpolyPolyDef_182 mvpoly_poly_eq_lem_1986.le) core_arithmetic_eq_lem_15176))).trans (core_arithmetic_le_lem_4402 v core_arithmetic_eq_lem_15176)⟩

end PureShimura.N.MatrixLinearNs444
