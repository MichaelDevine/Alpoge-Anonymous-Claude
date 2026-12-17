import Proofs.Matrix.MatrixSubmoduleLinIndep19

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace aux_sym_6671.N.SubmoduleLinearMapNs3
open Filter Topology
variable {n : ℕ}

def aux_sym_3459 (z : aux_sym_3583 n ℤ) : aux_sym_3583 n ℝ := aux_sym_8218 (aux_sym_7755 z)
theorem aux_lem_33201 {U : aux_sym_5898 n} {x : aux_sym_3583 n ℚ} (h : x ∈ U) : aux_sym_8218 x ∈ aux_sym_4713 U := Submodule.subset_span ⟨x, h, rfl⟩
theorem aux_lem_31391 {U U' : aux_sym_5898 n} (h : U ≤ U') : aux_sym_4713 U ≤ aux_sym_4713 U' := Submodule.span_mono (Set.image_mono h)
theorem aux_eq_lem_16176 (x y : aux_sym_3583 n ℚ) : aux_sym_8218 (x + y) = aux_sym_8218 x + aux_sym_8218 y := funext fun _ => Rat.cast_add _ _
theorem aux_eq_lem_3820 (t : ℚ) (x : aux_sym_3583 n ℚ) : aux_sym_8218 (t • x) = (t : ℝ) • aux_sym_8218 x := funext fun _ => Rat.cast_mul _ _

theorem aux_lem_168 {U : aux_sym_5898 n} {x : aux_sym_3583 n ℝ} (h : x ∈ aux_sym_4713 U) {O : Set (aux_sym_3583 n ℝ)} (o : O ∈ 𝓝 x) :
    ∃ z, aux_sym_7755 z ∈ U ∧ ∃ s : ℝ, 0 < s ∧ s • aux_sym_3459 z ∈ O := by
  have : x ∈ closure (aux_sym_8218 '' (U : Set (aux_sym_3583 n ℚ))) := by
    clear o
    induction h using Submodule.span_induction with
    | mem x hx => exact subset_closure hx
    | zero => exact subset_closure ⟨0, zero_mem U, funext fun _ => Rat.cast_zero⟩
    | add x y _ _ a b =>
      refine map_mem_closure₂ continuous_add a b ?_
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, add_mem hp hq, aux_eq_lem_16176 p q⟩
    | smul t x _ a =>
      refine map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_
      rintro _ ⟨p, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, U.smul_mem p hq, aux_eq_lem_3820 p q⟩
  obtain ⟨_, a, q, hq, rfl⟩ := mem_closure_iff_nhds.1 this O o
  choose t ht using fun i => Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have d0 : 0 < ∏ i, (q i).den := Finset.prod_pos fun i _ => (q i).den_pos
  generalize ∏ i, (q i).den = d at ht d0
  have e : aux_sym_7755 (fun i => (q i).num * t i) = (d : ℚ) • q := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ht i, aux_sym_7755]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨_, e ▸ U.smul_mem _ hq, (d : ℝ)⁻¹, by positivity, ?_⟩
  rwa [aux_sym_3459, e, aux_eq_lem_3820, Rat.cast_natCast, inv_smul_smul₀ (by positivity)]

theorem aux_decl_178 {W : Submodule ℝ (aux_sym_3583 n ℝ)} {z u : aux_sym_3583 n ℝ} {φ : aux_sym_3583 n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ z ≠ 0)
    (hu : u ∈ W ⊔ Submodule.span ℝ {z}) (u0 : φ u = 0) : u ∈ W := by
  obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, h w hw, zero_add, map_smul, smul_eq_zero] at u0
  rwa [u0.resolve_right z0, zero_smul, add_zero]
theorem aux_lem_9945 {W : Submodule ℝ (aux_sym_3583 n ℝ)} {x : aux_sym_3583 n ℝ} (h : x ∉ W) : ∃ φ : aux_sym_3583 n ℝ →ₗ[ℝ] ℝ, φ x = 1 ∧ ∀ w ∈ W, φ w = 0 := by
  obtain ⟨φ, a, b⟩ := W.exists_le_ker_of_notMem h
  exact ⟨(φ x)⁻¹ • φ, inv_mul_cancel₀ a, fun w hw => mul_eq_zero_of_right _ (b hw)⟩
theorem aux_sym_3679 (S x : aux_sym_3583 n ℝ) {O : Set (aux_sym_3583 n ℝ)} (o : O ∈ 𝓝 S) : ∃ t : ℝ, 0 < t ∧ O ∈ 𝓝 (S + t • x) := by
  have c : Tendsto (fun t : ℝ => S + t • x) (𝓝[>] 0) (𝓝 S) :=
    ((show Continuous fun t : ℝ => S + t • x by fun_prop).tendsto' 0 S (by simp)).mono_left nhdsWithin_le_nhds
  exact (Eventually.and (f := 𝓝[>] 0) self_mem_nhdsWithin (c.eventually (eventually_mem_nhds_iff.2 o))).exists
theorem nhds_lt_of_linear_map_lem (φ : aux_sym_3583 n ℝ →ₗ[ℝ] ℝ) {x : aux_sym_3583 n ℝ} (h : 0 < φ x) : {y | 0 < φ y} ∈ 𝓝 x :=
  (isOpen_lt continuous_const φ.continuous_of_finiteDimensional).mem_nhds h

structure AuxStruct50 {ι : Type} [Fintype ι] (W W' : Submodule ℝ (aux_sym_3583 n ℝ)) (N : ι → aux_sym_3583 n ℤ) (c : ι → aux_sym_3583 n ℝ →ₗ[ℝ] ℝ) : Prop where
  one : ∀ j, c j (aux_sym_3459 (N j)) = 1
  zero : ∀ i j, i ≠ j → c j (aux_sym_3459 (N i)) = 0
  low : ∀ j, ∀ v ∈ W, c j v = 0
  rem : ∀ v ∈ W', v - ∑ j, c j v • aux_sym_3459 (N j) ∈ W
def aux_sym_297 {ι : Type} [Fintype ι] (N : ι → aux_sym_3583 n ℤ) (c : ι → aux_sym_3583 n ℝ →ₗ[ℝ] ℝ) : aux_sym_3583 n ℝ →ₗ[ℝ] aux_sym_3583 n ℝ :=
  LinearMap.id - ∑ j, (c j).smulRight (aux_sym_3459 (N j))
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {W W₁ W' : Submodule ℝ (aux_sym_3583 n ℝ)} {N : ι → aux_sym_3583 n ℤ} {c : ι → aux_sym_3583 n ℝ →ₗ[ℝ] ℝ}
theorem aux_eq_lem_13510 (v : aux_sym_3583 n ℝ) : aux_sym_297 N c v = v - ∑ j, c j v • aux_sym_3459 (N j) := by simp [aux_sym_297, LinearMap.sum_apply]
theorem AuxStruct50.aux_sym_35 (h : AuxStruct50 W₁ W' N c) {v} (aux_sym_6589 : v ∈ W₁) : aux_sym_297 N c v = v := by simp [aux_eq_lem_13510, h.low _ v aux_sym_6589]
theorem AuxStruct50.aux_decl_351 {N₀ : κ → aux_sym_3583 n ℤ} {c₀ : κ → aux_sym_3583 n ℝ →ₗ[ℝ] ℝ} (h₀ : AuxStruct50 W W₁ N₀ c₀) (h : AuxStruct50 W₁ W' N c) (le : W ≤ W₁)
    (m : ∀ j, aux_sym_3459 (N₀ j) ∈ W₁) : AuxStruct50 W W' (Sum.elim N₀ N) (Sum.elim (fun j => c₀ j ∘ₗ aux_sym_297 N c) c) where
  one := Sum.forall.2 ⟨fun j => (congrArg (c₀ j) (h.aux_sym_35 (m j))).trans (h₀.one j), h.one⟩
  zero := by
    rintro (i | i) (j | j) e
    · exact (congrArg (c₀ j) (h.aux_sym_35 (m i))).trans (h₀.zero i j fun x => e (congrArg _ x))
    · exact h.low j _ (m i)
    · refine (congrArg (c₀ j) ?_).trans (map_zero _)
      rw [Sum.elim_inr, aux_eq_lem_13510, Finset.sum_eq_single i (fun j _ x => by rw [h.zero i j x.symm, zero_smul]) (by simp), h.one,
        one_smul, sub_self]
    · exact h.zero i j fun x => e (congrArg _ x)
  low := Sum.forall.2 ⟨fun j v aux_sym_6589 => (congrArg (c₀ j) (h.aux_sym_35 (le aux_sym_6589))).trans (h₀.low j v aux_sym_6589), fun j v aux_sym_6589 => h.low j v (le aux_sym_6589)⟩
  rem v aux_sym_6589 := by
    have := h₀.rem _ (h.rem v aux_sym_6589)
    rw [Fintype.sum_sum_type, add_comm, ← sub_sub]
    simpa only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, aux_eq_lem_13510] using this
theorem aux_sym_227 {z : aux_sym_3583 n ℤ} {x : aux_sym_3583 n ℝ} {φ : aux_sym_3583 n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ (aux_sym_3459 z) ≠ 0) (x0 : φ x ≠ 0)
    (m : aux_sym_3459 z ∈ W') (le : W' ≤ W ⊔ Submodule.span ℝ {x}) : AuxStruct50 W W' (fun _ : Unit => z) fun _ => (φ (aux_sym_3459 z))⁻¹ • φ where
  one _ := inv_mul_cancel₀ z0
  zero _ _ e := absurd rfl e
  low _ v aux_sym_6589 := mul_eq_zero_of_right _ (h v aux_sym_6589)
  rem v aux_sym_6589 := aux_decl_178 h x0 (le (sub_mem aux_sym_6589 (sum_mem fun _ _ => W'.smul_mem _ m))) (by
    rw [Fintype.sum_unique, map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ z0, one_mul, sub_self])
end

theorem aux_sym_302 (V' : aux_sym_5898 n) (V : aux_sym_5898 n) : V ≤ V' → ∀ S ∈ aux_sym_4713 V', S ∉ aux_sym_4713 V → ∀ O ∈ 𝓝 S, ∃ (ι : Type) (_ : Fintype ι)
    (N : ι → aux_sym_3583 n ℤ) (c : _), AuxStruct50 (aux_sym_4713 V) (aux_sym_4713 V') N c ∧ ∀ j, aux_sym_7755 (N j) ∈ V' ∧ (∃ s : ℝ, 0 < s ∧ s • aux_sym_3459 (N j) ∈ O) ∧ 0 < c j S := by
  induction V using WellFoundedGT.induction with | ind V ih => ?_
  intro le S s1 s2 O o
  have sg : ∀ (φ : aux_sym_3583 n ℝ →ₗ[ℝ] ℝ) {s : ℝ} {y}, 0 < s → 0 < φ (s • y) → 0 < φ y := fun φ s y a b =>
    (mul_pos_iff_of_pos_left a).1 (b.trans_eq (map_smul φ s y))
  by_cases h : aux_sym_4713 V' ≤ aux_sym_4713 V ⊔ Submodule.span ℝ {S}
  · obtain ⟨φ, a, b⟩ := aux_lem_9945 s2
    obtain ⟨z, aux_sym_7014, s, s0, aux_sym_619, aux_sym_2634⟩ := aux_lem_168 s1 (inter_mem o (nhds_lt_of_linear_map_lem φ (a ▸ one_pos)))
    have := sg φ s0 aux_sym_2634
    exact ⟨Unit, _, _, _, aux_sym_227 b this.ne' (a ▸ one_ne_zero) (aux_lem_33201 aux_sym_7014) h, fun _ =>
      ⟨aux_sym_7014, ⟨s, s0, aux_sym_619⟩, mul_pos (inv_pos.2 this) (a ▸ one_pos)⟩⟩
  obtain ⟨x, x1, aux_sym_9368⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨φ, a, b⟩ := aux_lem_9945 aux_sym_9368
  have aux_sym_8407 : ∀ w ∈ aux_sym_4713 V, φ w = 0 := fun w hw => b w (Submodule.mem_sup_left hw)
  have aux_sym_6691 : φ S = 0 := b S (Submodule.mem_sup_right (Submodule.mem_span_singleton_self S))
  obtain ⟨t, t0, aux_sym_2141⟩ := aux_sym_3679 S x o
  obtain ⟨z, aux_sym_7014, s, s0, aux_sym_619, aux_sym_2634⟩ := aux_lem_168 (add_mem s1 (Submodule.smul_mem _ t x1)) (inter_mem aux_sym_2141 (nhds_lt_of_linear_map_lem φ (by
    rwa [map_add, aux_sym_6691, map_smul, a, zero_add, smul_eq_mul, mul_one])))
  have p := sg φ s0 aux_sym_2634
  obtain ⟨ε, ε0, h_step_37843⟩ := aux_sym_3679 S (-aux_sym_3459 z) o
  have m0 : aux_sym_7755 z ∈ V ⊔ Submodule.span ℚ {aux_sym_7755 z} := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have m : aux_sym_3459 z ∈ aux_sym_4713 (V ⊔ Submodule.span ℚ {aux_sym_7755 z}) := aux_lem_33201 m0
  have up : aux_sym_4713 (V ⊔ Submodule.span ℚ {aux_sym_7755 z}) ≤ aux_sym_4713 V ⊔ Submodule.span ℝ {aux_sym_3459 z} := Submodule.span_le.2 (by
    rintro _ ⟨_, hy, rfl⟩
    obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [aux_eq_lem_16176, aux_eq_lem_3820]
    exact Submodule.add_mem_sup (aux_lem_33201 hw) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have aux_sym_7098 : S ∉ aux_sym_4713 (V ⊔ Submodule.span ℚ {aux_sym_7755 z}) := fun y => s2 (aux_decl_178 aux_sym_8407 p.ne' (up y) aux_sym_6691)
  obtain ⟨ι, _, N, c, B, hN⟩ := ih _ (lt_of_le_of_ne le_sup_left fun e => p.ne' (aux_sym_8407 _ (aux_lem_33201 (e.ge m0))))
    (sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 aux_sym_7014)) (S + ε • -aux_sym_3459 z)
    (add_mem s1 (Submodule.smul_mem _ ε (neg_mem (aux_lem_33201 aux_sym_7014))))
    (fun y => aux_sym_7098 ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ ε (neg_mem m))).1 y)) _ (inter_mem h_step_37843 (nhds_lt_of_linear_map_lem (-φ) (by
      rw [map_add, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, aux_sym_6691, neg_zero, zero_add, neg_neg]
      exact mul_pos ε0 p)))
  have cS : ∀ j, 0 < c j S := fun j => by
    have := (hN j).2.2
    rwa [map_add, B.low j _ (Submodule.smul_mem _ ε (neg_mem m)), add_zero] at this
  refine ⟨_, _, _, _, (aux_sym_227 aux_sym_8407 p.ne' p.ne' m up).aux_decl_351 B (aux_lem_31391 le_sup_left) fun _ => m, Sum.forall.2
    ⟨fun _ => ⟨aux_sym_7014, ⟨s, s0, aux_sym_619⟩, mul_pos (inv_pos.2 p) ?_⟩, fun j => ⟨(hN j).1, (hN j).2.1.imp fun _ y => ⟨y.1, y.2.1⟩, cS j⟩⟩⟩
  rw [aux_eq_lem_13510, map_sub, aux_sym_6691, zero_sub, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_iff_ne_empty.2 fun e => aux_sym_7098 ?_)
  · obtain ⟨s, s0, -, y⟩ := (hN j).2.1
    rw [map_smul, ← smul_neg]
    exact mul_pos (cS j) (sg (-φ) s0 y)
  · simpa [e] using B.rem S s1

theorem aux_decl_194 : auxDef_10560 := by
  intro n r V S O aux_sym_1403 v0 h
  suffices H : ∃ (ι : Type) (_ : Fintype ι) (N : ι → aux_sym_3583 n ℤ) (k : ι → ℕ) (c : _), AuxStruct50 ⊥ (aux_sym_4713 (V r)) N c ∧
      ∀ j, k j < r ∧ aux_sym_7755 (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • aux_sym_3459 (N j) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
        ∀ v ∈ aux_sym_4713 (V (k j)), c j v = 0 by
    obtain ⟨ι, _, N, k, c, B, H⟩ := H
    have e := (Fintype.equivFin ι).symm
    refine ⟨_, N ∘ e, k ∘ e, c ∘ e, (Fintype.linearIndependent_iff.2 fun a z j => ?_).comp _ e.injective, fun j => H (e j),
      fun v aux_sym_6589 => (sub_eq_zero.1 (B.rem v aux_sym_6589)).trans (e.sum_comp fun j => c j v • aux_sym_3459 (N j)).symm⟩
    have : ∑ i, (a i : ℝ) • aux_sym_3459 (N i) = 0 := funext fun l => by
      have := congrFun z l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, aux_sym_3459, aux_sym_8218, aux_sym_7755, Rat.cast_intCast] at this ⊢
      exact_mod_cast this
    have := congrArg (c j) this
    rw [map_sum, Finset.sum_eq_single j (fun i _ x => by rw [map_smul, B.zero i j x, smul_zero]) (by simp), map_smul, B.one,
      map_zero, smul_eq_mul, mul_one] at this
    exact_mod_cast this
  induction r with
  | zero =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, ⟨(·.elim), (·.elim), (·.elim), fun v aux_sym_6589 => ?_⟩, (·.elim)⟩
    rw [Fintype.sum_empty, sub_zero]
    refine Submodule.span_le.2 ?_ aux_sym_6589
    rintro _ ⟨x, hx, rfl⟩
    rw [v0] at hx
    obtain rfl : x = 0 := hx
    exact funext fun _ => Rat.cast_zero
  | succ r ih =>
    obtain ⟨ι, _, N, k, c, B, H⟩ := ih fun i hi => h i (by omega)
    obtain ⟨a1, a2, a3⟩ := h r r.lt_succ_self
    obtain ⟨ι', _, N', c', B', H'⟩ := aux_sym_302 _ _ (aux_sym_1403 r.le_succ) _ a1 a2 _ a3
    refine ⟨_, _, _, Sum.elim k fun _ => r, _, B.aux_decl_351 B' bot_le fun j => aux_lem_33201 (aux_sym_1403 (H j).1 (H j).2.1), Sum.forall.2
      ⟨fun j => ?_, fun j => ⟨r.lt_succ_self, (H' j).1, (H' j).2.1, (H' j).2.2, B'.low j⟩⟩⟩
    obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := H j
    exact ⟨aux_sym_8407.trans r.lt_succ_self, aux_sym_6691, aux_sym_5404, aux_sym_9087.trans_eq (congrArg (c j) (B'.aux_sym_35 (aux_lem_31391 (aux_sym_1403 aux_sym_8407) (h _ (by omega)).1))).symm,
      fun v aux_sym_6589 => (congrArg (c j) (B'.aux_sym_35 (aux_lem_31391 (aux_sym_1403 aux_sym_8407.le) aux_sym_6589))).trans (aux_sym_7089 v aux_sym_6589)⟩

end aux_sym_6671.N.SubmoduleLinearMapNs3
