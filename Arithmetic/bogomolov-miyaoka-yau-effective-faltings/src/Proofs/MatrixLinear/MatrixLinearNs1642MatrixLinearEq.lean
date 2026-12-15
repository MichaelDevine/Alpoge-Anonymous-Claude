import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56.ConvexMeasureNs1032.MatrixLinearNs1654.MatrixLinearNs1642
open Hyperbolic (Space2 matrixNormSumDef)

private theorem matrix_linear_eq_lem_4098 {n : ℕ} {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n} {f g : X → ℂ} (hf : U.ComplexAnalyticNs154 f)
    (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 (fun x => f x + g x) :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private theorem schemes_curves_prop_of_matrix_lem_10 {n : ℕ} {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n} {f g : X → ℂ} (hf : U.ComplexAnalyticNs154 f)
    (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 (fun x => f x * g x) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private theorem convex_measure_eq_lem_2010 {n : ℕ} {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n} (t : ℂ) :
    U.ComplexAnalyticNs154 (fun _ => t) :=
  fun _ _ _ => differentiableOn_const t

private theorem sum_eq_of_matrix_lem_268 {n : ℕ} {X ι : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n} (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, U.ComplexAnalyticNs154 (f i)) : U.ComplexAnalyticNs154 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convex_measure_eq_lem_2010 (U := U) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact matrix_linear_eq_lem_4098 (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem matrix_linear_prop_lem_1508 {n : ℕ} {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X (n + 1)} (a : Space2 (n + 1)) :
    U.ComplexAnalyticNs154 (U.sum_eq_lem_32 a) := by
  intro O σ hσ
  have hd : Differentiable ℂ (fun ξ : Space2 (n + 1) => ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) := by
    fun_prop
  refine hd.differentiableOn.congr fun ξ hξ => ?_
  simp only [Function.comp, MatrixLinearNs626.sum_eq_lem_32, (hσ.2.2 ξ hξ).2]

private def polynomial_rings_mem_lem_2 {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) : ℂ := ∑ i, c i * W i x

private theorem matrix_linear_prop_lem_1372 {n r : ℕ} {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.ComplexAnalyticNs154 (W i)) (c : Fin r → ℂ) : U.ComplexAnalyticNs154 (polynomial_rings_mem_lem_2 W c) :=
  sum_eq_of_matrix_lem_268 Finset.univ fun i _ => schemes_curves_prop_of_matrix_lem_10 (convex_measure_eq_lem_2010 (c i)) (hW i)

private theorem sum_mem_lem_1400 {X ι : Type} {r : ℕ} (W : Fin r → X → ℂ) (s : Finset ι) (t : ι → ℂ)
    (v : ι → Fin r → ℂ) (x : X) : polynomial_rings_mem_lem_2 W (∑ j ∈ s, t j • v j) x = ∑ j ∈ s, t j * polynomial_rings_mem_lem_2 W (v j) x := by
  simp only [polynomial_rings_mem_lem_2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem norm_sum_le_lem_60 {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) :
    ‖polynomial_rings_mem_lem_2 W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * cont_measurable_norm_eq_lem W x := by
  have h1 : ‖polynomial_rings_mem_lem_2 W c x‖ ≤ ∑ i, ‖c i‖ * ‖W i x‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c i‖) (fun i => ‖W i x‖)
  calc ‖polynomial_rings_mem_lem_2 W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ * ‖W i x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

private def submoduleDef_206 {n r : ℕ} {X : Type} [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (W : Fin r → X → ℂ)
    (a : Space2 (n + 1)) (u : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {y | ∃ g, U.ComplexAnalyticNs154 g ∧ ∀ x ∈ U.Ω, polynomial_rings_mem_lem_2 W y x = U.sum_eq_lem_32 a x ^ u * g x}
  add_mem' := by
    rintro y y' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    refine ⟨fun x => g x + g' x, matrix_linear_eq_lem_4098 hg hg', fun x hx => ?_⟩
    have e : polynomial_rings_mem_lem_2 W (y + y') x = polynomial_rings_mem_lem_2 W y x + polynomial_rings_mem_lem_2 W y' x := by
      simp [polynomial_rings_mem_lem_2, add_mul, Finset.sum_add_distrib]
    rw [e, h x hx, h' x hx]
    ring
  zero_mem' := ⟨fun _ => 0, convex_measure_eq_lem_2010 0, fun x _ => by simp [polynomial_rings_mem_lem_2]⟩
  smul_mem' := by
    rintro t y ⟨g, hg, h⟩
    refine ⟨fun x => t * g x, schemes_curves_prop_of_matrix_lem_10 (convex_measure_eq_lem_2010 t) hg, fun x hx => ?_⟩
    have e : polynomial_rings_mem_lem_2 W (t • y) x = t * polynomial_rings_mem_lem_2 W y x := by simp [polynomial_rings_mem_lem_2, Finset.mul_sum, mul_assoc]
    rw [e, h x hx]
    ring

private theorem matrix_linear_iff_lem_436 {n r : ℕ} {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X (n + 1)}
    {W : Fin r → X → ℂ} {a : Space2 (n + 1)} {u : ℕ} {y : Fin r → ℂ} :
    y ∈ submoduleDef_206 U W a u ↔ ∃ g, U.ComplexAnalyticNs154 g ∧ ∀ x ∈ U.Ω, polynomial_rings_mem_lem_2 W y x = U.sum_eq_lem_32 a x ^ u * g x :=
  Iff.rfl

private theorem matrix_linear_le_lem_692 {k : ℕ} (hk : 0 < k) (u : ℕ) :
    u ≤ k * ((u + k - 1) / k) ∧ k * ((u + k - 1) / k) < u + k := by
  have h1 := Nat.div_add_mod (u + k - 1) k
  have h2 := Nat.mod_lt (u + k - 1) hk
  generalize k * ((u + k - 1) / k) = t at *
  generalize (u + k - 1) % k = q at *
  omega

private theorem matrix_linear_eq_lem_8848 {k u u' : ℕ} (hk : 0 < k) (absDef_164 : u % k = u' % k)
    (hw : (u + k - 1) / k = (u' + k - 1) / k) : u = u' := by
  have hle : ∀ {x y : ℕ}, x % k = y % k → x < y + k → x / k ≤ y / k := by
    intro x y hxy h
    have ex := Nat.div_add_mod x k
    have mvpolyPolyMvpolyDef_202 := Nat.div_add_mod y k
    have hlt : k * (x / k) < k * (y / k + 1) := by
      rw [mul_add, mul_one]
      generalize k * (x / k) = s at *
      generalize k * (y / k) = s' at *
      omega
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left hlt)
  obtain ⟨h1, h2⟩ := matrix_linear_le_lem_692 hk u
  obtain ⟨h_eq_hyp_8490, h2'⟩ := matrix_linear_le_lem_692 hk u'
  rw [hw] at h1 h2
  have hq : u / k = u' / k := le_antisymm (hle absDef_164 (by omega)) (hle absDef_164.symm (by omega))
  rw [← Nat.div_add_mod u k, ← Nat.div_add_mod u' k, hq, absDef_164]

theorem inj_exists_of_lin_indep_lem (c : CoreArithmeticNs2632) {n k r : ℕ} {X : Type} [TopologicalSpace X]
    {U : MatrixLinearNs626 X (n + 1)} {W : Fin r → X → ℂ} {a : Space2 (n + 1)} (hU : U.IsMvpolyPolyAbsNeZeroPred2) (ha : (U.slice a).Δ ≠ 0)
    (hk : 0 < k) (hW : ∀ i, U.ComplexAnalyticNs154 (W i)) (hind : LinearIndependent ℂ (fun i => U.Ω.indicator (W i))) :
    ∃ (N : ℕ) (w u m : Fin N → ℕ) (g : ∀ i, Fin (m i) → X → ℂ) (C : ℝ), Function.Injective w ∧
      (∀ i, u i ≤ k * w i ∧ k * w i < u i + k) ∧ (∀ i j, U.ComplexAnalyticNs154 (g i j)) ∧
      (∀ i, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (g i j))) ∧
      (∀ i, ∀ x ∈ U.Ω, ‖U.sum_eq_lem_32 a x‖ ^ (2 * u i) * cont_measurable_norm_eq_lem (g i) x ≤ C * cont_measurable_norm_eq_lem W x) ∧ r ≤ k * ∑ i, m i := by
  classical
  set A := submoduleDef_206 U W a
  have hmono : ∀ u, A (u + 1) ≤ A u := by
    rintro u y ⟨g, hg, h⟩
    exact ⟨fun x => U.sum_eq_lem_32 a x * g x, schemes_curves_prop_of_matrix_lem_10 (matrix_linear_prop_lem_1508 a) hg, fun x hx => by rw [h x hx]; ring⟩
  have hanti : Antitone A := antitone_nat_of_succ_le hmono
  have witt_subspace_eq_zero_lem_174 : ∀ y : Fin r → ℂ, (∀ x ∈ U.Ω, polynomial_rings_mem_lem_2 W y x = 0) → y = 0 := by
    intro y hy
    refine funext ((Fintype.linearIndependent_iff.1 hind) y ?_)
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hx : x ∈ U.Ω
    · simpa [Set.indicator_of_mem hx, polynomial_rings_mem_lem_2] using hy x hx
    · simp [Set.indicator_of_notMem hx]
  obtain ⟨N, hN⟩ : ∃ N, ∀ u, Module.finrank ℂ (A N) ≤ Module.finrank ℂ (A u) := by
    have hex : ∃ m, ∃ u, Module.finrank ℂ (A u) = m := ⟨_, 0, rfl⟩
    obtain ⟨N, h_eq_hyp_1912⟩ := Nat.find_spec hex
    exact ⟨N, fun u => h_eq_hyp_1912 ▸ Nat.find_min' hex ⟨u, rfl⟩⟩
  have hbot : A N = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have core_arithmetic_eq_lem_7230 : ∀ u, y ∈ A u := by
      intro u
      rcases le_total u N with h | h
      · exact hanti h hy
      · rw [Submodule.eq_of_le_of_finrank_le (hanti h) (hN u)]
        exact hy
    rw [Submodule.mem_bot]
    exact witt_subspace_eq_zero_lem_174 y ((c.val_fld_756 n X U a (polynomial_rings_mem_lem_2 W y) hU (matrix_linear_prop_lem_1372 hW y)).2.2 ha fun u => core_arithmetic_eq_lem_7230 u)
  have hQ : ∀ u, ∃ Q : Submodule ℂ (Fin r → ℂ), Q ≤ A u ∧ Disjoint Q (A (u + 1)) ∧
      Module.finrank ℂ Q + Module.finrank ℂ (A (u + 1)) = Module.finrank ℂ (A u) := by
    intro u
    obtain ⟨Q₀, h_step_hyp_43780⟩ := Submodule.exists_isCompl (A (u + 1))
    have hdis : Disjoint (Q₀ ⊓ A u) (A (u + 1)) := Disjoint.mono_left inf_le_left h_step_hyp_43780.disjoint.symm
    refine ⟨Q₀ ⊓ A u, inf_le_right, hdis, ?_⟩
    have hsup : Q₀ ⊓ A u ⊔ A (u + 1) = A u := by
      rw [sup_comm, ← sup_inf_assoc_of_le Q₀ (hmono u), h_step_hyp_43780.sup_eq_top, top_inf_eq]
    have := Submodule.finrank_sup_add_finrank_inf_eq (Q₀ ⊓ A u) (A (u + 1))
    rw [hsup, hdis.eq_bot, finrank_bot, add_zero] at this
    exact this.symm
  choose Q h_mem_hyp_1032 h_step_hyp_59414 h_step_hyp_13086 using hQ
  have hg : ∀ u (j : Fin (Module.finrank ℂ (Q u))), ∃ g, U.ComplexAnalyticNs154 g ∧
      ∀ x ∈ U.Ω, polynomial_rings_mem_lem_2 W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x = U.sum_eq_lem_32 a x ^ u * g x :=
    fun u j => matrix_linear_iff_lem_436.1 (h_mem_hyp_1032 u (Module.finBasis ℂ (Q u) j).2)
  choose convexMeasureDef_320 hgf h_step_hyp_61704 using hg
  have h_diff_on_diff_hyp : ∀ u, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (convexMeasureDef_320 u j)) := by
    intro u
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have hh : ∀ x ∈ (U.slice a).Ω, (fun x => ∑ j, t j * convexMeasureDef_320 u j x) x = 0 := by
      intro x hx
      have := congr_fun ht x
      simpa [Finset.sum_apply, Set.indicator_of_mem hx] using this
    obtain ⟨g', hg', h_step_hyp_33376⟩ := (c.val_fld_756 n X U a _ hU
      (sum_eq_of_matrix_lem_268 Finset.univ fun j _ => schemes_curves_prop_of_matrix_lem_10 (convex_measure_eq_lem_2010 (t j)) (hgf u j))).2.1 hh
    set y : Fin r → ℂ := ∑ j, t j • (Module.finBasis ℂ (Q u) j : Fin r → ℂ) with hy
    have hyA : y ∈ A (u + 1) := by
      refine ⟨g', hg', fun x hx => ?_⟩
      have e := h_step_hyp_33376 x hx
      rw [hy, sum_mem_lem_1400]
      simp_rw [h_step_hyp_61704 u _ x hx]
      rw [show ∑ j, t j * (U.sum_eq_lem_32 a x ^ u * convexMeasureDef_320 u j x) = U.sum_eq_lem_32 a x ^ u * ∑ j, t j * convexMeasureDef_320 u j x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, e]
      ring
    have h_step_hyp_55972 : y ∈ Q u := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Module.finBasis ℂ (Q u) j).2
    have hy0 : y = 0 := Submodule.disjoint_def.1 (h_step_hyp_59414 u) y h_step_hyp_55972 hyA
    have hsum : ∑ j, t j • Module.finBasis ℂ (Q u) j = 0 := by
      apply Subtype.ext
      simpa [hy] using hy0
    exact Fintype.linearIndependent_iff.1 (Module.finBasis ℂ (Q u)).linearIndependent t hsum
  have hbound : ∀ u, ∀ x ∈ U.Ω, ‖U.sum_eq_lem_32 a x‖ ^ (2 * u) * MilnorWood.cont_measurable_norm_eq_lem (convexMeasureDef_320 u) x ≤
      (∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2) * MilnorWood.cont_measurable_norm_eq_lem W x := by
    intro u x hx
    have e : ‖U.sum_eq_lem_32 a x‖ ^ (2 * u) * MilnorWood.cont_measurable_norm_eq_lem (convexMeasureDef_320 u) x =
        ∑ j, ‖polynomial_rings_mem_lem_2 W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x‖ ^ 2 := by
      simp only [MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_step_hyp_61704 u j x hx, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring
    rw [e, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => norm_sum_le_lem_60 W _ x
  have h_finrank_sum_mem_hyp : ∀ M, ∑ u ∈ Finset.range M, Module.finrank ℂ (Q u) + Module.finrank ℂ (A M) = r := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      have htop : A 0 = ⊤ := by
        rw [eq_top_iff]
        intro y _
        exact ⟨polynomial_rings_mem_lem_2 W y, matrix_linear_prop_lem_1372 hW y, fun x _ => by simp⟩
      rw [htop, finrank_top, Module.finrank_fin_fun]
    | succ M ih => rw [Finset.sum_range_succ, add_assoc, h_step_hyp_13086 M, ih]
  have h_step_hyp_25618 : ∑ u ∈ Finset.range N, Module.finrank ℂ (Q u) = r := by
    have := h_finrank_sum_mem_hyp N
    rw [hbot, finrank_bot, add_zero] at this
    exact this
  set mm : ℕ → ℕ := fun u => Module.finrank ℂ (Q u)
  have h_step_hyp_26934 : ∑ ρ ∈ Finset.range k, ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u = r := by
    rw [Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_range.2 (Nat.mod_lt u hk))]
    exact h_step_hyp_25618
  obtain ⟨ρ, -, hρr⟩ : ∃ ρ ∈ Finset.range k,
      r ≤ k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u := by
    refine Finset.exists_le_of_sum_le (f := fun _ => r)
      (g := fun ρ => k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u)
      (Finset.nonempty_range_iff.2 hk.ne') ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, h_step_hyp_26934]
  set T := (Finset.range N).filter (fun u => u % k = ρ)
  set MatrixLinearNs2538 : ℕ → ℝ := fun u => ∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2
  have h_step_hyp_52696 : ∀ i : Fin T.card, (T.equivFin.symm i : ℕ) % k = ρ := fun i =>
    (Finset.mem_filter.1 (T.equivFin.symm i).2).2
  refine ⟨T.card, fun i => ((T.equivFin.symm i : ℕ) + k - 1) / k, fun i => T.equivFin.symm i,
    fun i => mm (T.equivFin.symm i), fun i => convexMeasureDef_320 (T.equivFin.symm i), ∑ u ∈ T, MatrixLinearNs2538 u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' h
    have := matrix_linear_eq_lem_8848 hk ((h_step_hyp_52696 i).trans (h_step_hyp_52696 i').symm) h
    exact T.equivFin.symm.injective (Subtype.ext this)
  · exact fun i => matrix_linear_le_lem_692 hk _
  · exact fun i j => hgf _ j
  · exact fun i => h_diff_on_diff_hyp _
  · intro i x hx
    refine (hbound _ x hx).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact Finset.single_le_sum (f := MatrixLinearNs2538) (fun u _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun i _ => sq_nonneg _) (T.equivFin.symm i).2
    · simp only [MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · calc r ≤ k * ∑ u ∈ T, mm u := hρr
      _ = k * ∑ i : Fin T.card, mm (T.equivFin.symm i) := by
        rw [Equiv.sum_comp T.equivFin.symm (fun x : T => mm x), Finset.sum_coe_sort T mm]

end Arithmetic2.MilnorWood.CoreArithmeticNs56.ConvexMeasureNs1032.MatrixLinearNs1654.MatrixLinearNs1642
