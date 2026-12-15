module

public import Proofs.ConvexMeasure.ConvexMeasureNs1926ZmodNe4Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureDescentNs
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1926
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
  {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
theorem convex_measure_eq_lem_6276 {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = φ := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 (n := 1) (fun _ => (φ d)⁻¹ • d) (fun _ => φ) (fun _ => hφ)
    fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ hd]
  exact ⟨g, hg 0⟩
theorem convex_measure_mem_of_closed_lem (Y : ConvexMeasureNs34 a) {𝒦 : Set M.F} (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦) (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ)
    (h : ∀ l > n, ∀ s, a.convexMeasureDef_370 (primeDef_232 p 1 l) (Y.convex_measure_eq_lem_6218 s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  obtain ⟨t₀, t₁⟩ := tendsto_zmod_eq_lem Y n
  have m : ∀ s k, abs_eq_zero_lem_246 (fun l => a.convexMeasureDef_370 (primeDef_232 p 1 (l + n + 1)) (Y.convex_measure_eq_lem_6218 s)) k ∈ 𝒦 := fun s k => by
    induction k with
    | zero => simpa [abs_eq_zero_lem_246] using hs 0 _ (h (n + 1) (by omega) s)
    | succ k ih => exact hb _ ih _ (h _ (by omega) s)
  have det_eq_lem_278 : ∀ y : M.F, (1 / 2 : ℝ≥0) • y ∈ 𝒦 → y ∈ 𝒦 := fun y hy => by
    simpa [_root_.smul_smul] using hs 2 _ hy
  refine ⟨det_eq_lem_278 _ (hc.mem_of_tendsto t₀ ?_), det_eq_lem_278 _ (hc.mem_of_tendsto t₁ ?_)⟩ <;>
    exact .of_forall fun k => by rw [sum_le_lem_972]; exact hs _ _ (m _ _)
theorem abs_le_lem_1024 (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ tensorLiouvilleDef_126 z u}, c • z ∈ {z | 0 ≤ tensorLiouvilleDef_126 z u} :=
  fun z hz => by rw [Set.mem_setOf_eq, convex_measure_eq_lem_1146]; exact mul_nonneg c.coe_nonneg hz
theorem abs_eq_zero_lem_380 (u : M.F) :
    ∀ z ∈ {z | 0 ≤ tensorLiouvilleDef_126 z u}, ∀ w ∈ {z | 0 ≤ tensorLiouvilleDef_126 z u}, z ⊞₂ w ∈ {z | 0 ≤ tensorLiouvilleDef_126 z u} :=
  fun z hz w hw => (add_nonneg hz hw).trans (by simpa only [convex_measure_eq_lem_500 u] using convex_measure_le_lem_3684 u z w)
theorem convex_measure_eq_zero_lem_98 (X : ConvexMeasureNs34 a) (g : MatrixLinearNs2728 p) {u : M.F}
    (h : ∀ s t, s ≠ t → tensorLiouvilleDef_126 u (X.F (g.1 (absZmodDef_34 s))) + tensorLiouvilleDef_126 u (X.H (IsAbsZmodEqPred2 g (absZmodDef_42 t))) = 0) (s) :
    tensorLiouvilleDef_126 u (a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s)) = 0 := by
  have pair : ∀ s t, s ≠ t → tensorLiouvilleDef_126 u (a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s)) + tensorLiouvilleDef_126 u (a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 t)) = 0 :=
    fun s t hst => by
    refine le_antisymm (convex_measure_le_lem_3018 (by rw [← core_arithmetic_eq_lem_24402, X.matrix_linear_eq_lem_6532 hst]; exact convex_measure_eq_zero_lem_734 _ _) u) ?_
    rw [convex_measure_eq_lem_6890, convex_measure_eq_lem_6890, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064]
    push_cast
    linarith [h s t hst, h t s hst.symm, convex_measure_le_lem_3684 u (X.F (g.1 (absZmodDef_34 s))) (X.H (IsAbsZmodEqPred2 g (absZmodDef_42 s))),
      convex_measure_le_lem_3684 u (X.F (g.1 (absZmodDef_34 t))) (X.H (IsAbsZmodEqPred2 g (absZmodDef_42 t)))]
  obtain ⟨t, w, h₁, h₂, h₃⟩ := convex_measure_exists_of_zmod_lem_2 s
  linarith [pair s t h₁, pair s w h₂, pair t w h₃]
theorem matrix_linear_eventually_of_zmod_lem (g : MatrixLinearNs2728 p) {n : ℕ} (hn : ∀ i < n, IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, IsAbsZmodEqPred2 (g * primeDef_232 p 1 l) (absZmodDef_42 s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((MatrixLinearNs2728.matrix_linear_eventually_lem_62 g).and (eventually_gt_atTop n))
  refine ⟨N, fun l hl s i hi => ?_⟩
  obtain ⟨hg, hln⟩ := hN l hl.le
  have c₀ : IsAbsZmodEqPred2 g (IsAbsZmodEqPred2 (primeDef_232 p 1 l) (IsZmodEventuallyPred p 0)) (e p i) = 0 := by
    rw [primeDef_232, zmod_eq_lem_754, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega)]
    exact hn i hi
  have c₁ : IsAbsZmodEqPred2 g (IsAbsZmodEqPred2 (primeDef_232 p 1 l) (IsZmodEventuallyPred p 1)) (e p i) = 0 := by
    rw [primeDef_232, zmod_eq_lem_754, Equiv.swap_apply_left, hg, matrix_linear_eq_lem_896]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  change IsAbsZmodEqPred2 g (IsAbsZmodEqPred2 (primeDef_232 p 1 l) (absZmodDef_42 s)) (e p i) = 0
  induction s using OnePoint.rec with
  | infty => exact c₀
  | coe c =>
    simp only [absZmodDef_42, IsAbsZmodEqPred2, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.sub_apply,
      LinearMap.smul_apply] at c₀ c₁ ⊢
    rw [c₀, c₁, _root_.smul_zero, sub_zero]
section Descent
variable (i : ConvexMeasureNs142 a b)
theorem inj_mem_lem_6 : Function.Injective i.convexMeasureDef_370 := (convex_measure_eq_lem_5174 _ _).injective
theorem convex_measure_mem_lem_186 {z : N.F} (h : z ∈ Set.range i.convexMeasureDef_370) (g : MatrixLinearNs2728 p) :
    b.convexMeasureDef_370 g z ∈ Set.range i.convexMeasureDef_370 := by
  obtain ⟨x, rfl⟩ := h; exact ⟨a.convexMeasureDef_370 g x, i.convex_measure_eq_lem_6662 g x⟩
theorem closed_mem_lem : IsClosed (Set.range i.convexMeasureDef_370) :=
  (convex_measure_eq_lem_5174 _ _).isClosedEmbedding.isClosed_range
theorem convex_measure_mem_lem_156 (c : ℝ≥0) : ∀ z ∈ Set.range i.convexMeasureDef_370, c • z ∈ Set.range i.convexMeasureDef_370 := by
  rintro _ ⟨x, rfl⟩; exact ⟨c • x, convex_measure_eq_zero_lem_1064 _ _ c x⟩
theorem convex_measure_ne_zero_lem_128 : ∀ z ∈ Set.range i.convexMeasureDef_370, ∀ w ∈ Set.range i.convexMeasureDef_370, z ⊞₂ w ∈ Set.range i.convexMeasureDef_370 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊞₂ y, convex_measure_eq_lem_1150 _ _ x y⟩
variable {Y : ConvexMeasureNs34 b} (hf : Y.f 0 ∈ Set.range i.convexMeasureDef_370) (hh : Y.h 0 ∈ Set.range i.convexMeasureDef_370)
include hf in
theorem convex_measure_mem_lem_318 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : Y.F v ∈ Set.range i.convexMeasureDef_370 := by
  obtain ⟨j, hj : IsZmodEventuallyPred p j v ≠ 0⟩ := Finsupp.ne_iff.1 core_arithmetic_eq_lem_15176
  obtain ⟨g, hg, -⟩ := convex_measure_eq_lem_6276 (convex_measure_eq_lem_5268 j) hj
  have := convex_measure_mem_lem_186 i hf g
  rwa [Y.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), hg, Y.convex_measure_eq_lem_2454 _ _ (inv_ne_zero hj)] at this
include hh in
theorem convex_measure_mem_lem_202 {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) : Y.H φ ∈ Set.range i.convexMeasureDef_370 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := convex_measure_eq_lem_6276 hφ (d := v) core_arithmetic_eq_lem_15176
  have := convex_measure_mem_lem_186 i hh g
  rw [Y.prop_fld_2368 g _ (convex_measure_eq_lem_5268 0)] at this
  exact hg ▸ this
include hf hh in
theorem convex_measure_eq_lem_5176 :
    ConvexMeasureNs1212 a (fun v => Function.invFun i.convexMeasureDef_370 (Y.F v)) fun φ => Function.invFun i.convexMeasureDef_370 (Y.H φ) := by
  have F' : ∀ {v}, v ≠ 0 → i.convexMeasureDef_370 (Function.invFun i.convexMeasureDef_370 (Y.F v)) = Y.F v :=
    fun core_arithmetic_eq_lem_15176 => Function.invFun_eq (convex_measure_mem_lem_318 i hf core_arithmetic_eq_lem_15176)
  have H' : ∀ {φ}, MatrixLinearNs2146 p φ → i.convexMeasureDef_370 (Function.invFun i.convexMeasureDef_370 (Y.H φ)) = Y.H φ :=
    fun hφ => Function.invFun_eq (convex_measure_mem_lem_202 i hh hφ)
  have h_step_hyp_50960 : ∀ x y, tensorLiouvilleDef_126 (i.convexMeasureDef_370 x) (i.convexMeasureDef_370 y) = tensorLiouvilleDef_126 x y := convex_measure_eq_lem_2520 _ _
  have prop_fld_2018 : ∀ x y, i.convexMeasureDef_370 (x ⊞₂ y) = i.convexMeasureDef_370 x ⊞₂ i.convexMeasureDef_370 y := convex_measure_eq_lem_1150 _ _
  have mean' : ∀ x, (i.convexMeasureDef_370 x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := convex_measure_iff_lem_26 _ _
  have matrix_linear_eq_zero_lem_88 : ∀ {x y}, FilteredRingGrading.ConvexMeasureShiftNs (i.convexMeasureDef_370 x) (i.convexMeasureDef_370 y) → FilteredRingGrading.ConvexMeasureShiftNs x y := (convex_measure_eq_lem_2072 _ _).1
  have e₂ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (IsZmodEventuallyPred p 0) h
  have s₂ : MatrixLinearNs2146 p (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) := by
    rw [← zmod_eq_lem_1004, ← zmod_eq_lem_1004, ← zmod_eq_lem_382]; exact matrix_linear_ne_zero_lem_766 e₂
  refine
    { prop_fld_178 := fun g v core_arithmetic_eq_lem_15176 => inj_mem_lem_6 i (by
        rw [i.convex_measure_eq_lem_6662, F' core_arithmetic_eq_lem_15176, F' (g.1.map_ne_zero_iff.2 core_arithmetic_eq_lem_15176), Y.prop_fld_178 g v core_arithmetic_eq_lem_15176])
      prop_fld_2368 := fun g φ hφ => inj_mem_lem_6 i (by rw [i.convex_measure_eq_lem_6662, H' hφ, H' (hφ.IsAbsZmodEqPred2 g), Y.prop_fld_2368 g φ hφ])
      convex_measure_eq_lem_2454 := fun c v hc => by simp only [Y.convex_measure_eq_lem_2454 c v hc]
      convex_measure_ne_zero_lem_106 := fun c φ hc => by simp only [Y.convex_measure_ne_zero_lem_106 c φ hc]
      mean := (mean' _).symm.trans ?_
      matrix_linear_eq_lem_3368 := matrix_linear_eq_zero_lem_88 ?_
      prop_fld_870 := (h_step_hyp_50960 _ _).symm.trans ?_
      prop_fld_1788 := (h_step_hyp_50960 _ _).symm.trans ?_
      prop_fld_784 := (h_step_hyp_50960 _ _).symm.trans ?_
      convex_measure_eq_of_lin_indep_zmod_lem_2 := inj_mem_lem_6 i ?_
      prop_fld_2308 := inj_mem_lem_6 i ?_ }
  all_goals simp only [prop_fld_2018, F' (matrix_linear_ne_zero_lem 0), F' (matrix_linear_ne_zero_lem 1), F' e₂, H' (convex_measure_eq_lem_5268 0),
    H' (convex_measure_eq_lem_5268 1), H' s₂, Y.mean, Y.matrix_linear_eq_lem_3368, Y.prop_fld_870, Y.prop_fld_1788, Y.prop_fld_784, Y.convex_measure_eq_of_lin_indep_zmod_lem_2, Y.prop_fld_2308]
end Descent
theorem convex_measure_prop_lem_1376 (i : ConvexMeasureNs142 a b) {Y : ConvexMeasureNs34 b} (h : ∀ s, Y.convex_measure_eq_lem_6218 s ∈ Set.range i.convexMeasureDef_370) :
    ∃ Z : ConvexMeasureNs34 a, (Z.convexMeasureDef_358 i).Eqv Y := by
  obtain ⟨hf, hh⟩ := convex_measure_mem_of_closed_lem Y (closed_mem_lem i) (convex_measure_mem_lem_156 i) (convex_measure_ne_zero_lem_128 i) 0
    fun _ _ s => convex_measure_mem_lem_186 i (h s) _
  exact ⟨(convex_measure_eq_lem_5176 i hf hh).convexMeasureDef_638, ⟨Function.invFun_eq hf, Function.invFun_eq hh⟩⟩
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureDescentNs
