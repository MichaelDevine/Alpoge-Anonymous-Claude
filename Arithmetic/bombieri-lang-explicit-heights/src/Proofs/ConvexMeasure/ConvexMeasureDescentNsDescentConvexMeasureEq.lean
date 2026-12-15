module

public import Proofs.ConvexMeasure.ConvexMeasureNs1926ZmodNe4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureDescentNs
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1926
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}

theorem convex_measure_eq_lem_6276 {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = φ := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![(φ d)⁻¹ • d] ![φ] (by simpa using hφ) (by simp [hd])
  exact ⟨g, hg 0⟩

theorem convex_measure_mem_of_closed_lem (Y : ConvexMeasureNs34 a) {𝒦 : Set M.F} (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ) (h : ∀ l > n, ∀ s, a.convexMeasureDef_370 (primeDef_232 p 1 l) (Y.convex_measure_eq_lem_6218 s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  have lim : ∀ s z, Tendsto (IsAbsPropPred60 fun l => a.convexMeasureDef_370 (primeDef_232 p 1 (l + n + 1)) (Y.convex_measure_eq_lem_6218 s)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • z)) → z ∈ 𝒦 := fun s z hz => by
    have det_eq_lem_278 := hc.mem_of_tendsto hz (.of_forall fun k =>
      convex_measure_mem_lem_100 (convex_measure_prop_lem_108 hs hb) k fun l _ => h _ (by omega) s)
    simpa [← mul_smul] using hs 2 _ det_eq_lem_278
  exact ⟨lim _ _ (Y.tendsto_zmod_eq_lem n).1, lim _ _ (Y.tendsto_zmod_eq_lem n).2⟩

theorem abs_le_lem_1024 (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ tensorLiouvilleDef_126 z u}, c • z ∈ {z | 0 ≤ tensorLiouvilleDef_126 z u} := fun z hz => by
  rw [Set.mem_ofPred_eq, convex_measure_eq_lem_1146]
  exact mul_nonneg c.2 hz
theorem abs_eq_zero_lem_380 (u : M.F) : ∀ z ∈ {z | 0 ≤ tensorLiouvilleDef_126 z u}, ∀ w ∈ {z | 0 ≤ tensorLiouvilleDef_126 z u}, z ⊞₂ w ∈ {z | 0 ≤ tensorLiouvilleDef_126 z u} :=
  fun _ hz _ hw => convex_measure_mem_lem_386 (abs_le_lem_972 u).2 (abs_le_lem_1024 u) hz hw

theorem convex_measure_eq_zero_lem_98 (X : ConvexMeasureNs34 a) (g : MatrixLinearNs2728 p) {u : M.F}
    (h : ∀ s t, s ≠ t → tensorLiouvilleDef_126 u (X.F (g.1 (absZmodDef_34 s))) + tensorLiouvilleDef_126 u (X.H (IsAbsZmodEqPred2 g (absZmodDef_42 t))) = 0) (s) :
    tensorLiouvilleDef_126 u (a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s)) = 0 := by
  have pair : ∀ s t, s ≠ t → tensorLiouvilleDef_126 u (a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s)) + tensorLiouvilleDef_126 u (a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 t)) = 0 := fun s t hst => by
    refine le_antisymm (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_230 ((convex_measure_eq_lem_2072 _ _).2 (X.matrix_linear_eq_lem_6532 hst)) u) ?_
    rw [convex_measure_eq_lem_6890, convex_measure_eq_lem_6890, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    linarith [h s t hst, h t s hst.symm, convex_measure_le_lem_3684 u (X.F (g.1 (absZmodDef_34 s))) (X.H (IsAbsZmodEqPred2 g (absZmodDef_42 s))),
      convex_measure_le_lem_3684 u (X.F (g.1 (absZmodDef_34 t))) (X.H (IsAbsZmodEqPred2 g (absZmodDef_42 t)))]
  obtain ⟨t, v, h₁, h₂, h₃⟩ := convex_measure_exists_of_zmod_lem_2 s
  linarith [pair _ _ h₁, pair _ _ h₂, pair _ _ h₃]

theorem matrix_linear_eventually_of_zmod_lem (g : MatrixLinearNs2728 p) {n : ℕ} (hn : ∀ i < n, IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, IsAbsZmodEqPred2 (g * primeDef_232 p 1 l) (absZmodDef_42 s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (MatrixLinearNs2728.matrix_linear_eventually_lem_62 g)
  refine ⟨N + n, fun l hl s i hi => ?_⟩
  have mul : ∀ j, IsAbsZmodEqPred2 (g * primeDef_232 p 1 l) (IsZmodEventuallyPred p j) = IsAbsZmodEqPred2 g (IsZmodEventuallyPred p (Equiv.swap 1 l j)) := fun j => by
    rw [← zmod_eq_lem_754 _ (prime_eventually_lem_8 1 l)]
    rfl
  have h₀ : IsAbsZmodEqPred2 (g * primeDef_232 p 1 l) (IsZmodEventuallyPred p 0) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega), hn i hi]
  have h₁ : IsAbsZmodEqPred2 (g * primeDef_232 p 1 l) (IsZmodEventuallyPred p 1) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_left, hN l (by omega), matrix_linear_eq_lem_896, ite_eq_right (by omega)]
  rcases s with _ | s
  · exact h₀
  · change s • IsAbsZmodEqPred2 (g * primeDef_232 p 1 l) (IsZmodEventuallyPred p 0) (e p i) - IsAbsZmodEqPred2 (g * primeDef_232 p 1 l) (IsZmodEventuallyPred p 1) (e p i) = 0
    rw [h₀, h₁, _root_.smul_zero, sub_zero]

section Descent
variable (i : ConvexMeasureNs142 a b)
theorem inj_mem_lem_6 : Function.Injective i.convexMeasureDef_370 := (convex_measure_eq_lem_5174 _ _).injective
theorem convex_measure_mem_lem_186 {z : N.F} (h : z ∈ Set.range i.convexMeasureDef_370) (g : MatrixLinearNs2728 p) : b.convexMeasureDef_370 g z ∈ Set.range i.convexMeasureDef_370 := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, i.convex_measure_eq_lem_6662 g x⟩
theorem closed_mem_lem : IsClosed (Set.range i.convexMeasureDef_370) := (convex_measure_eq_lem_5174 _ _).isClosedEmbedding.isClosed_range
theorem convex_measure_mem_lem_156 (c : ℝ≥0) : ∀ z ∈ Set.range i.convexMeasureDef_370, c • z ∈ Set.range i.convexMeasureDef_370 := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, convex_measure_eq_zero_lem_1064 _ _ c x⟩
theorem convex_measure_ne_zero_lem_128 : ∀ z ∈ Set.range i.convexMeasureDef_370, ∀ w ∈ Set.range i.convexMeasureDef_370, z ⊞₂ w ∈ Set.range i.convexMeasureDef_370 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, convex_measure_eq_lem_1150 _ _ x y⟩
variable {Y : ConvexMeasureNs34 b} (hf : Y.f 0 ∈ Set.range i.convexMeasureDef_370) (hh : Y.h 0 ∈ Set.range i.convexMeasureDef_370)
include hf in
theorem convex_measure_mem_lem_318 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : Y.F v ∈ Set.range i.convexMeasureDef_370 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 core_arithmetic_eq_lem_15176
  obtain ⟨g, hg, -⟩ := convex_measure_eq_lem_6276 (d := v) (convex_measure_eq_lem_5268 j) hj
  rw [← Y.convex_measure_eq_lem_2454 _ v (inv_ne_zero hj), show (v j)⁻¹ • v = g.1 (e p 0) from hg.symm, ← Y.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0)]
  exact convex_measure_mem_lem_186 i hf g
include hh in
theorem convex_measure_mem_lem_202 {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) : Y.H φ ∈ Set.range i.convexMeasureDef_370 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := convex_measure_eq_lem_6276 (d := v) hφ core_arithmetic_eq_lem_15176
  rw [← hg, ← Y.prop_fld_2368 g _ (convex_measure_eq_lem_5268 0)]
  exact convex_measure_mem_lem_186 i hh g
include hf hh in
theorem convex_measure_eq_lem_5176 :
    ConvexMeasureNs1212 a (fun v => Function.invFun i.convexMeasureDef_370 (Y.F v)) fun φ => Function.invFun i.convexMeasureDef_370 (Y.H φ) := by
  have F : ∀ {v}, v ≠ 0 → i.convexMeasureDef_370 (Function.invFun i.convexMeasureDef_370 (Y.F v)) = Y.F v := fun core_arithmetic_eq_lem_15176 =>
    Function.invFun_eq (convex_measure_mem_lem_318 i hf core_arithmetic_eq_lem_15176)
  have H : ∀ {φ}, MatrixLinearNs2146 p φ → i.convexMeasureDef_370 (Function.invFun i.convexMeasureDef_370 (Y.H φ)) = Y.H φ := fun hφ =>
    Function.invFun_eq (convex_measure_mem_lem_202 i hh hφ)
  have integral_eq_lem_164 : ∀ x y, tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 (i.convexMeasureDef_370 x) (i.convexMeasureDef_370 y) := fun x y => (convex_measure_eq_lem_2520 _ _ x y).symm
  have box : ∀ x y, i.convexMeasureDef_370 (x ⊞₂ y) = i.convexMeasureDef_370 x ⊞₂ i.convexMeasureDef_370 y := convex_measure_eq_lem_1150 _ _
  have F₀ := F (matrix_linear_ne_zero_lem 0)
  have F₁ := F (matrix_linear_ne_zero_lem 1)
  have H₀ := H (convex_measure_eq_lem_5268 0)
  have H₁ := H (convex_measure_eq_lem_5268 1)
  have F₀₁ : e p 0 + e p 1 ≠ 0 := zmod_eq_lem_692 (p := p) ▸ matrix_linear_ne_zero_of_zmod_lem_20 _
  have h_step_hyp_5970 : MatrixLinearNs2146 p (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) := by simpa [zmod_eq_lem_382] using matrix_linear_ne_zero_lem_766 F₀₁
  refine ⟨fun g d hd => inj_mem_lem_6 i ?_, fun g φ hφ => inj_mem_lem_6 i ?_, fun c d hc => by rw [Y.convex_measure_eq_lem_2454 c d hc],
    fun c φ hc => by rw [Y.convex_measure_ne_zero_lem_106 c φ hc], ?_, ?_, ?_, ?_, ?_, inj_mem_lem_6 i ?_, inj_mem_lem_6 i ?_⟩
  · rw [i.convex_measure_eq_lem_6662, F hd, F (g.1.map_ne_zero_iff.2 hd), Y.prop_fld_178 g d hd]
  · rw [i.convex_measure_eq_lem_6662, H hφ, H (hφ.IsAbsZmodEqPred2 g), Y.prop_fld_2368 g φ hφ]
  · exact (convex_measure_iff_lem_26 _ (i.matrixLinearDef_900 Unit) _).symm.trans (F₀.symm ▸ Y.mean :)
  · exact (convex_measure_eq_lem_2072 _ (i.matrixLinearDef_900 Unit)).1 (F₀.symm ▸ H₀.symm ▸ Y.matrix_linear_eq_lem_3368 :)
  · rw [integral_eq_lem_164, F₀, F₁, Y.prop_fld_870]
  · rw [integral_eq_lem_164, F₀, H₁, Y.prop_fld_1788]
  · rw [integral_eq_lem_164, H₀, H₁, Y.prop_fld_784]
  · rw [box, box, F F₀₁, F₀, F₁, Y.convex_measure_eq_of_lin_indep_zmod_lem_2]
  · rw [box, box, H h_step_hyp_5970, H₀, H₁, Y.prop_fld_2308]
end Descent
theorem convex_measure_prop_lem_1376 (i : ConvexMeasureNs142 a b) {Y : ConvexMeasureNs34 b} (h : ∀ s, Y.convex_measure_eq_lem_6218 s ∈ Set.range i.convexMeasureDef_370) :
    ∃ Z : ConvexMeasureNs34 a, (Z.convexMeasureDef_358 i).Eqv Y := by
  obtain ⟨hf, hh⟩ := convex_measure_mem_of_closed_lem Y (closed_mem_lem i) (convex_measure_mem_lem_156 i) (convex_measure_ne_zero_lem_128 i) 0
    fun l _ s => convex_measure_mem_lem_186 i (h s) _
  exact ⟨(convex_measure_eq_lem_5176 i hf hh).convexMeasureDef_638, Function.invFun_eq hf, Function.invFun_eq hh⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureDescentNs
