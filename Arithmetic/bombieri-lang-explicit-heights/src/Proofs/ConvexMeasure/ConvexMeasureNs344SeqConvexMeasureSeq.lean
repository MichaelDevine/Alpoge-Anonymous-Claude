module

public import Proofs.ConvexMeasure.ConvexMeasureNs344BijZmodPrime

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
open CoreArithmeticNs3666 CoreArithmeticNs176

section Seq
variable {Γ : Type} [Fintype Γ]
def ConvexMeasureSeqNs (E : ℕ → towerBound → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), MatrixLinearNs1134 fun ω α => E (i α) ω
variable {E : ℕ → towerBound → Γ} (hE : ConvexMeasureSeqNs E)
include hE
theorem ConvexMeasureSeqNs.mvpoly_poly_eq_lem_28 {a b : ℕ} (h : a ≠ b) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E a) (E b)) :=
  convex_measure_eq_lem_4042 (hE (Fin 2) ⟨![a, b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩) (finTwoArrowEquiv Γ)
theorem ConvexMeasureSeqNs.convex_measure_exists_lem_2 : ∃ g, TendstoStruct2 (E 0) (fun i => E (i + 1)) g := by
  choose g hg using fun i : ℕ =>
    convex_measure_eq_lem_6604 (hE.mvpoly_poly_eq_lem_28 (a := 0) (b := 1) (by simp)) (hE.mvpoly_poly_eq_lem_28 (a := 0) (b := i + 1) (by simp))
  refine ⟨g, fun i => congrArg (Prod.fst ∘ ·) (hg i), fun i => congrArg (Prod.snd ∘ ·) (hg i), fun i => ?_⟩
  refine (convex_measure_ne_lem_56 (E := fun α : Fin (i + 2) => E α) (hE _ Fin.valEmbedding) (Fin.last _)).mono (fun _ _ e => e)
    fun _ _ e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, (Fin.last_pos).ne⟩
  · exact congrFun e ⟨⟨l + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
end Seq

section CoreArithmeticNs1798
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
omit [AddCommGroup Γ] in
theorem ConvexMeasureSeqNs.tendsto_eq_lem_288 {E : ℕ → towerBound → Γ} (hE : ConvexMeasureSeqNs E) {z : (towerBound → Γ) → (towerBound → Γ) → W.M.F}
    (hz : ∀ (g : convexMeasureDef_312) L L', MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 L L') → g • z L L' = z (convex_measure_eq_lem_1760 g L) (convex_measure_eq_lem_1760 g L')) :
    Tendsto (IsPolynomialRingsExistsPred102 fun i => z (E 0) (E (i + 1))) atTop (𝓝 (absDef_484 (E 0) (z (E 0) (E 1)))) := by
  obtain ⟨g, hg⟩ := hE.convex_measure_exists_lem_2
  have matrix_linear_le_lem_662 := hE.mvpoly_poly_eq_lem_28 (a := 0) (b := 1) (by simp)
  have fix : ConvexMeasureConeNs2 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (E 0) (E (0 + 1))) (z (E 0) (E 1)) := fun g e => by
    rw [hz g _ _ matrix_linear_le_lem_662, show convex_measure_eq_lem_1760 g (E 0) = E 0 from congrArg (Prod.fst ∘ ·) e,
      show convex_measure_eq_lem_1760 g (E 1) = E 1 from congrArg (Prod.snd ∘ ·) e]
  have := (tendsto_le_lem_42 hg fix).2
  simp only [hz _ _ _ matrix_linear_le_lem_662, hg.keep] at this
  exact this.congr fun N => deriv_eq_lem_580 fun i _ => congrArg _ (hg.move i)
def convexMeasureDef_140 (c : ℝ≥0) (y : (towerBound → Γ) → W.M.F) (L L' : towerBound → Γ) : W.M.F := y L' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => L ω + L' ω
theorem convex_measure_eq_lem_6028 {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : convexMeasureDef_312) (L L' : towerBound → Γ) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    g • convexMeasureDef_140 c y L L' = convexMeasureDef_140 c y (convex_measure_eq_lem_1760 g L) (convex_measure_eq_lem_1760 g L') := by
  rw [convexMeasureDef_140, convex_measure_eq_lem_3814, smul_comm, hy g _ (convex_measure_eq_lem_7358 h), convex_measure_eq_lem_5350 g (convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 h)).1]
  rfl
theorem ConvexMeasureSeqNs.tendsto_eq_lem_70 {E : ℕ → towerBound → Γ} (hE : ConvexMeasureSeqNs E) {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) :
    Tendsto (IsPolynomialRingsExistsPred102 fun i => convexMeasureDef_140 c y (E 0) (E (i + 1))) atTop (𝓝 (exp_le_of_measurable_lem W c y (E 0))) := by
  rw [convex_measure_eq_lem_2370 hy c (hE.mvpoly_poly_eq_lem_28 (a := 0) (b := 1) (by simp))]
  exact hE.tendsto_eq_lem_288 (convex_measure_eq_lem_6028 hy c)
end CoreArithmeticNs1798

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ}
theorem zmod_eq_zero_lem_56 : zmodZmodDef_58 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [zmodZmodDef_58]
theorem zmod_lt_lem_44 : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  simp [zmodZmodDef_58, ZMod.val_one]
def IsZmodZmodEqPred18 (D : ConvexMeasureNs90 W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : towerBound → ZMod (p ^ n)) : W.M.F :=
  IsZmodZmodEqPred14 D β (IsBijZmodPrimeLtPred p n ∘ L') ⊞₂ IsZmodZmodEqPred14 D (fun _ _ => c) fun ω => IsBijZmodPrimeLtPred p n (L ω) + IsBijZmodPrimeLtPred p n (L' ω)

variable [W.IsDense] (D : ConvexMeasureNs90 W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, ConvexMeasureNs1140 p (β i))
omit [W.IsDense] in
theorem combinatorics_graph_lt_lem_636 {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsBijZmodPrimeLtPred p n ∘ L) (IsBijZmodPrimeLtPred p n ∘ L')) := convex_measure_eq_lem_4042 h ((IsBijZmodPrimeLtPred p n).prodCongr (IsBijZmodPrimeLtPred p n))
omit [W.IsDense] in
theorem zmod_eq_lem_868 (β : ℕ → ℝ → ℝ≥0) (L : towerBound → ZMod (p ^ n)) : IsZmodZmodEqPred14 D β (IsBijZmodPrimeLtPred p n ∘ L) = convexMeasureDef_818 D n β L := by
  rw [IsZmodZmodEqPred14, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_222 (β : ℕ → ℝ → ℝ≥0) (L L' : towerBound → ZMod (p ^ n)) : IsZmodZmodEqPred18 D c β L L' =
    core_arithmetic_prop_lem_1546 (Finset.range n) (fun i => D.zmod_eq_of_measurable_lem_2 (β i) (zmodZmodDef_58 p i ∘ L')) ⊞₂
      core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (fun _ => c) fun ω => zmodZmodDef_58 p i (L ω) + zmodZmodDef_58 p i (L' ω) := by
  rw [IsZmodZmodEqPred18, zmod_eq_lem_868]
  exact congrArg _ (convex_measure_eq_of_zmod_lem_104 D fun _ => rfl)
include hβ
theorem convex_measure_eq_of_zmod_lem_186 (g : convexMeasureDef_312) (L L' : towerBound → ZMod (p ^ n)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    g • IsZmodZmodEqPred18 D c β L L' = IsZmodZmodEqPred18 D c β (convex_measure_eq_lem_1760 g L) (convex_measure_eq_lem_1760 g L') := by
  rw [IsZmodZmodEqPred18, convex_measure_eq_lem_3814]
  exact congrArg₂ _ ((convex_measure_eq_lem_3748 D hβ).eqv g _ (convex_measure_eq_lem_7358 (combinatorics_graph_lt_lem_636 h)))
    ((convex_measure_eq_lem_3748 D fun _ => ConvexMeasureNs1140.const c).eqv g _ (convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 (combinatorics_graph_lt_lem_636 h))))
theorem convex_measure_eq_of_zmod_lem_414 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_lt_hyp_82 : ∀ i μ, β i μ ≤ ϱ) {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    absDef_484 L (IsZmodZmodEqPred18 D c β L L') = convexMeasureDef_818 D n ((fun _ _ => c) ⊓ β) L := by
  rw [← zmod_eq_lem_868, ← convex_measure_eq_lem_3972 D hβ (fun _ => ConvexMeasureNs1140.const c) h0 h_lt_hyp_82 (combinatorics_graph_lt_lem_636 h)]
  exact convex_measure_eq_lem_4194 (fun _ _ e => (IsBijZmodPrimeLtPred p n).injective e) (fun _ _ e => congrArg (IsBijZmodPrimeLtPred p n) e) _

theorem convex_measure_prop_of_zmod_lem_74 (hp : 3 ≤ p) {x : ConvexMeasureNs1340 W (n + 1)} (hx : Eqv x)
    (sum_ne_zero_of_abs_lem : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (n + 1) L) (x L) (convexMeasureDef_818 D (n + 1) β L)) {L L' : towerBound → ZMod (p ^ (n + 1))}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) : MatrixLinearExpansionNs (zmodDef_30 W (n + 1) ![L, L']) (convexMeasureDef_140 c x L L') (IsZmodZmodEqPred18 D c β L L') := by
  have hE : MatrixLinearNs1134 fun ω α => ![L, L'] α ω := by
    convert convex_measure_eq_lem_4042 h (finTwoArrowEquiv _).symm using 1
    funext ω α
    fin_cases α <;> rfl
  have hS := convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 h)
  have e₀ : matrix_linear_prop_of_mvpoly_poly_lem_16 (!![0, 1; 1, 1] 0) ![L, L'] = L' := by funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
  have e₁ : matrix_linear_prop_of_mvpoly_poly_lem_16 (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
  have := artin_galois_eq_lem_7100 (D := D) hE !![0, 1; 1, 1] (by simp [Matrix.isUnit_iff_isUnit_det]) ![β, fun _ _ => c]
    (Fin.forall_fin_two.2 ⟨hβ, fun _ => ConvexMeasureNs1140.const c⟩) ![x L', c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => L ω + L' ω]
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ hx.polynomial_rings_exists_lem (convex_measure_eq_lem_7358 h), e₁.symm ▸ (closed_abs_eq_lem_2 _).1.smul c _ (convex_measure_eq_lem_6708 hS.1)⟩)
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ sum_ne_zero_of_abs_lem L' (convex_measure_eq_lem_7358 h), e₁.symm ▸ convex_measure_iff_lem_332 (t := 0) ?_⟩) hp
  · rw [convex_measure_eq_lem_4176, convex_measure_eq_lem_4176] at this
    have d₀ : ∀ i, zmodZmodDef_18 i (!![0, 1; 1, 1] 0) ![L, L'] = zmodZmodDef_58 p i ∘ L' := fun i => by
      funext ω
      simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, zmod_eq_zero_lem_56, zmod_lt_lem_44]
    have d₁ : ∀ i, zmodZmodDef_18 i (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => zmodZmodDef_58 p i (L ω) + zmodZmodDef_58 p i (L' ω) := fun i => by
      funext ω
      simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, zmod_lt_lem_44]
    simp only [d₀, d₁] at this
    rw [convex_measure_eq_of_zmod_lem_222]
    exact this
  · have const : (fun _ _ => c : ℕ → ℝ → ℝ≥0) = c • fun _ => 1 := by
      funext i μ
      simp
    change (c • IsMvpolyPolyIdealEqZeroPred12 W _) ⊞₂ _ = convexMeasureDef_818 D _ (fun _ _ => c) _ ⊞₂ _
    rw [const, (sum_integral_mem_of_zmod_lem_6 (γ := fun _ => 1) (fun _ => ConvexMeasureNs1140.const 1) hβ c hS).2.1, convex_measure_eq_of_zmod_lem_620 hS]

omit [W.IsDense] in
theorem convex_measure_prop_of_zmod_lem_112 {Ξ h_step_hyp_16826 : W.M.F} (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L'))
    (polynomial_rings_prop_lem_2038 : ∀ i < n, ∀ y, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ L) (zmodZmodDef_58 p i ∘ L')) y → FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) :
    FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (IsZmodZmodEqPred18 D c β L L') := by
  have cone := (abs_prop_lem W.mass matrix_linear_eq_lem_3368).cone
  have deriv_norm_eventually_lem : ∀ i < n, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ L) (zmodZmodDef_58 p i ∘ L')) := fun i hi => convex_measure_iff_lem_102.2
    ⟨(convex_measure_eq_lem_6298 h).comp (zmod_eq_lem_1084 hi), (convex_measure_eq_lem_7358 h).comp (zmod_eq_lem_1084 hi),
      (convex_measure_eq_lem_6820 h).mono (fun _ _ e => congrArg (zmodZmodDef_58 p i) e) fun _ _ e => congrArg (zmodZmodDef_58 p i) e⟩
  rw [convex_measure_eq_of_zmod_lem_222]
  refine cone.box _ (cone.core_arithmetic_prop_lem_1546 fun i hi => ?_) _ (cone.core_arithmetic_prop_lem_1546 fun i hi => ?_) <;> rw [Finset.mem_range] at hi
  · exact polynomial_rings_prop_lem_2038 i hi _ (((D.eqv _ (hβ i)).polynomial_rings_exists_lem (convex_measure_eq_lem_7358 (deriv_norm_eventually_lem i hi))).mono fun _ _ e => congrArg Prod.snd e)
  · exact polynomial_rings_prop_lem_2038 i hi _ (((D.eqv _ (ConvexMeasureNs1140.const c)).polynomial_rings_exists_lem (convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 (deriv_norm_eventually_lem i hi)))).mono
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem convex_measure_eq_of_zmod_lem_400 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : ConvexMeasureConeNs2 (E a) x) (hy : ConvexMeasureConeNs2 (E a) y) :
    convexMeasureDef_746 (zmodDef_30 W n E) x y = convexMeasureDef_746 (matrixDerivDef_4 W n (E a)) x y := by
  obtain ⟨deriv_norm_eventually_lem, ind⟩ := convex_measure_iff_lem_316.1 hE
  have basic : ∀ α, ConvexMeasureConeNs14 (matrixDerivDef_4 W n (E α)) ∧ ConvexMeasureConeNs2 (E α) (matrixDerivDef_4 W n (E α)) := fun α => by
    obtain ⟨Z, -, IsConvexMeasureExistsPred82⟩ := sum_eq_zero_of_submodule_card_lem Unit (deriv_norm_eventually_lem α).1
    obtain ⟨B, hB, -⟩ := (deriv_norm_eventually_lem α).core_arithmetic_ne_zero_lem_424 IsConvexMeasureExistsPred82.symm
    exact (convex_measure_prop_of_zmod_lem_252 (D := D) (deriv_norm_eventually_lem α) hB).2.1
  obtain ⟨𝒦, flat, mem, coreArithmeticDef_824⟩ := convex_measure_mem_lem_294 ind basic
  rw [zmodDef_30, ← Finset.insert_erase (Finset.mem_univ a), convex_measure_eq_lem_5106 flat (Finset.notMem_erase a _) fun α _ => mem α]
  refine convex_measure_eq_lem_7576 (convex_measure_ne_lem_56 hE a).symm (coreArithmeticDef_824 _ ((convex_measure_mem_lem_456 flat).core_arithmetic_prop_lem_1546 fun α _ => mem α))
    ((closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun α hα => (basic α).2.mono fun _ _ e => ?_) (basic a).2 hx hy
  exact congrFun e ⟨α, (Finset.mem_erase.1 hα).1⟩

theorem IsAbsPropPred (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_lt_hyp_82 : ∀ i μ, β i μ ≤ ϱ) {x : ConvexMeasureNs1340 W (n + 1)} (hx : Eqv x)
    (sum_ne_zero_of_abs_lem : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (n + 1) L) (x L) (convexMeasureDef_818 D (n + 1) β L))
    {E : ℕ → towerBound → ZMod (p ^ (n + 1))} (hE : ConvexMeasureSeqNs E) :
    norm_integral_eq_of_measurable_lem (exp_le_of_measurable_lem W c x (E 0)) ^ 2 +
      convexMeasureDef_746 (matrixDerivDef_4 W (n + 1) (E 0)) (exp_le_of_measurable_lem W c x (E 0)) (convexMeasureDef_818 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        norm_integral_eq_of_measurable_lem (convexMeasureDef_818 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have matrix_linear_le_lem_662 := hE.mvpoly_poly_eq_lem_28 (a := 0) (b := 1) (by simp)
  have lim := hE.tendsto_eq_lem_288 (convex_measure_eq_of_zmod_lem_186 D c hβ)
  rw [convex_measure_eq_of_zmod_lem_414 D c hβ h0 h_lt_hyp_82 matrix_linear_le_lem_662] at lim
  refine convex_measure_le_of_tendsto_lem_18 (hE.tendsto_eq_lem_70 hx c) lim fun N => ?_
  have hN : MatrixLinearNs1134 fun ω (α : Fin (N + 2)) => E α ω := hE _ Fin.valEmbedding
  obtain ⟨Z, -, IsConvexMeasureExistsPred82⟩ := sum_eq_zero_of_submodule_card_lem Unit hN.1
  obtain ⟨B, hB, -⟩ := hN.core_arithmetic_ne_zero_lem_424 IsConvexMeasureExistsPred82.symm
  obtain ⟨h_step_hyp_16826, matrix_linear_eq_lem_3368, -, -, -, polynomial_rings_prop_lem_2038⟩ := convex_measure_exists_of_zmod_lem_10 (W := W) (E := fun α : Fin (N + 2) => E α) hN hB
  refine ⟨_, h_step_hyp_16826, matrix_linear_eq_lem_3368, fun i hi => ⟨?_, ?_⟩, (convex_measure_eq_of_zmod_lem_400 D hN 0 ((convex_measure_eq_lem_2622 hx c).polynomial_rings_exists_lem (convex_measure_eq_lem_6298 matrix_linear_le_lem_662))
    ((convex_measure_eq_lem_2480 fun i => (ConvexMeasureNs1140.const c).min (hβ i).1).eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_6298 matrix_linear_le_lem_662))).ge⟩
  · exact convex_measure_prop_of_zmod_lem_112 D c hβ matrix_linear_eq_lem_3368 (hE.mvpoly_poly_eq_lem_28 (by simp)) fun m hm y hy => polynomial_rings_prop_lem_2038 m hm y
      (hy.mono fun _ _ e => Prod.ext (congrFun e 0) (congrFun e ⟨i + 1, by omega⟩))
  · have h := hE.mvpoly_poly_eq_lem_28 (a := 0) (b := i + 1) (by simp)
    let ι : Fin 2 ↪ Fin (N + 2) := ⟨![0, ⟨i + 1, by omega⟩], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]⟩
    have fix : ∀ z : (towerBound → ZMod (p ^ (n + 1))) → (towerBound → ZMod (p ^ (n + 1))) → W.M.F,
        (∀ (g : convexMeasureDef_312) L L', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') → g • z L L' = z (convex_measure_eq_lem_1760 g L) (convex_measure_eq_lem_1760 g L')) →
        ConvexMeasureConeNs2 (fun ω b => E (ι b) ω) (z (E 0) (E (i + 1))) := fun z hz g e => by
      rw [hz g _ _ h, show convex_measure_eq_lem_1760 g (E 0) = E 0 from congrArg (fun f ω => f ω 0) e,
        show convex_measure_eq_lem_1760 g (E (i + 1)) = E (i + 1) from congrArg (fun f ω => f ω 1) e]
    refine (convex_measure_iff_of_zmod_lem_4 (E := fun α : Fin (N + 2) => E α) hN ι (fix _ (convex_measure_eq_lem_6028 hx c)) (fix _ (convex_measure_eq_of_zmod_lem_186 D c hβ))).2 ?_
    convert convex_measure_prop_of_zmod_lem_74 D c hβ hp hx sum_ne_zero_of_abs_lem h using 2
    funext b
    fin_cases b <;> rfl

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
