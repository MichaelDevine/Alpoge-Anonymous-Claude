module

public import Proofs.ConvexMeasure.WittSubspaceNs122ConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (bij_zmod_eq_lem_2 convex_measure_iff_lem_316)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ}

def IsBijZmodPrimeLtPred (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (bij_zmod_eq_lem_2 n)

theorem zmod_eq_lem_1012 {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) :
    zmodZmodDef_58 p i ((IsBijZmodPrimeLtPred p n).symm v) = v ⟨i, hi⟩ := by
  simpa [IsBijZmodPrimeLtPred] using
    congrFun (Equiv.ofBijective_apply_symm_apply _ (bij_zmod_eq_lem_2 (p := p) n) v) ⟨i, hi⟩

private theorem convex_measure_eq_of_zmod_lem_382 (D : ConvexMeasureNs90 W) (γ : ℕ → ℝ → ℝ≥0) (E : towerBound → Fin n → ZMod p) {i : ℕ}
    (hi : i < n) :
    D.zmod_eq_of_measurable_lem_2 (γ i) (zmodZmodDef_58 p i ∘ (IsBijZmodPrimeLtPred p n).symm ∘ E) = D.zmod_eq_of_measurable_lem_2 (γ i) fun ω => E ω ⟨i, hi⟩ :=
  congrArg _ (funext fun _ => zmod_eq_lem_1012 hi _)

def IsZmodZmodEqPred14 (D : ConvexMeasureNs90 W) (γ : ℕ → ℝ → ℝ≥0) (E : towerBound → Fin n → ZMod p) : W.M.F :=
  convexMeasureDef_818 D n γ ((IsBijZmodPrimeLtPred p n).symm ∘ E)

variable [W.IsDense] (D : ConvexMeasureNs90 W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i))
  (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i)) {E E' : towerBound → Fin n → ZMod p}

omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_104 {E : towerBound → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.zmod_eq_of_measurable_lem_2 (γ i) (fun ω => E ω i) = u i) :
    IsZmodZmodEqPred14 D γ E = core_arithmetic_prop_lem_1546 (Finset.range n) u :=
  convex_measure_eq_lem_5068 fun i hi => (convex_measure_eq_of_zmod_lem_382 D γ E (Finset.mem_range.1 hi)).trans (h ⟨i, _⟩)

theorem convex_measure_exists_lem_454 (hE : MatrixLinearNs1134 E) : IsZmodZmodEqPred14 D (fun _ => 1) E = IsMvpolyPolyIdealEqZeroPred12 W E := by
  rw [IsZmodZmodEqPred14, convex_measure_eq_of_zmod_lem_620 (D := D) (hE.comp (convex_measure_eq_lem_4216 _))]
  unfold IsMvpolyPolyIdealEqZeroPred12; congr 2; ext a b; exact (IsBijZmodPrimeLtPred p n).symm.injective.eq_iff

theorem convex_measure_mem_lem_356 (hE : MatrixLinearNs1134 E) : ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, ConvexMeasureNs1140 p (γ i)) → IsZmodZmodEqPred14 D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, h_step_hyp_13302, mem, -, -⟩ := D.flat (E := fun (α : Fin n) ω => E ω α) hE
  exact ⟨𝒦, h_step_hyp_13302, fun γ hγ => (convex_measure_mem_lem_456 h_step_hyp_13302).core_arithmetic_prop_lem_1546 fun i hi =>
    (convex_measure_eq_of_zmod_lem_382 D γ E (Finset.mem_range.1 hi)).symm ▸ mem _ _ (hγ i)⟩

include hγ

theorem convex_measure_eq_lem_3748 : ConvexMeasureStruct116 (IsZmodZmodEqPred14 (n := n) D γ) := by
  have h := convex_measure_eq_lem_2480 (D := D) (j := n) hγ
  exact ⟨h.eqv.comp (convex_measure_eq_lem_4216 _), fun _ hE => h.coreArithmeticDef_824 _ (hE.comp (convex_measure_eq_lem_4216 _))⟩

theorem convex_measure_eq_lem_1506 (hE : MatrixLinearNs1134 E) : IsZmodZmodEqPred14 D γ (fun ω => -E ω) = IsZmodZmodEqPred14 D γ E := by
  have hc := ((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).1 hE).1
  refine convex_measure_eq_lem_5068 fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [convex_measure_eq_of_zmod_lem_382 D γ _ hi, convex_measure_eq_of_zmod_lem_382 D γ _ hi]
  simpa [neg_one_mul] using D.tensor_liouville_prop_lem_2 (hγ i) (hc ⟨i, hi⟩) (c := -1) (neg_ne_zero.2 one_ne_zero)

include hγ'

theorem convex_measure_eq_lem_1080 (hE : MatrixLinearNs1134 E) : IsZmodZmodEqPred14 D (γ + γ') E = IsZmodZmodEqPred14 D γ E ⊞₂ IsZmodZmodEqPred14 D γ' E :=
  (sum_integral_mem_of_zmod_lem_6 (D := D) hγ hγ' 0 (hE.comp (convex_measure_eq_lem_4216 _))).1

theorem convex_measure_eq_lem_5264 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : IsZmodZmodEqPred14 D γ E ⊞₂ IsZmodZmodEqPred14 D γ' E' = core_arithmetic_prop_lem_1546 (Finset.range n) fun i =>
    D.zmod_eq_of_measurable_lem_2 (γ i) (zmodZmodDef_58 p i ∘ (IsBijZmodPrimeLtPred p n).symm ∘ E) ⊞₂
      D.zmod_eq_of_measurable_lem_2 (γ' i) (zmodZmodDef_58 p i ∘ (IsBijZmodPrimeLtPred p n).symm ∘ E') := by
  let F : Fin n ⊕ Fin n → towerBound → ZMod p := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α)
  have hF : MatrixLinearNs1134 fun ω α => F α ω := by
    convert hE.comp
      (convex_measure_eq_lem_4216 (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (ZMod p)).symm) using 1
    funext ω α; cases α <;> rfl
  obtain ⟨𝒦, h_step_hyp_13302, mem, -, -⟩ := D.flat hF
  refine convex_measure_eq_lem_5844 h_step_hyp_13302 (fun i hi => ?_) fun i hi => ?_ <;> rw [Finset.mem_range] at hi
  · rw [convex_measure_eq_of_zmod_lem_382 D γ E hi]; exact mem _ (Sum.inl ⟨i, hi⟩) (hγ i)
  · rw [convex_measure_eq_of_zmod_lem_382 D γ' E' hi]; exact mem _ (Sum.inr ⟨i, hi⟩) (hγ' i)

theorem convex_measure_eq_lem_6946 (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (IsZmodZmodEqPred14 (n := n) D γ) (IsZmodZmodEqPred14 D γ') := by
  intro E E' hE
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω (α : Fin n) => (E ω α, E' ω α) :=
    hE.comp (convex_measure_eq_lem_4216 (Equiv.arrowProdEquivProdArrow _ _ _).symm)
  have hc := ((convex_measure_iff_lem_316 (E := fun α ω => (E ω α, E' ω α))).1 IsConvexMeasureExistsPred82).1
  rw [convex_measure_eq_lem_5264 D hγ hγ' (core_arithmetic_eq_lem_4472 (convex_measure_eq_lem_2390 hE)), convex_measure_eq_lem_5264 D hγ hγ' hE]
  refine convex_measure_eq_lem_5068 fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [convex_measure_eq_of_zmod_lem_382 D γ _ hi, convex_measure_eq_of_zmod_lem_382 D γ' _ hi, convex_measure_eq_of_zmod_lem_382 D γ _ hi]
  exact D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (hc ⟨i, hi⟩)

theorem convex_measure_eq_lem_3972 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_lt_hyp_82 : ∀ i μ, γ i μ ≤ ϱ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    absDef_484 E (IsZmodZmodEqPred14 D γ E' ⊞₂ IsZmodZmodEqPred14 D γ' fun ω => E ω + E' ω) = IsZmodZmodEqPred14 D (γ' ⊓ γ) E := by
  set δ : ℕ → ℝ → ℝ≥0 := γ' ⊓ γ with hδ
  set α : ℕ → ℝ → ℝ≥0 := ϱ⁻¹ • (γ - δ) with hα
  have h_step_hyp_1062 : ∀ i, ConvexMeasureNs1140 p (δ i) := fun i => (hγ' i).min (hγ i).1
  have pb : ∀ i, ConvexMeasureNs1140 p ((γ' - δ) i) := fun i => (hγ' i).core_arithmetic_prop_lem_12 (h_step_hyp_1062 i).1
  have logSuppCoeffDef : ∀ i, ConvexMeasureNs1140 p ((γ - δ) i) := fun i => (hγ i).core_arithmetic_prop_lem_12 (h_step_hyp_1062 i).1
  have pa : ∀ i, ConvexMeasureNs1140 p (α i) := fun i => (logSuppCoeffDef i).smul ϱ⁻¹
  have pc : ∀ i, ConvexMeasureNs1140 p ((1 - α) i) := fun i => (ConvexMeasureNs1140.const 1).core_arithmetic_prop_lem_12 (pa i).1
  have h_exp_le_hyp_114 := convex_measure_eq_lem_7358 hE
  have matrixLinearDef_1088 : ∀ u : towerBound → Fin n → ZMod p, MatrixLinearNs1134 u →
      IsZmodZmodEqPred14 D γ' u = IsZmodZmodEqPred14 D δ u ⊞₂ IsZmodZmodEqPred14 D (γ' - δ) u := fun u hu => by
    rw [← convex_measure_eq_lem_1080 D h_step_hyp_1062 pb hu]; congr 1; funext i μ; exact (add_tsub_cancel_of_le inf_le_left).symm
  have matrix_linear_le_lem_506 : IsZmodZmodEqPred14 D γ E' = IsZmodZmodEqPred14 D δ E' ⊞₂ ϱ • IsZmodZmodEqPred14 D α E' := by
    have hs : ϱ • IsZmodZmodEqPred14 D α E' = IsZmodZmodEqPred14 D (ϱ • α) E' :=
      (sum_integral_mem_of_zmod_lem_6 (D := D) pa pa ϱ (h_exp_le_hyp_114.comp (convex_measure_eq_lem_4216 _))).2.1.symm
    rw [hs, hα, smul_inv_smul₀ h0, ← convex_measure_eq_lem_1080 D h_step_hyp_1062 logSuppCoeffDef h_exp_le_hyp_114]; congr 1; funext i μ
    exact (add_tsub_cancel_of_le inf_le_right).symm
  have compl (u : towerBound → Fin n → ZMod p) (hu : MatrixLinearNs1134 u) : IsZmodZmodEqPred14 D α u ⊞₂ IsZmodZmodEqPred14 D (1 - α) u = IsMvpolyPolyIdealEqZeroPred12 W u := by
    rw [← convex_measure_eq_lem_1080 D pa pc hu, ← convex_measure_exists_lem_454 D hu]; congr 1; funext i μ
    refine add_tsub_cancel_of_le ?_
    calc α i μ = ϱ⁻¹ * (γ i μ - δ i μ) := rfl
      _ ≤ ϱ⁻¹ * ϱ := by gcongr; exact tsub_le_self.trans (h_lt_hyp_82 i μ)
      _ = 1 := inv_mul_cancel₀ h0
  have z : ∀ i μ, (γ' - δ) i μ * α i μ = 0 := fun i μ => by
    rcases le_total (γ' i μ) (γ i μ) with h | h <;> simp [hδ, hα, h]
  rw [matrix_linear_le_lem_506, matrixLinearDef_1088 _ (convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 hE))]
  refine convex_measure_prop_lem_846 (convex_measure_eq_lem_3748 D pa) (convex_measure_eq_lem_3748 D pc) (convex_measure_eq_lem_3748 D h_step_hyp_1062) (convex_measure_eq_lem_3748 D pb)
    ⟨fun g u hu => ?_, fun u hu => ?_⟩ (convex_measure_eq_lem_6946 D pc pc fun _ _ => le_rfl)
    (convex_measure_eq_lem_6946 D h_step_hyp_1062 h_step_hyp_1062 fun _ _ => le_rfl) (fun u u' hu => ?_) (fun _ hu => convex_measure_eq_lem_1506 D h_step_hyp_1062 hu) compl
    (fun u hu => ?_) (fun u hu => ?_) ϱ hE
  · rw [← matrixLinearDef_1088 _ hu, ← matrixLinearDef_1088 _ (hu.convex_measure_eq_lem_1760 g)]; exact (convex_measure_eq_lem_3748 D hγ').eqv g u hu
  · rw [← matrixLinearDef_1088 _ hu]; exact (convex_measure_eq_lem_3748 D hγ').coreArithmeticDef_824 u hu
  · dsimp only; rw [← matrixLinearDef_1088 _ (convex_measure_eq_lem_7358 hu)]; exact convex_measure_eq_lem_6946 D h_step_hyp_1062 hγ' (fun i μ => inf_le_left) u u' hu
  · obtain ⟨𝒦, h_step_hyp_13302, m⟩ := convex_measure_mem_lem_356 D hu
    rw [← compl u hu]; exact (h_step_hyp_13302.add _ (m _ pa) _ (m _ pc) _ (m _ h_step_hyp_1062)).le
  · obtain ⟨𝒦, h_step_hyp_13302, m⟩ := convex_measure_mem_lem_356 D hu
    rw [← compl u hu, h_step_hyp_13302.add _ (m _ pa) _ (m _ pc) _ (m _ pb)]
    have := (sum_integral_mem_of_zmod_lem_6 (D := D) (j := n) pb pa 0 (hu.comp (convex_measure_eq_lem_4216 (IsBijZmodPrimeLtPred p n).symm))).2.2
    simp only [← NNReal.coe_mul, z, NNReal.coe_zero, MeasureTheory.integral_zero,
      Finset.sum_const_zero] at this
    change tensorLiouvilleDef_126 (IsZmodZmodEqPred14 D (γ' - δ) u) (IsZmodZmodEqPred14 D α u) = 0 at this
    rw [this, zero_add]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
