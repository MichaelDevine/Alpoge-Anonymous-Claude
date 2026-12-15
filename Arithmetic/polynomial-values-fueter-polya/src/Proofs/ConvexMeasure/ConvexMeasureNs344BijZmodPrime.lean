module

public import Proofs.ConvexMeasure.ConvexMeasureNs344ConvexMeasureExists

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ}

def IsBijZmodPrimeLtPred (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (bij_zmod_eq_lem_2 n)
theorem zmod_eq_lem_1012 {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) : zmodZmodDef_58 p i ((IsBijZmodPrimeLtPred p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((IsBijZmodPrimeLtPred p n).apply_symm_apply v) ⟨i, hi⟩
def IsZmodZmodEqPred14 (D : ConvexMeasureNs90 W) (γ : ℕ → ℝ → ℝ≥0) (E : towerBound → Fin n → ZMod p) : W.M.F := convexMeasureDef_818 D n γ ((IsBijZmodPrimeLtPred p n).symm ∘ E)

variable [W.IsDense] (D : ConvexMeasureNs90 W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i))
  {E E' : towerBound → Fin n → ZMod p}
omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_104 {E : towerBound → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.zmod_eq_of_measurable_lem_2 (γ i) (fun ω => E ω i) = u i) : IsZmodZmodEqPred14 D γ E = core_arithmetic_prop_lem_1546 (Finset.range n) u :=
  convex_measure_eq_lem_5068 fun i hi => (congrArg _ (funext fun ω => zmod_eq_lem_1012 (Finset.mem_range.1 hi) (E ω))).trans
    (h ⟨i, Finset.mem_range.1 hi⟩)
theorem convex_measure_exists_lem_454 (hE : MatrixLinearNs1134 E) : IsZmodZmodEqPred14 D (fun _ => 1) E = IsMvpolyPolyIdealEqZeroPred12 W E :=
  (convex_measure_eq_of_zmod_lem_620 (convex_measure_eq_lem_4042 hE _)).trans
    (convex_measure_eq_lem_5488 (fun _ _ e => congrArg (IsBijZmodPrimeLtPred p n).symm e) fun _ _ e => (IsBijZmodPrimeLtPred p n).symm.injective e)
theorem convex_measure_mem_lem_356 (hE : MatrixLinearNs1134 E) : ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, ConvexMeasureNs1140 p (γ i)) → IsZmodZmodEqPred14 D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun α ω => E ω α) hE
  refine ⟨𝒦, flat, fun γ hγ => (convex_measure_mem_lem_456 flat).core_arithmetic_prop_lem_1546 fun i hi => ?_⟩
  exact (congrArg (D.zmod_eq_of_measurable_lem_2 (γ i)) (funext fun ω => zmod_eq_lem_1012 (Finset.mem_range.1 hi) (E ω))).symm ▸
    mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
include hγ
theorem convex_measure_eq_lem_3748 : ConvexMeasureStruct116 (IsZmodZmodEqPred14 (n := n) D γ) :=
  ⟨(convex_measure_eq_lem_2480 hγ).eqv.comp (convex_measure_eq_lem_4216 _), fun _ hE => (convex_measure_eq_lem_2480 hγ).coreArithmeticDef_824 _ (convex_measure_eq_lem_4042 hE _)⟩
theorem convex_measure_eq_lem_1506 (hE : MatrixLinearNs1134 E) : IsZmodZmodEqPred14 D γ (fun ω => -E ω) = IsZmodZmodEqPred14 D γ E := by
  refine convex_measure_eq_of_zmod_lem_104 D fun i => ?_
  have := D.tensor_liouville_prop_lem_2 (hγ i) ((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).1 hE |>.1 i) (c := -1) (by simp)
  simp only [neg_mul, one_mul] at this
  exact this.trans (congrArg _ (funext fun ω => (zmod_eq_lem_1012 i.2 (E ω)).symm))
include hγ'
theorem convex_measure_eq_lem_1080 (hE : MatrixLinearNs1134 E) : IsZmodZmodEqPred14 D (γ + γ') E = IsZmodZmodEqPred14 D γ E ⊞₂ IsZmodZmodEqPred14 D γ' E :=
  (sum_integral_mem_of_zmod_lem_6 hγ hγ' 1 (convex_measure_eq_lem_4042 hE _)).1
theorem convex_measure_eq_lem_5264 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : IsZmodZmodEqPred14 D γ E ⊞₂ IsZmodZmodEqPred14 D γ' E' = core_arithmetic_prop_lem_1546 (Finset.range n) fun i =>
    D.zmod_eq_of_measurable_lem_2 (γ i) (zmodZmodDef_58 p i ∘ (IsBijZmodPrimeLtPred p n).symm ∘ E) ⊞₂ D.zmod_eq_of_measurable_lem_2 (γ' i) (zmodZmodDef_58 p i ∘ (IsBijZmodPrimeLtPred p n).symm ∘ E') := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω => Sum.elim (E ω) (E' ω) α)
    (convex_measure_eq_lem_4042 hE (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  refine convex_measure_eq_lem_5844 flat (fun i hi => ?_) fun i hi => ?_
  · exact (congrArg (D.zmod_eq_of_measurable_lem_2 (γ i)) (funext fun ω => zmod_eq_lem_1012 (Finset.mem_range.1 hi) (E ω))).symm ▸
      mem (γ i) (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i)
  · exact (congrArg (D.zmod_eq_of_measurable_lem_2 (γ' i)) (funext fun ω => zmod_eq_lem_1012 (Finset.mem_range.1 hi) (E' ω))).symm ▸
      mem (γ' i) (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)
theorem convex_measure_eq_lem_6946 (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (IsZmodZmodEqPred14 (n := n) D γ) (IsZmodZmodEqPred14 D γ') := fun E E' hE => by
  rw [convex_measure_eq_lem_5264 D hγ hγ' hE, convex_measure_eq_lem_5264 D hγ hγ' (core_arithmetic_eq_lem_4472 (convex_measure_eq_lem_2390 hE))]
  refine convex_measure_eq_lem_5068 fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  simp only [Function.comp_def, zmod_eq_lem_1012 hi, Pi.add_apply]
  refine D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (convex_measure_iff_lem_102.2 ⟨?_, ?_, ?_⟩)
  · exact ((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).1 (convex_measure_eq_lem_6298 hE)).1 _
  · exact ((convex_measure_iff_lem_316 (E := fun α ω => E' ω α)).1 (convex_measure_eq_lem_7358 hE)).1 _
  · exact (convex_measure_eq_lem_6820 hE).mono (fun _ _ e => congrFun e _) fun _ _ e => congrFun e _

theorem convex_measure_eq_lem_3972 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_lt_hyp_82 : ∀ i μ, γ i μ ≤ ϱ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    absDef_484 E (IsZmodZmodEqPred14 D γ E' ⊞₂ IsZmodZmodEqPred14 D γ' fun ω => E ω + E' ω) = IsZmodZmodEqPred14 D (γ' ⊓ γ) E := by
  have polynomialRingsDef_452 : ∀ i, ConvexMeasureNs1140 p ((γ' ⊓ γ) i) := fun i => (hγ' i).min (hγ i).1
  have pa : ∀ i, ConvexMeasureNs1140 p ((ϱ⁻¹ • (γ - γ')) i) := fun i => ((hγ i).core_arithmetic_prop_lem_12 (hγ' i).1).smul ϱ⁻¹
  have pb : ∀ i, ConvexMeasureNs1140 p ((γ' - γ) i) := fun i => (hγ' i).core_arithmetic_prop_lem_12 (hγ i).1
  have pc : ∀ i, ConvexMeasureNs1140 p ((1 - ϱ⁻¹ • (γ - γ')) i) := fun i => (ConvexMeasureNs1140.const 1).core_arithmetic_prop_lem_12 (pa i).1
  have ac : ϱ⁻¹ • (γ - γ') + (1 - ϱ⁻¹ • (γ - γ')) = fun _ => 1 := by
    funext i μ
    refine add_tsub_cancel_of_le ?_
    change ϱ⁻¹ * (γ i μ - γ' i μ) ≤ 1
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 h0), mul_one]
    exact tsub_le_self.trans (h_lt_hyp_82 i μ)
  have xa : γ' ⊓ γ + ϱ • ϱ⁻¹ • (γ - γ') = γ := by
    rw [smul_inv_smul₀ h0]
    funext i μ
    exact (add_comm _ _).trans ((congrArg _ (min_comm _ _)).trans tsub_add_min)
  have coreArithmeticDef_2134 : γ' ⊓ γ + (γ' - γ) = γ' := funext₂ fun i μ => (add_comm _ _).trans tsub_add_min
  have compl : ∀ E : towerBound → Fin n → ZMod p, MatrixLinearNs1134 E →
      IsZmodZmodEqPred14 D (ϱ⁻¹ • (γ - γ')) E ⊞₂ IsZmodZmodEqPred14 D (1 - ϱ⁻¹ • (γ - γ')) E = IsMvpolyPolyIdealEqZeroPred12 W E := fun E hE => by
    rw [← convex_measure_eq_lem_1080 D pa pc hE, ac, convex_measure_exists_lem_454 D hE]
  have add : ∀ δ : ℕ → ℝ → ℝ≥0, (∀ i, ConvexMeasureNs1140 p (δ i)) → ∀ E : towerBound → Fin n → ZMod p, MatrixLinearNs1134 E →
      tensorLiouvilleDef_126 (IsZmodZmodEqPred14 D δ E) (IsMvpolyPolyIdealEqZeroPred12 W E) = tensorLiouvilleDef_126 (IsZmodZmodEqPred14 D δ E) (IsZmodZmodEqPred14 D (ϱ⁻¹ • (γ - γ')) E) +
        tensorLiouvilleDef_126 (IsZmodZmodEqPred14 D δ E) (IsZmodZmodEqPred14 D (1 - ϱ⁻¹ • (γ - γ')) E) := fun δ hδ E hE => by
    obtain ⟨𝒦, flat, mem⟩ := convex_measure_mem_lem_356 D hE
    rw [← compl E hE, flat.add _ (mem _ pa) _ (mem _ pc) _ (mem _ hδ)]
  have sum : ∀ E : towerBound → Fin n → ZMod p, MatrixLinearNs1134 E → IsZmodZmodEqPred14 D (γ' ⊓ γ) E ⊞₂ IsZmodZmodEqPred14 D (γ' - γ) E = IsZmodZmodEqPred14 D γ' E := fun E hE => by
    rw [← convex_measure_eq_lem_1080 D polynomialRingsDef_452 pb hE, coreArithmeticDef_2134]
  have := convex_measure_prop_lem_846 (convex_measure_eq_lem_3748 D pa) (convex_measure_eq_lem_3748 D pc) (convex_measure_eq_lem_3748 D polynomialRingsDef_452) (convex_measure_eq_lem_3748 D pb)
    ⟨fun g E hE => by rw [sum E hE, sum _ (hE.convex_measure_eq_lem_1760 g), (convex_measure_eq_lem_3748 D hγ').eqv g E hE],
      fun E hE => by rw [sum E hE]; exact (convex_measure_eq_lem_3748 D hγ').coreArithmeticDef_824 E hE⟩
    (convex_measure_eq_lem_6946 D pc pc fun _ _ => le_rfl) (convex_measure_eq_lem_6946 D polynomialRingsDef_452 polynomialRingsDef_452 fun _ _ => le_rfl)
    (fun E E' hE => by
      beta_reduce
      rw [sum E' (convex_measure_eq_lem_7358 hE)]
      exact convex_measure_eq_lem_6946 D polynomialRingsDef_452 hγ' (fun _ _ => min_le_left _ _) E E' hE)
    (fun E hE => convex_measure_eq_lem_1506 D polynomialRingsDef_452 hE) compl (fun E hE => (add _ polynomialRingsDef_452 E hE).le) (fun E hE => ?_) ϱ hE
  · rwa [sum _ (convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 hE)), IsZmodZmodEqPred14, IsZmodZmodEqPred14, ← (sum_integral_mem_of_zmod_lem_6 pa pa ϱ (convex_measure_eq_lem_4042 (convex_measure_eq_lem_7358 hE) _)).2.1,
      ← (sum_integral_mem_of_zmod_lem_6 (γ' := ϱ • ϱ⁻¹ • (γ - γ')) polynomialRingsDef_452 (fun i => (pa i).smul ϱ) 1 (convex_measure_eq_lem_4042 (convex_measure_eq_lem_7358 hE) _)).1,
      xa] at this
  · rw [add _ pb E hE, IsZmodZmodEqPred14, IsZmodZmodEqPred14, (sum_integral_mem_of_zmod_lem_6 pb pa 1 (convex_measure_eq_lem_4042 hE _)).2.2, Finset.sum_eq_zero, zero_add]
    refine fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    rcases le_total (γ i μ) (γ' i μ) with h | h <;> simp [tsub_eq_zero_of_le h]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
