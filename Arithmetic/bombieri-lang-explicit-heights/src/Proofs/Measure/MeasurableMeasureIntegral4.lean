module

public import Proofs.Measure.MeasurableMeasureIntegrable20
public import Proofs.Measure.MeasureZmodPrimeEq13
import Proofs.Measure.MeasureZmodPrimeEq6
import Proofs.Measure.MeasurablePrimeNnreal
import Proofs.Measure.MeasureLinearMapZmodEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
namespace AuxNs6157
open AuxNs112 AuxNs4545
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X : AuxNs112 a} (B : AuxNs6157 X)
include hM
private theorem of_measurable_lem_17 (γ : aux_sym_4209) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ} (h : A ⊆ γ.aux_sym_205 n) :
    (B.aux_sym_8338 (γ.on hA)).AuxNs5483 := by
  have aux_sym_2265 := (B.indicator_fld A (aux_sym_4209.aux_decl_6.on hA) fun _ => rfl).nnreal_lem_42 hM n
  refine aux_sym_2265.congr hM (aux_lem_5075 (B.of_nnreal_lem_175 fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    apply NNReal.coe_injective
    rw [h hμA, NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans hμ.1), mul_comm]
    simp
  · rw [Set.indicator_of_notMem hμA, Set.indicator_of_notMem hμA, mul_zero]
private theorem of_measurable_lem_34 (γ : aux_sym_4209) {A A' : Set ℝ} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : Disjoint A A') (h₁ : (B.aux_sym_8338 (γ.on hA)).AuxNs5483) (h₂ : (B.aux_sym_8338 (γ.on hA')).AuxNs5483) :
    (B.aux_sym_8338 (γ.on (hA.union hA'))).AuxNs5483 := by
  refine AuxNs5483.aux_sym_39 hM (B.add (γ.on hA) (γ.on hA') _ (congrFun (Set.indicator_union_of_disjoint h γ.1))) ?_ h₁ h₂
  rw [B.aux_sym_4277]
  refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  change ((A.indicator γ.1 μ : ℝ≥0) * (A'.indicator γ.1 μ : ℝ≥0) : ℝ) = 0
  by_cases hμ : μ ∈ A
  · simp [Set.indicator_of_notMem (Set.disjoint_left.1 h hμ)]
  · simp [Set.indicator_of_notMem hμ]
private theorem of_finset_lem_28 (γ : aux_sym_4209) (s : Finset ℤ) :
    (B.aux_sym_8338 (γ.on (s.measurableSet_biUnion fun n _ => γ.measurable_lem_164 n))).AuxNs5483 := by
  induction s using Finset.induction_on with
  | empty => exact B.of_measurable_lem_17 hM γ _ (n := 0) (by simp)
  | insert n s _ ih =>
    have hs := s.measurableSet_biUnion fun n _ => γ.measurable_lem_164 n
    have h := B.of_measurable_lem_34 hM γ hs ((γ.measurable_lem_164 n).diff hs) Set.disjoint_sdiff_right ih
      (B.of_measurable_lem_17 hM γ _ Set.sdiff_subset)
    simpa only [Finset.set_biUnion_insert, Set.union_sdiff_self, Set.union_comm] using h
omit [IsAlgClosed K] hM in
private theorem of_measurable_eventually_lem (γ : aux_sym_4209) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    AuxNs6770 (fun n => B.aux_sym_8338 (γ.on (hA n))) (B.aux_sym_8338 γ) := by
  have lim : Tendsto (fun n => ∫ μ, ((γ.on (hA n)).1 μ - γ.1 μ : ℝ) ^ 2 ∂B.m) atTop (𝓝 (∫ _, 0 ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (B.aux_sym_75 γ γ)
      (fun n => .of_forall fun μ => ?_) (B.aux_mem_lem_1392.mono fun μ hμ => tendsto_const_nhds.congr' ?_)
    · exact (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · by_cases hμ : μ ∈ A n
      · simp [aux_sym_4209.on, hμ, mul_self_nonneg]
      · simp [aux_sym_4209.on, hμ, sq]
    · rcases h μ hμ with h | h
      · exact .of_forall fun n => by by_cases hn : μ ∈ A n <;> simp [aux_sym_4209.on, hn, h]
      · exact h.mono fun n hn => by simp [aux_sym_4209.on, hn]
  have root := lim.sqrt
  rw [integral_zero, Real.sqrt_zero] at root
  constructor <;> refine tendsto_iff_dist_tendsto_zero.2 (root.congr fun n => ?_)
  · rw [← (B.aux_sym_4449 _ _).1, Real.sqrt_sq dist_nonneg]
  · rw [← (B.aux_sym_4449 _ _).2, Real.sqrt_sq dist_nonneg]
theorem aux_lem_11412 (γ : aux_sym_4209) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.aux_sym_8338 γ).AuxNs5483 := by
  have lim := B.of_measurable_eventually_lem γ (fun N : ℕ => (Finset.Icc (-N : ℤ) N).measurableSet_biUnion fun n _ => γ.measurable_lem_164 n)
    fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ => (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hn
  exact AuxNs5483.of_tendsto_nhds_lem_27 hM (fun N => B.of_finset_lem_28 hM γ _) lim.1 lim.2
theorem aux_lem_10317 (γ : aux_sym_4209) : (B.aux_sym_8338 γ.aux_sym_145).AuxNs5483 := B.aux_lem_11412 hM _ fun _ => γ.aux_eq_zero_lem_1099
theorem aux_eq_lem_2149 (γ : aux_sym_4209) (s) :
    (B.aux_sym_8338 γ).star 1 (aux_sym_138 p s) = (B.aux_sym_8338 ((γ.auxDef_13334.add γ.primeDef_69).smul 2)).aux_sym_9018 s := by
  have smul := fun c (δ : aux_sym_4209 (p := p)) => B.smul c δ (δ.smul c) fun _ => rfl
  have le : ∀ {c} {δ δ' : aux_sym_4209 (p := p)}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.aux_sym_8338 δ) (c • B.aux_sym_8338 δ') := fun h => (B.aux_lem_59 (γ' := .smul _ _) h).congr (aux_lem_25646 _) (smul _ _)
  have hW := B.add (γ.smul (p + 1)) (γ.auxDef_13334.smul 2) (.add _ _) fun _ => rfl
  have hW' : AuxNs3724 (B.aux_sym_8338 (γ.aux_sym_145.smul 2)) (B.aux_sym_8338 (γ.primeDef_69.smul 2)) _ :=
    B.aux_lem_4160 (h_step_32211 := (γ.smul (p + 1)).add (γ.auxDef_13334.smul 2)) fun _ => γ.aux_decl_453
  have aux_sym_8686 : aux_sym_1324 (B.aux_sym_8338 (γ.primeDef_69.smul 2)) (B.aux_sym_8338 (γ.auxDef_13334.smul 2)) = 0 := by
    rw [B.aux_sym_4277]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((2 * γ.primeDef_69.1 μ : ℝ≥0) * (2 * γ.auxDef_13334.1 μ : ℝ≥0) : ℝ) = 0
    rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.aux_eq_zero_lem_415, mul_zero, NNReal.coe_zero]
  rw [eq_of_nnreal_lem_493 hM (B.aux_lem_10317 hM γ) (B.aux_lem_59 fun _ => γ.aux_le_lem_79) (le fun _ => γ.aux_le_lem_28)
    (le fun _ => γ.nnreal_le_lem_8) (le fun μ _ => γ.nnreal_le_lem_72 μ) (B.aux_sym_258 _ _) aux_sym_8686
    (aux_lem_2535 hW (smul _ _) (aux_lem_25646 _) (aux_lem_25646 _)) (aux_lem_2535 hW' (smul _ _) (aux_lem_25646 _) (aux_lem_25646 _))]
  exact ((B.add _ _ _ fun μ => (mul_add _ _ _).trans (add_comm _ _)).aux_sym_9018 s).symm
theorem aux_eq_lem_741 (γ : aux_sym_4209) : (B.aux_sym_8338 γ).S ^ 2 = γ.measureIntegralDef_2 B.m := by
  rw [← AuxNs112.nnreal_eq_lem (B.aux_sym_8338 γ), ← eq_of_nnreal_lem_110 hM _ 1 (aux_sym_138 p OnePoint.infty), B.aux_eq_lem_2149 hM, aux_eq_lem_3986,
    ← aux_lem_31733, B.aux_sym_4277, ← integral_div]
  refine B.integral_eq_lem_106 fun μ hμ => ?_
  rw [← γ.aux_eq_lem_4340 hμ]
  change ((2 * (γ.auxDef_13334.1 μ + γ.primeDef_69.1 μ) : ℝ≥0) * (2 * (γ.auxDef_13334.1 μ + γ.primeDef_69.1 μ) : ℝ≥0) : ℝ) / 2 = _
  push_cast
  ring
private theorem aux_lem_20267 {γ δ : aux_sym_4209} (hδ : (B.aux_sym_8338 δ).AuxNs5483) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - aux_sym_4209.auxDef_10748 p (γ.1 μ) μ) ^ 2) :
    AuxNs6722 (B.aux_sym_8338 γ) (B.aux_sym_8338 δ) := by
  refine ⟨B.aux_sym_258 γ δ, hδ, (sq_eq_sq₀ (aux_sym_6881 _) dist_nonneg).1 ?_⟩
  change (B.aux_sym_8338 γ).S ^ 2 = aux_sym_10411 _ _ ^ 2
  have e : γ.measureIntegralDef_2 B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [← integral_div]
    exact B.integral_eq_lem_106 fun μ hμ => by rw [← h μ hμ]; ring
  rw [B.aux_eq_lem_741 hM, aux_lem_21209 (B.aux_sym_258 γ δ), e, integral_lem_4, aux_lem_31733, aux_lem_31733]
  ring
theorem aux_lem_21982 (γ : aux_sym_4209) : AuxNs6722 (B.aux_sym_8338 γ) (B.aux_sym_8338 γ.aux_sym_145) :=
  B.aux_lem_20267 hM (B.aux_lem_10317 hM γ) fun _ hμ => by rw [γ.aux_eq_lem_144 hμ]
set_option linter.unusedSectionVars false in
theorem aux_eq_lem_3606 (γ : aux_sym_4209) (i) : aux_sym_2804 (B.aux_sym_5807 γ.auxDef_13334 γ.primeDef_69 i) ^ 2 = γ.measureIntegralDef_2 B.m / 2 := by
  rw [integral_eq_lem_35, aux_sym_4209.measureIntegralDef_2, ← integral_div]
  exact B.integral_eq_lem_106 fun μ hμ => by rw [← γ.aux_eq_lem_16308 hμ]; ring
theorem of_nnreal_lem_172 {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    AuxNs6722 (B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145) (B.aux_sym_8338 (aux_sym_4209.const l').aux_sym_145) := by
  refine B.aux_lem_20267 hM (B.aux_lem_10317 hM _) fun μ hμ => ?_
  have hμ0 := one_pos.trans_le hμ.1
  rw [aux_sym_4209.aux_eq_lem_144 _ hμ, aux_sym_4209.aux_eq_lem_144 _ hμ]
  simp only [aux_sym_4209.const]
  rw [aux_sym_4209.aux_eq_lem_1307 (t := l) h0 hμ0]
  rcases aux_sym_4209.aux_sym_2582 (p := p) (t := l) (t' := l') h0 hμ0 h h' with e | e
  · rw [e]
  · rw [e]
    ring
theorem integral_of_nnreal_lem_2 (l : ℝ≥0) (hl : 0 < l) : aux_sym_2804 (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [eq_of_nnreal_lem_110 hM, ← (B.of_nnreal_lem_358 l).S hM, B.aux_eq_lem_741 hM]
  simp only [aux_sym_4209.measureIntegralDef_2, aux_sym_4209.const, aux_sym_4209.auxDef_10748, NNReal.coe_eq_zero, hl.ne', ↓reduceIte]
end AuxNs6157

end aux_sym_4249.aux_sym_1256
