module

public import Proofs.Measure.MeasurableMeasureIntegrable98
public import Proofs.Measure.MeasureZmodPrimeEq46
import Proofs.Measure.MeasureZmodPrimeEq29
import Proofs.Measure.MeasurablePrimeNnreal3
import Proofs.Measure.MeasureZmodPrimeEq31

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
namespace AuxNs6157
open AuxNs112 AuxNs4545
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X : AuxNs112 a} (B : AuxNs6157 X)
include hM
private theorem of_measurable_lem_17 (γ : aux_sym_4209) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ}
    (h : A ⊆ γ.aux_sym_205 n) : (B.aux_sym_8338 (γ.on hA)).AuxNs5483 := by
  refine ((B.indicator_fld A _ fun _ => rfl).nnreal_lem_42 hM n).congr hM
    (aux_lem_5075 (B.of_nnreal_lem_175 (γ := (aux_sym_4209.aux_decl_6 (p := p)).on hA) fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    exact NNReal.eq <| by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by linarith [hμ.1]), h hμA]; push_cast; ring
  · simp [hμA]
private theorem of_finset_lem_28 (γ : aux_sym_4209) (s : Finset ℤ)
    (hs : MeasurableSet (⋃ n ∈ s, γ.aux_sym_205 n)) : (B.aux_sym_8338 (γ.on hs)).AuxNs5483 := by
  induction s using Finset.induction_on with
  | empty =>
    refine (nnreal_lem_68 hM (B.aux_sym_8338 γ)).congr hM (aux_lem_5075 (B.of_nnreal_lem_175 fun μ _ => ?_))
    simp [aux_sym_4209.on]
  | insert n s hn ih =>
    have hA := s.measurableSet_biUnion fun n _ => γ.measurable_lem_164 n
    have hd : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ ∉ γ.aux_sym_205 n ∩ ⋃ m ∈ s, γ.aux_sym_205 m := fun μ hμ ⟨hn', hs⟩ => by
      obtain ⟨m, hm, hs⟩ := Set.mem_iUnion₂.1 hs
      have hp := aux_sym_4209.aux_lt_lem_633 (p := p)
      refine hn (zpow_right_injective₀ (by linarith) hp.ne' (mul_left_cancel₀ ?_
        ((hn' : _ = _).symm.trans hs)) ▸ hm)
      linarith [hμ.1]
    revert hs
    rw [Finset.set_biUnion_insert]
    refine fun _ => AuxNs5483.aux_sym_39 hM (B.aux_lem_4160 (γ := γ.on (γ.measurable_lem_164 n))
      (γ' := γ.on hA) fun μ hμ => Set.indicator_union_of_notMem_inter (hd μ hμ) γ.1) ?_
      (of_measurable_lem_17 hM B γ _ subset_rfl) (ih _)
    rw [B.aux_sym_4277, ← integral_zero ℝ ℝ]
    refine B.integral_eq_lem_106 fun μ hμ => ?_
    change ((Set.indicator _ γ.1 μ : ℝ≥0) : ℝ) * (Set.indicator _ γ.1 μ : ℝ≥0) = 0
    by_cases h : μ ∈ γ.aux_sym_205 n
    · simp [Set.indicator_of_notMem fun h' => hd μ hμ ⟨h, h'⟩]
    · simp [h]
omit [IsAlgClosed K] hM in
private theorem of_measurable_eventually_lem (γ : aux_sym_4209) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    AuxNs6770 (fun n => B.aux_sym_8338 (γ.on (hA n))) (B.aux_sym_8338 γ) := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  have hI := tendsto_integral_of_dominated_convergence (f := 0) (fun _ => (C : ℝ) ^ 2)
    (fun n => (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const
      2).aestronglyMeasurable) (integrable_const _) (fun n => B.aux_mem_lem_1392.mono fun μ hμ => ?_)
    (B.aux_mem_lem_1392.mono fun μ hμ => ?_)
  · have hs := hI.sqrt
    simp only [Pi.zero_apply, integral_zero, Real.sqrt_zero] at hs
    exact ⟨tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.aux_sym_4449 (γ.on (hA n)) γ).1).symm.trans (Real.sqrt_sq dist_nonneg)),
      tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.aux_sym_4449 (γ.on (hA n)) γ).2).symm.trans (Real.sqrt_sq dist_nonneg))⟩
  · have h₁ : (((A n).indicator γ.1 μ : ℝ≥0) : ℝ) ≤ γ.1 μ :=
      NNReal.coe_le_coe.2 (Set.indicator_le_self _ _ μ)
    have h₂ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (((A n).indicator γ.1 μ : ℝ≥0) - γ.1 μ : ℝ) ^ 2 ≤ _
    nlinarith [((A n).indicator γ.1 μ).2]
  · rcases h μ hμ with h0 | aux_sym_398
    · simp [aux_sym_4209.on, Set.indicator, h0]
    · exact tendsto_const_nhds.congr' (aux_sym_398.mono fun n hn => by simp [aux_sym_4209.on, hn])
theorem aux_lem_11412 (γ : aux_sym_4209)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.aux_sym_8338 γ).AuxNs5483 := by
  have hA := fun N : ℕ =>
    (Finset.Icc (-(N : ℤ)) N).measurableSet_biUnion fun n _ => γ.measurable_lem_164 n
  have hl := of_measurable_eventually_lem B γ hA fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ =>
    (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hn⟩
  exact AuxNs5483.of_tendsto_nhds_lem_27 hM (fun N => of_finset_lem_28 hM B γ _ _) hl.1 hl.2
theorem aux_lem_10317 (γ : aux_sym_4209) : (B.aux_sym_8338 γ.aux_sym_145).AuxNs5483 :=
  aux_lem_11412 hM B γ.aux_sym_145 fun _ => γ.aux_eq_zero_lem_1099
theorem aux_eq_lem_2149 (γ : aux_sym_4209) (s) :
    (B.aux_sym_8338 γ).star 1 (aux_sym_138 p s) = (B.aux_sym_8338 ((γ.auxDef_13334.add γ.primeDef_69).smul 2)).aux_sym_9018 s := by
  have le : ∀ {δ δ' : aux_sym_4209} {c : ℝ≥0}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.aux_sym_8338 δ) (c • B.aux_sym_8338 δ') := fun {δ δ' c} h =>
    (B.aux_lem_59 (γ' := δ'.smul c) h).congr (aux_lem_25646 _) (B.of_nnreal_lem_175 fun _ _ => rfl)
  rw [(B.aux_lem_4160 (γ := γ.primeDef_69.smul 2) (γ' := γ.auxDef_13334.smul 2) (h_step_32211 := (γ.auxDef_13334.add γ.primeDef_69).smul 2)
    fun _ _ => (mul_add _ _ _).trans (add_comm _ _)).aux_sym_9018 s]
  refine eq_of_nnreal_lem_493 hM (aux_lem_10317 hM B γ) (B.aux_lem_59 fun _ => γ.aux_le_lem_79)
    (le fun _ => γ.aux_le_lem_28) (le fun _ => γ.nnreal_le_lem_8) (le fun μ _ => γ.nnreal_le_lem_72 μ)
    (B.aux_sym_258 _ _) ?_ (aux_lem_2535 (B.add _ _ _ fun _ => rfl) (B.smul _ γ _ fun _ => rfl)
      (aux_lem_25646 _) (aux_lem_25646 _))
    (aux_lem_2535 (B.aux_lem_4160 (γ := γ.aux_sym_145.smul 2) (γ' := γ.primeDef_69.smul 2)
      (h_step_32211 := (γ.smul ((p : ℝ≥0) + 1)).add (γ.auxDef_13334.smul 2)) fun _ => γ.aux_decl_453)
      (B.smul _ _ _ fun _ => rfl) (aux_lem_25646 _) (aux_lem_25646 _)) s
  rw [B.aux_sym_4277, ← integral_zero ℝ ℝ]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  change ((2 * γ.primeDef_69.1 μ : ℝ≥0) : ℝ) * ((2 * γ.auxDef_13334.1 μ : ℝ≥0) : ℝ) = 0
  rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.aux_eq_zero_lem_415, mul_zero, NNReal.coe_zero]
theorem aux_eq_lem_741 (γ : aux_sym_4209) : (B.aux_sym_8338 γ).S ^ 2 = γ.measureIntegralDef_2 B.m := by
  rw [AuxNs112.S, show (OnePoint.infty : OnePoint K) = aux_sym_138 p OnePoint.infty by simp [aux_sym_138],
    aux_eq_lem_2149 hM B, aux_eq_lem_3986, ← aux_lem_31733, B.aux_sym_4277, aux_sym_4209.measureIntegralDef_2, ← integral_div]
  refine B.integral_eq_lem_106 fun μ hμ => ?_
  dsimp only [aux_sym_4209.smul, aux_sym_4209.add]
  push_cast
  linear_combination 2 * γ.aux_eq_lem_4340 hμ
private theorem aux_lem_20267 {γ δ : aux_sym_4209} (hδ : (B.aux_sym_8338 δ).AuxNs5483) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - aux_sym_4209.auxDef_10748 p (γ.1 μ) μ) ^ 2) :
    AuxNs6722 (B.aux_sym_8338 γ) (B.aux_sym_8338 δ) := by
  refine ⟨B.aux_sym_258 γ δ, hδ, (sq_eq_sq₀ (aux_sym_6881 _) dist_nonneg).1 ?_⟩
  have hx : γ.measureIntegralDef_2 B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [aux_sym_4209.measureIntegralDef_2, ← integral_div]
    exact B.integral_eq_lem_106 fun μ hμ => by rw [← h μ hμ]; ring
  change (B.aux_sym_8338 γ).S ^ 2 = aux_sym_10411 (B.aux_sym_8338 γ) (B.aux_sym_8338 δ) ^ 2
  rw [aux_eq_lem_741 hM B, hx, B.integral_lem_4, aux_lem_21209 (B.aux_sym_258 γ δ), ← aux_lem_31733, ← aux_lem_31733]
  ring
theorem aux_lem_21982 (γ : aux_sym_4209) : AuxNs6722 (B.aux_sym_8338 γ) (B.aux_sym_8338 γ.aux_sym_145) :=
  aux_lem_20267 hM B (aux_lem_10317 hM B γ) fun μ hμ => by rw [γ.aux_eq_lem_144 hμ]
set_option linter.unusedSectionVars false in
theorem aux_eq_lem_3606 (γ : aux_sym_4209) (i) : aux_sym_2804 (B.aux_sym_5807 γ.auxDef_13334 γ.primeDef_69 i) ^ 2 = γ.measureIntegralDef_2 B.m / 2 := by
  rw [B.integral_eq_lem_35, aux_sym_4209.measureIntegralDef_2, ← integral_div]
  exact B.integral_eq_lem_106 fun μ hμ => by rw [← γ.aux_eq_lem_16308 hμ]; ring
theorem of_nnreal_lem_172 {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    AuxNs6722 (B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145) (B.aux_sym_8338 (aux_sym_4209.const l').aux_sym_145) := by
  refine aux_lem_20267 hM B (aux_lem_10317 hM B _) fun μ hμ => ?_
  have hμ0 : (0 : ℝ) < μ := one_pos.trans_le hμ.1
  have hl : (0 : ℝ) < l := h0
  rw [aux_sym_4209.aux_eq_lem_144 _ hμ, aux_sym_4209.aux_eq_lem_144 _ hμ]
  dsimp only [aux_sym_4209.const]
  rw [aux_sym_4209.aux_eq_lem_1307 hl hμ0]
  rcases aux_sym_4209.aux_sym_2582 (t' := l') hl hμ0 (by exact_mod_cast h) (by exact_mod_cast h') with e | e
    <;> rw [e]; ring
theorem integral_of_nnreal_lem_2 (l : ℝ≥0) (hl : 0 < l) : aux_sym_2804 (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [eq_of_nnreal_lem_5 hM X l, ← (B.of_nnreal_lem_358 l).star hM]
  change (B.aux_sym_8338 (aux_sym_4209.const l)).S ^ 2 = _
  rw [aux_eq_lem_741 hM B, aux_sym_4209.measureIntegralDef_2]
  exact integral_congr_ae (.of_forall fun μ => by
    dsimp only [aux_sym_4209.const]; rw [aux_sym_4209.auxDef_10748, ite_eq_right (by exact_mod_cast hl.ne')])
end AuxNs6157
end aux_sym_4249.aux_sym_1256
