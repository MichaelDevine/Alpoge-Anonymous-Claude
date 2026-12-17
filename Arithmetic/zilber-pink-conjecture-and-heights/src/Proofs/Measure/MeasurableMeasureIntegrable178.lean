module
public import Proofs.Measure.MeasurableMeasureIntegrable153
public import Proofs.Measure.MeasurableMeasurePrimeEq8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

omit [Fact p.Prime] in
private theorem aux_lem_19624 : IsFiniteMeasure (measureEnnrealDef p) := by
  constructor
  unfold measureEnnrealDef
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]


private theorem le_of_measurable_zmod_lem (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)}
    (hF : AuxNs6901 E₁ E₂ v L L') :
    aux_decl_156 p n (a + c) (auxDef_5939 m (aux_sym_9676 U)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9676 U) ≤
      aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L')) (zmodNnrealFinsetDef S n N' U m E₁ E₂) := by
  have hb : AuxNs5949 n (auxDef_5939 (m + 1) (aux_sym_9676 U)) := of_measurable_lem_19 hW hU hUI (by omega)
  have he : AuxNs5949 n (auxDef_5939 m (aux_sym_9676 U)) := of_measurable_lem_19 hW hU hUI hm.le
  have hint : ∀ j, ∀ μ ∈ aux_decl_165 p, auxDef_5939 m (aux_sym_9676 U) j μ ≤ auxDef_5939 (m + 1) (aux_sym_9676 U) j μ ∧
      auxDef_5939 (m + 1) (aux_sym_9676 U) (j + 1) μ ≤ auxDef_5939 m (aux_sym_9676 U) j μ := by
    intro j μ _
    simp only [auxDef_5939]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  have hsum : ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a j ⊓ c j))
      (aux_sym_9833.aux_sym_23 p (auxDef_5939 (m + 1) (aux_sym_9676 U) j - auxDef_5939 m (aux_sym_9676 U) j)) =
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9676 U) := by
    rw [Finset.sum_eq_single m]
    · simp [auxDef_5939, AuxNs4630.aux_eq_lem_9078 hUI]
    · intro j _ hj
      have h0 : auxDef_5939 (m + 1) (aux_sym_9676 U) j - auxDef_5939 m (aux_sym_9676 U) j = 0 := by
        simp only [auxDef_5939]
        split_ifs <;> first | exact tsub_self _ | (exfalso; omega)
      rw [h0]
      simp [integralPrimeNnrealDef, aux_sym_9833.aux_sym_23]
    · intro h
      exact absurd (Finset.mem_range.2 hm) h
  have hg := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hN' hE (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L')
  have hl : ∀ w ∈ N', aux_decl_156 p n (a + c) (auxDef_5939 m (aux_sym_9676 U)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9676 U) ≤
      aux_sym_6129 (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L') (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) := by
    intro w _
    have h := finset_sum_le_of_zmod_lem_6 S ha hc hb he hint hE hF w
    rwa [hsum] at h
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hc0 : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
  have hk : (N'.card : ℝ)⁻¹ * N'.card = 1 := inv_mul_cancel₀ hc0.ne'
  calc aux_decl_156 p n (a + c) (auxDef_5939 m (aux_sym_9676 U)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9676 U)
      = (N'.card : ℝ)⁻¹ * (N'.card * (aux_decl_156 p n (a + c) (auxDef_5939 m (aux_sym_9676 U)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9676 U))) := by
        rw [← mul_assoc, hk, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ _ := hg

private theorem finset_sum_le_of_measurable_lem_2 (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (hC : AuxNs5949 n C) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (h_step_14736 : ∀ i, MeasurableSet (U i)) (aux_sym_6465 : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = aux_decl_165 p) (hUI : ∀ i, U i ⊆ aux_decl_165 p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)}
    (hF : AuxNs6901 E₁ E₂ v L L') :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (auxDef_11240 n U A C q.1 q.2 : ℝ) *
        (aux_decl_156 p n (a + c) (auxDef_5939 q.1 (aux_sym_9676 (U q.2))) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a q.1 ⊓ c q.1)) (aux_sym_9676 (U q.2))) +
      aux_decl_156 p n (a + c) (nnrealFinsetSumDef_3 n U A C) ≤
    aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L')) (zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂) := by
  have hφ := of_measurable_i_union_lem hC h_step_14736 aux_sym_6465 hpos hUc hAC
  unfold zmodNnrealFinsetDef_22 zmodNnrealFinsetDef_19
  refine le_trans ?_ (aux_lem_27896 _ _ _)
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (sum_lem_175 _ _ _)
    refine Finset.sum_le_sum fun q hq => ?_
    rw [eq_of_nnreal_lem_359]
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    exact mul_le_mul_of_nonneg_left (le_of_measurable_zmod_lem S hW hN' hE (h_step_14736 q.2) (hUI q.2) hm ha hc hF) (NNReal.coe_nonneg _)
  · rw [AuxNs4528.aux_eq_lem_8995]
    have h := finset_sum_le_of_zmod_lem_6 S ha hc hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m))
        (aux_sym_9833.aux_sym_23 p (nnrealFinsetSumDef_3 n U A C m - nnrealFinsetSumDef_3 n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [integralPrimeNnrealDef, aux_sym_9833.aux_sym_23]
    linarith

omit [Fact p.Prime] in
private theorem aux_lt_lem_1154 : ∀ᵐ μ : ℝ ∂(measureEnnrealDef p), μ < (p : ℝ) := by
  unfold measureEnnrealDef
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ using hμ.2

omit [Fact p.Prime] in
private theorem integrable_of_measurable_nnreal_lem_2 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ : ℝ, μ < (p : ℝ) → g μ ≤ B') : Integrable (fun μ => (f μ : ℝ) * g μ) (measureEnnrealDef p) := by
  have := aux_lem_19624 (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable (B * B') ?_
  filter_upwards [aux_lt_lem_1154 (p := p)] with μ hμ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast hfB μ) (by exact_mod_cast hgB μ hμ) (by positivity) (by positivity)

private theorem sum_eq_of_integrable_nnreal_lem {κ : Type} (s : Finset κ) (F : ℝ → ℝ≥0) (w : κ → ℝ≥0) (g : κ → ℝ → ℝ≥0)
    (hi : ∀ k ∈ s, Integrable (fun μ => (F μ : ℝ) * g k μ) (measureEnnrealDef p)) :
    integralPrimeNnrealDef p F (fun μ => ∑ k ∈ s, w k * g k μ) = ∑ k ∈ s, (w k : ℝ) * integralPrimeNnrealDef p F (g k) := by
  unfold integralPrimeNnrealDef
  simp only [NNReal.coe_sum, NNReal.coe_mul, Finset.mul_sum]
  rw [integral_finsetSum s fun k hk => ((hi k hk).const_mul (w k : ℝ)).congr
    (Filter.Eventually.of_forall fun μ => by dsimp only; ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

private theorem eq_of_integrable_nnreal_lem (F g h : ℝ → ℝ≥0) (hg : Integrable (fun μ => (F μ : ℝ) * g μ) (measureEnnrealDef p))
    (hh : Integrable (fun μ => (F μ : ℝ) * h μ) (measureEnnrealDef p)) :
    integralPrimeNnrealDef p F (fun μ => g μ + h μ) = integralPrimeNnrealDef p F g + integralPrimeNnrealDef p F h := by
  unfold integralPrimeNnrealDef
  simp only [NNReal.coe_add, mul_add]
  exact integral_add hg hh

omit [Fact p.Prime] in
private theorem measurable_le_lem_8 {U : Set ℝ} (hU : MeasurableSet U) :
    Measurable (aux_sym_9676 U) ∧ ∀ μ : ℝ, μ < (p : ℝ) → aux_sym_9676 U μ ≤ (p : ℝ).toNNReal := by
  refine ⟨Measurable.indicator measurable_real_toNNReal hU, fun μ hμ => ?_⟩
  by_cases h : μ ∈ U
  · simp only [aux_sym_9676, Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal hμ.le
  · simp [aux_sym_9676, Set.indicator_of_notMem h]

private theorem finset_sum_mem_of_measurable_lem_2 (hA : AuxNs5949 n A) (hC : AuxNs5949 n C)
    (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (h_step_14736 : ∀ i, MeasurableSet (U i)) (aux_sym_6465 : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = aux_decl_165 p) (hUI : ∀ i, U i ⊆ aux_decl_165 p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (auxDef_11240 n U A C q.1 q.2 : ℝ) *
        (aux_decl_156 p n (a + c) (auxDef_5939 q.1 (aux_sym_9676 (U q.2))) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a q.1 ⊓ c q.1)) (aux_sym_9676 (U q.2))) +
      aux_decl_156 p n (a + c) (nnrealFinsetSumDef_3 n U A C) =
    aux_decl_156 p n (a + c) C + ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (nnrealSumDef_14 U (auxDef_11240 n U A C) m) := by
  classical
  set γ := auxDef_11240 n U A C with h_step_12806
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := hUc ▸ MeasurableSet.iUnion h_step_14736
  obtain ⟨aux_sym_7615, h_step_37978⟩ := ha.2.1
  obtain ⟨aux_sym_7990, hBc⟩ := hc.2.1
  have hφ := of_measurable_i_union_lem hC h_step_14736 aux_sym_6465 hpos hUc hAC
  obtain ⟨h_step_20427, h_step_2999⟩ := hφ.2.1
  have aux_sym_10251 : ∀ (f : ℝ → ℝ≥0) μ, aux_sym_9833.aux_sym_23 p f μ ≤ f μ := fun f μ => Set.indicator_le_self _ _ μ
  have h_step_37824 : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (aux_sym_9833.aux_sym_23 p f) := fun hf => hf.indicator h_step_41930
  have hF : ∀ j, Measurable (aux_sym_9833.aux_sym_23 p ((a + c) j)) ∧ ∀ μ, aux_sym_9833.aux_sym_23 p ((a + c) j) μ ≤ aux_sym_7615 + aux_sym_7990 := fun j =>
    ⟨h_step_37824 ((ha.1 j).add (hc.1 j)), fun μ => (aux_sym_10251 _ μ).trans (add_le_add (h_step_37978 j μ) (hBc j μ))⟩
  have hF' : ∀ m, Measurable (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) ∧ ∀ μ, aux_sym_9833.aux_sym_23 p (a m ⊓ c m) μ ≤ aux_sym_7615 := fun m =>
    ⟨h_step_37824 ((ha.1 m).inf (hc.1 m)), fun μ => (aux_sym_10251 _ μ).trans (inf_le_left.trans (h_step_37978 m μ))⟩
  have hG : ∀ (q : ℕ × ι) j, Measurable (aux_sym_9833.aux_sym_23 p (auxDef_5939 q.1 (aux_sym_9676 (U q.2)) j)) ∧
      ∀ μ : ℝ, μ < (p : ℝ) → aux_sym_9833.aux_sym_23 p (auxDef_5939 q.1 (aux_sym_9676 (U q.2)) j) μ ≤ (p : ℝ).toNNReal := fun q j => by
    have h := measurable_le_lem_8 (p := p) (h_step_14736 q.2)
    refine ⟨h_step_37824 ?_, fun μ hμ => (aux_sym_10251 _ μ).trans ?_⟩
    · simp only [auxDef_5939]; split_ifs
      · exact h.1
      · exact measurable_const
    · simp only [auxDef_5939]; split_ifs
      · exact h.2 μ hμ
      · exact zero_le
  have h_step_16956 : ∀ j, aux_sym_9833.aux_sym_23 p (C j) = fun μ =>
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * aux_sym_9833.aux_sym_23 p (auxDef_5939 q.1 (aux_sym_9676 (U q.2)) j) μ +
        aux_sym_9833.aux_sym_23 p (nnrealFinsetSumDef_3 n U A C j) μ := fun j => by
    funext μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
      rw [← eq_of_i_union_lem aux_sym_6465 hpos hUc hAC j μ, nnrealFinsetSumDef, add_comm, Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hjm : j < m
      · simp [auxDef_5939, hjm, nnrealSumDef_14, h_step_12806]
      · simp [auxDef_5939, hjm]
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  have aux_sym_4735 : ∀ j, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((a + c) j)) (aux_sym_9833.aux_sym_23 p (C j)) =
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((a + c) j)) (aux_sym_9833.aux_sym_23 p (auxDef_5939 q.1 (aux_sym_9676 (U q.2)) j)) +
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((a + c) j)) (aux_sym_9833.aux_sym_23 p (nnrealFinsetSumDef_3 n U A C j)) := fun j => by
    rw [h_step_16956 j, eq_of_integrable_nnreal_lem, sum_eq_of_integrable_nnreal_lem]
    · exact fun q _ => integrable_of_measurable_nnreal_lem_2 (hF j).1 (hG q j).1 (hF j).2 (hG q j).2
    · refine integrable_of_measurable_nnreal_lem_2 (hF j).1 (Finset.measurable_sum _ fun q _ => measurable_const.mul (hG q j).1)
        (hF j).2 (B' := ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * (p : ℝ).toNNReal) fun μ hμ => ?_
      exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ((hG q j).2 μ hμ) (by positivity)
    · exact integrable_of_measurable_nnreal_lem_2 (hF j).1 (h_step_37824 (hφ.1 j)) (hF j).2 (B' := h_step_20427)
        fun μ _ => (aux_sym_10251 _ μ).trans (h_step_2999 j μ)
  have aux_sym_2947 : ∀ m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (nnrealSumDef_14 U γ m) =
      ∑ i, (γ m i : ℝ) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9676 (U i)) := fun m =>
    sum_eq_of_integrable_nnreal_lem (p := p) Finset.univ (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (γ m) (fun i => aux_sym_9676 (U i))
      fun i _ => integrable_of_measurable_nnreal_lem_2 (hF' m).1 (measurable_le_lem_8 (p := p) (h_step_14736 i)).1 (hF' m).2 (measurable_le_lem_8 (p := p) (h_step_14736 i)).2
  simp only [mul_add, Finset.sum_add_distrib, aux_decl_156, aux_sym_4735, aux_sym_2947, Finset.mul_sum]
  rw [Finset.sum_product (s := Finset.range n) (t := Finset.univ)
    (f := fun q : ℕ × ι => (γ q.1 q.2 : ℝ) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a q.1 ⊓ c q.1)) (aux_sym_9676 (U q.2)))]
  rw [Finset.sum_comm (s := Finset.range n ×ˢ Finset.univ) (t := Finset.range n)]
  ring

omit [Fact p.Prime] in
private theorem nnreal_le_lem_73 {κ : Type} {f : κ → ℝ → ℝ} {δ' : ℝ} (aux_sym_5513 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : measurableIUnionDef_2 p δ' f U) : ∃ B : ℝ≥0, ∀ μ, aux_sym_9676 (aux_decl_165 p) μ ≤ B := by
  classical
  choose lo hlo hsub using hU.2.2.2.1
  refine ⟨(∑ i, (1 + δ') * lo i).toNNReal, fun μ => ?_⟩
  by_cases hμ : μ ∈ aux_decl_165 p
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    simp only [aux_sym_9676, Set.indicator_of_mem hμ]
    refine Real.toNNReal_le_toNNReal ((hsub i hi).2.trans ?_)
    exact Finset.single_le_sum (f := fun j => (1 + δ') * lo j)
      (fun j _ => mul_nonneg (by linarith) (hlo j).le) (Finset.mem_univ i)
  · simp [aux_sym_9676, Set.indicator_of_notMem hμ]

omit [Fintype J] in
private theorem nnreal_le_lem_15 {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} {U : ι → Set ℝ}
    (hU : measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {m : ℕ} (hm : m < n) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    ((A m μ - C m μ : ℝ≥0) : ℝ) - nnrealSumDef_14 U (auxDef_11240 n U A C) m μ ≤ δ' * μ := by
  obtain ⟨hpos, hUI, -⟩ := aux_eq_zero_lem_168 (A := A) (C := C) (n := n) hU
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
  have hμ0 : 0 < μ := hpos i μ hi
  have h_step_5558 : ∀ μ' ∈ aux_decl_165 p, nnrealIndicatorDef_7 p n A C ρ (Sum.inl ⟨m, hm⟩) μ' = ((A m μ' - C m μ' : ℝ≥0) : ℝ) / μ' := by
    intro μ' hμ'
    simp only [nnrealIndicatorDef_7, Sum.elim_inl, Set.indicator_of_mem hμ']
    rw [NNReal.coe_sub (hAC m μ' hμ').1]
  have h_step_35147 : ∀ μ' ∈ U i, nnrealIndicatorDef_7 p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤
      nnrealIndicatorDef_7 p n A C ρ (Sum.inl ⟨m, hm⟩) μ' := by
    intro μ' hμ'
    have h := abs_le.1 (hU.2.2.2.2 (Sum.inl ⟨m, hm⟩) i μ hi μ' hμ')
    linarith [h.2]
  have hw : nnrealIndicatorDef_7 p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤ (auxDef_11240 n U A C m i : ℝ) := by
    have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
    have h : (nnrealIndicatorDef_7 p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ').toNNReal ≤ auxDef_11240 n U A C m i := by
      unfold auxDef_11240
      simp only [hm, ↓reduceIte]
      refine le_ciInf fun μ' => ?_
      rw [Real.toNNReal_le_iff_le_coe]
      have h_step_14121 := hpos i μ' μ'.2
      rw [NNReal.coe_div, Real.coe_toNNReal _ h_step_14121.le, ← h_step_5558 μ' (hUI i μ'.2)]
      exact h_step_35147 μ' μ'.2
    exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast h)
  rw [eq_of_nnreal_lem_514 hU.2.1 _ _ hi, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have h_step_2025 : ((A m μ - C m μ : ℝ≥0) : ℝ) = nnrealIndicatorDef_7 p n A C ρ (Sum.inl ⟨m, hm⟩) μ * μ := by
    rw [h_step_5558 μ hμ, div_mul_cancel₀ _ hμ0.ne']
  rw [h_step_2025]
  nlinarith [mul_nonneg (sub_nonneg.2 hw) hμ0.le]

omit [Fintype J] in
private theorem aux_le_lem_4353 {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (aux_sym_5513 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U) (hA : AuxNs5949 n A) (hC : AuxNs5949 n C)
    (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    (hc : AuxNs5949 n c) :
    ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) ≤
      ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (nnrealSumDef_14 U (auxDef_11240 n U A C) m) +
        δ' * √(n * integralPrimeNnrealDef p (aux_sym_9676 (aux_decl_165 p)) (aux_sym_9676 (aux_decl_165 p))) * √(aux_decl_156 p n a a) := by
  classical
  obtain ⟨hpos, hUI, -⟩ := aux_eq_zero_lem_168 (A := A) (C := C) (n := n) hU
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := hU.2.2.1 ▸ MeasurableSet.iUnion hU.1
  obtain ⟨aux_sym_3305, hBg⟩ := nnreal_le_lem_73 aux_sym_5513 hU
  obtain ⟨aux_sym_7615, h_step_37978⟩ := ha.2.1
  obtain ⟨aux_sym_4949, hBA⟩ := hA.2.1
  have h_step_55473 : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (aux_sym_9833.aux_sym_23 p f) := fun hf => hf.indicator h_step_41930
  have h_step_42949 : ∀ {f : ℝ → ℝ≥0} {B : ℝ≥0}, (∀ μ, f μ ≤ B) → ∀ μ, aux_sym_9833.aux_sym_23 p f μ ≤ B :=
    fun hf μ => (Set.indicator_le_self _ _ μ).trans (hf μ)
  have hgm : Measurable (aux_sym_9676 (aux_decl_165 p)) := measurable_real_toNNReal.indicator h_step_41930
  have h_step_13858 : ∀ f g : ℝ → ℝ≥0, 0 ≤ integralPrimeNnrealDef p f g := fun f g =>
    integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have h_step_49144 : ∀ μ ∈ aux_decl_165 p, 0 < μ := fun μ hμ => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    exact hpos i μ hi
  have h_step_24235 : ∀ m ∈ Finset.range n,
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) ≤
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (nnrealSumDef_14 U (auxDef_11240 n U A C) m) +
          δ' * (√(integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m)) (aux_sym_9833.aux_sym_23 p (a m))) * √(integralPrimeNnrealDef p (aux_sym_9676 (aux_decl_165 p)) (aux_sym_9676 (aux_decl_165 p)))) := by
    intro m hm'
    have hm := Finset.mem_range.1 hm'
    have h_step_6425 : Measurable (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) := h_step_55473 ((ha.1 m).inf (hc.1 m))
    have h_step_9688 : ∀ μ, aux_sym_9833.aux_sym_23 p (a m ⊓ c m) μ ≤ aux_sym_7615 := h_step_42949 fun μ => inf_le_left.trans (h_step_37978 m μ)
    have h_step_8407 : Measurable (aux_sym_9833.aux_sym_23 p (A m - C m)) := h_step_55473 ((hA.1 m).sub (hC.1 m))
    have h_step_17952 : ∀ μ, aux_sym_9833.aux_sym_23 p (A m - C m) μ ≤ aux_sym_4949 := h_step_42949 fun μ => tsub_le_self.trans (hBA m μ)
    have h_step_22185 : Measurable (nnrealSumDef_14 U (auxDef_11240 n U A C) m) := measurable_of_nnreal_lem_7 hU.1 _ m
    have h_step_20788 : ∀ μ, nnrealSumDef_14 U (auxDef_11240 n U A C) m μ ≤ aux_sym_4949 := fun μ =>
      (aux_le_lem_1602 hU.2.1 hpos m μ).trans (tsub_le_self.trans (hBA m μ))
    have ham : Measurable (aux_sym_9833.aux_sym_23 p (a m)) := h_step_55473 (ha.1 m)
    have hab : ∀ μ, aux_sym_9833.aux_sym_23 p (a m) μ ≤ aux_sym_7615 := h_step_42949 (h_step_37978 m)
    have aux_sym_7635 := integrable_of_measurable_nnreal_lem_2 (p := p) h_step_6425 h_step_8407 h_step_9688 fun μ _ => h_step_17952 μ
    have aux_sym_4725 := integrable_of_measurable_nnreal_lem_2 (p := p) h_step_6425 h_step_22185 h_step_9688 fun μ _ => h_step_20788 μ
    have aux_sym_5959 := integrable_of_measurable_nnreal_lem_2 (p := p) ham hgm hab fun μ _ => hBg μ
    have key : ∫ μ, ((aux_sym_9833.aux_sym_23 p (a m ⊓ c m) μ : ℝ) * aux_sym_9833.aux_sym_23 p (A m - C m) μ -
        aux_sym_9833.aux_sym_23 p (a m ⊓ c m) μ * nnrealSumDef_14 U (auxDef_11240 n U A C) m μ) ∂measureEnnrealDef p ≤
        ∫ μ, δ' * ((aux_sym_9833.aux_sym_23 p (a m) μ : ℝ) * aux_sym_9676 (aux_decl_165 p) μ) ∂measureEnnrealDef p := by
      refine integral_mono (aux_sym_7635.sub aux_sym_4725) (aux_sym_5959.const_mul δ') fun μ => ?_
      by_cases hμ : μ ∈ aux_decl_165 p
      · have hg := nnreal_le_lem_15 hU hAC hm hμ
        have hμ0 := h_step_49144 μ hμ
        simp only [aux_sym_9833.aux_sym_23, aux_sym_9676, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hμ0.le]
        have hFa : ((a m ⊓ c m) μ : ℝ) ≤ a m μ := by exact_mod_cast inf_le_left
        have hF0 : 0 ≤ ((a m ⊓ c m) μ : ℝ) := NNReal.coe_nonneg _
        calc ((a m ⊓ c m) μ : ℝ) * ((A m - C m) μ : ℝ≥0) - ((a m ⊓ c m) μ : ℝ) * nnrealSumDef_14 U (auxDef_11240 n U A C) m μ
            = ((a m ⊓ c m) μ : ℝ) * (((A m μ - C m μ : ℝ≥0) : ℝ) - nnrealSumDef_14 U (auxDef_11240 n U A C) m μ) := by
              rw [Pi.sub_apply]; ring
          _ ≤ ((a m ⊓ c m) μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_left hg hF0
          _ ≤ (a m μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_right hFa (by positivity)
          _ = δ' * ((a m μ : ℝ) * μ) := by ring
      · simp [aux_sym_9833.aux_sym_23, aux_sym_9676, Set.indicator_of_notMem hμ]
    rw [integral_sub aux_sym_7635 aux_sym_4725, integral_const_mul] at key
    have aux_sym_6193 : ∫ μ, (aux_sym_9833.aux_sym_23 p (a m) μ : ℝ) * aux_sym_9676 (aux_decl_165 p) μ ∂measureEnnrealDef p ≤
        √(integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m)) (aux_sym_9833.aux_sym_23 p (a m))) * √(integralPrimeNnrealDef p (aux_sym_9676 (aux_decl_165 p)) (aux_sym_9676 (aux_decl_165 p))) := by
      have := aux_lem_19624 (p := p)
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (aux_sym_9833.aux_sym_23 p (a m) μ))
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (aux_sym_9676 (aux_decl_165 p) μ))
        (MemLp.of_bound (μ := measureEnnrealDef p) ham.coe_nnreal_real.aestronglyMeasurable aux_sym_7615
          (Filter.Eventually.of_forall fun μ => by simpa using hab μ))
        (MemLp.of_bound (μ := measureEnnrealDef p) hgm.coe_nnreal_real.aestronglyMeasurable aux_sym_3305
          (Filter.Eventually.of_forall fun μ => by simpa using hBg μ))
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
      simpa [integralPrimeNnrealDef, _root_.sq] using h
    have aux_sym_4918 : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) -
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (nnrealSumDef_14 U (auxDef_11240 n U A C) m) ≤
        δ' * ∫ μ, (aux_sym_9833.aux_sym_23 p (a m) μ : ℝ) * aux_sym_9676 (aux_decl_165 p) μ ∂measureEnnrealDef p := key
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_6193 aux_sym_5513]
  have hsum := Finset.sum_le_sum h_step_24235
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  set G : ℕ → ℝ := fun m => integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m)) (aux_sym_9833.aux_sym_23 p (a m)) with h_step_15761
  have h_step_41509 : ∀ m, 0 ≤ G m := fun m => h_step_13858 _ _
  have h_step_8739 : aux_decl_156 p n a a = ∑ m ∈ Finset.range n, G m := rfl
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun m => √(G m)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Real.sq_sqrt (h_step_41509 _)] at cs
  have hs0 : 0 ≤ ∑ m ∈ Finset.range n, √(G m) := Finset.sum_nonneg fun m _ => Real.sqrt_nonneg _
  have hcs : ∑ m ∈ Finset.range n, √(G m) ≤ √(n : ℝ) * √(aux_decl_156 p n a a) := by
    rw [h_step_8739, ← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
    calc ∑ m ∈ Finset.range n, √(G m) = √((∑ m ∈ Finset.range n, √(G m)) ^ 2) := (Real.sqrt_sq hs0).symm
      _ ≤ √((∑ m ∈ Finset.range n, G m) * n) := Real.sqrt_le_sqrt cs
  have hK0 : 0 ≤ √(integralPrimeNnrealDef p (aux_sym_9676 (aux_decl_165 p)) (aux_sym_9676 (aux_decl_165 p))) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have h2 := mul_le_mul_of_nonneg_right hcs hK0
  have h3 := mul_le_mul_of_nonneg_left h2 aux_sym_5513
  nlinarith

theorem zmod_nnreal_le_of_measurable_lem (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : AuxNs5949 n A)
    (hC : AuxNs5949 n C) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (aux_sym_3718 aux_sym_2291 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, AuxNs5949 n (aux_sym_3718 j)) (h_step_15598 : ∀ j, AuxNs5949 n (aux_sym_2291 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ)
    (h_step_43467 : ∀ j m, ∀ μ ∈ aux_decl_165 p, C m μ < A m μ → aux_sym_2291 j m μ + ρ j m μ ≤ aux_sym_3718 j m μ)
    (h_step_49295 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ aux_decl_165 p, ρ j m μ ≤ t ∧ t ≤ aux_sym_3718 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_2291 j m μ ≤ aux_sym_3718 j m μ ∧ aux_sym_3718 j (m + 1) μ ≤ aux_sym_2291 j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U →
      ∀ (a c : ℕ → ℝ → ℝ≥0), AuxNs5949 n a → AuxNs5949 n c → ∀ (v : OnePoint (ZMod p)) (L L' : aux_sym_1797 → ZMod (p ^ n)),
        AuxNs6901 E₁ E₂ v L L' →
        aux_decl_156 p n (a + c) C + ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) -
            δ * (√(aux_decl_156 p n a a) + √(aux_decl_156 p n c c)) ≤
          aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L')) (zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂) := by
  classical
  set s : ℝ := √(n * integralPrimeNnrealDef p (aux_sym_9676 (aux_decl_165 p)) (aux_sym_9676 (aux_decl_165 p))) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨δ / (s + 1), by positivity, fun δ' aux_sym_6898 h_step_40278 ι _ U hU a c ha hc v L L' hF => ?_⟩
  obtain ⟨hpos, hUI, -⟩ := aux_eq_zero_lem_168 (A := A) (C := C) (n := n) hU
  have h1 := finset_sum_le_of_measurable_lem_2 S hW hN' hE hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc hF
  have h2 := finset_sum_mem_of_measurable_lem_2 (p := p) hA hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc
  have h3 := aux_le_lem_4353 aux_sym_6898.le hU hA hC hAC ha hc
  have h4 : δ' * s ≤ δ := by
    calc δ' * s ≤ δ / (s + 1) * s := mul_le_mul_of_nonneg_right h_step_40278 hs0
      _ = δ * (s / (s + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hδ.le
      _ = δ := mul_one δ
  rw [← hs] at h3
  nlinarith [mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (aux_decl_156 p n a a)),
    mul_nonneg hδ.le (Real.sqrt_nonneg (aux_decl_156 p n c c))]

end aux_sym_9833.Cone.AuxNs2527
