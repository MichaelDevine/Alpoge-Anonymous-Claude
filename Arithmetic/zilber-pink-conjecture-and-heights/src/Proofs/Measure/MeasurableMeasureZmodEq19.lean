module
public import Proofs.Measure.MeasurableMeasureZmod56
public import Proofs.Measure.MeasurableMeasureZmod61
public import Proofs.Measure.MeasureZmodPrimeLt4
public import Proofs.Measure.MeasureZmodPrimeLe79
public import Proofs.Measure.MeasurePrimeNnrealEq7
public import Proofs.Measure.MeasureZmodPrimeEq72
public import Proofs.Measure.MeasurableMeasureIntegral123
public import Proofs.Measure.MeasurableMeasureZmod63
public import Proofs.Measure.MeasureZmodPrimeLe83

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

variable {ι : Type} [Fintype ι]


private theorem eq_of_nnreal_lem_387 (f g : ℕ → ℝ → ℝ≥0) : aux_decl_156 p n f g = aux_decl_156 p n g f := by
  unfold aux_decl_156
  exact Finset.sum_congr rfl fun i _ => AuxNs6175.eq_of_nnreal_lem_391 _ _

private theorem sum_eq_of_nnreal_finset_lem_10 {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℕ → ℝ → ℝ≥0)
    {δ F g : ℕ → ℝ → ℝ≥0} (hδ : AuxNs5949 n δ) (hf : ∀ q ∈ t, AuxNs5949 n (f q)) (hg : AuxNs5949 n g)
    (hF : ∀ i, aux_sym_9833.aux_sym_23 p (F i) = ∑ q ∈ t, w q • aux_sym_9833.aux_sym_23 p (f q i) + aux_sym_9833.aux_sym_23 p (g i)) :
    aux_decl_156 p n δ F = ∑ q ∈ t, (w q : ℝ) * aux_decl_156 p n δ (f q) + aux_decl_156 p n δ g := by
  have hi : ∀ i, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (δ i)) (aux_sym_9833.aux_sym_23 p (F i)) =
      ∑ q ∈ t, (w q : ℝ) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (δ i)) (aux_sym_9833.aux_sym_23 p (f q i)) +
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (δ i)) (aux_sym_9833.aux_sym_23 p (g i)) := by
    intro i
    rw [hF i, eq_of_nnreal_lem_165 (AuxNs6175.sum_mem_of_nnreal_finset_lem_2 t _ fun q hq => (MeasurableMeasureNs77.aux_lem_31717 (hf q hq) i).smul (w q))
      (MeasurableMeasureNs77.aux_lem_31717 hg i) (MeasurableMeasureNs77.aux_lem_31717 hδ i),
      AuxNs6175.sum_eq_of_nnreal_finset_lem_17 t w _ (fun q hq => MeasurableMeasureNs77.aux_lem_31717 (hf q hq) i)
        (MeasurableMeasureNs77.aux_lem_31717 hδ i)]
  unfold aux_decl_156
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem sum_eq_of_zmod_nnreal_lem_9 {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (H : AuxNs6175.ZmodNnrealCardStruct N n a c U ω) {φ : ℕ → ℝ → ℝ≥0}
    (hφ : AuxNs5949 n φ) (hA : AuxNs5949 n (zmodNnrealFinsetDef_12 N a c)) (hC : AuxNs5949 n (zmodNnrealFinsetDef_26 N a c)) :
    aux_decl_156 p n (zmodNnrealFinsetDef_12 N a c) φ + aux_decl_156 p n (zmodNnrealFinsetDef_26 N a c) φ = ∑ w ∈ N, (aux_decl_156 p n (a w) φ + aux_decl_156 p n (c w) φ) := by
  have hi : ∀ i, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (φ i)) (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_12 N a c i)) +
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (φ i)) (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c i)) =
        ∑ w ∈ N, (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (φ i)) (aux_sym_9833.aux_sym_23 p (a w i)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (φ i)) (aux_sym_9833.aux_sym_23 p (c w i))) := by
    intro i
    have e1 : ∑ w ∈ N, (aux_sym_9833.aux_sym_23 p (a w i) + aux_sym_9833.aux_sym_23 p (c w i)) =
        ∑ w ∈ N, (1 : ℝ≥0) • (aux_sym_9833.aux_sym_23 p (a w i) + aux_sym_9833.aux_sym_23 p (c w i)) := by simp
    rw [← eq_of_nnreal_lem_165 (MeasurableMeasureNs77.aux_lem_31717 hA i) (MeasurableMeasureNs77.aux_lem_31717 hC i) (MeasurableMeasureNs77.aux_lem_31717 hφ i),
      AuxNs6175.sum_mem_lem_15 H i, e1,
      AuxNs6175.sum_eq_of_nnreal_finset_lem_17 N _ _ (fun w _ => (MeasurableMeasureNs77.aux_lem_31717 (H.ha w) i).add
        (MeasurableMeasureNs77.aux_lem_31717 (H.hc w) i)) (MeasurableMeasureNs77.aux_lem_31717 hφ i)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [NNReal.coe_one, one_mul, eq_of_nnreal_lem_165 (MeasurableMeasureNs77.aux_lem_31717 (H.ha w) i) (MeasurableMeasureNs77.aux_lem_31717 (H.hc w) i)
      (MeasurableMeasureNs77.aux_lem_31717 hφ i)]
  have rhs : ∑ w ∈ N, (aux_decl_156 p n (a w) φ + aux_decl_156 p n (c w) φ) = ∑ w ∈ N, (aux_decl_156 p n φ (a w) + aux_decl_156 p n φ (c w)) :=
    Finset.sum_congr rfl fun w _ => by rw [eq_of_nnreal_lem_387 (a w), eq_of_nnreal_lem_387 (c w)]
  rw [rhs, eq_of_nnreal_lem_387 (zmodNnrealFinsetDef_12 N a c), eq_of_nnreal_lem_387 (zmodNnrealFinsetDef_26 N a c)]
  unfold aux_decl_156
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_add_distrib

theorem zmod_nnreal_eq_zero_of_measurable_lem (hW : auxDef_5356) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, AuxNs5949 n (a v))
    (hc : ∀ v, AuxNs5949 n (c v)) (hac : ∀ v i, ∀ μ ∈ aux_decl_165 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {U : ι → Set ℝ} (h_step_14736 : ∀ i, MeasurableSet (U i))
    (aux_sym_6465 : Pairwise (Function.onFun Disjoint U)) (hUc : ⋃ i, U i = aux_decl_165 p)
    (hconst : ∀ v ∈ N, ∀ m i, ∃ ω : ℝ≥0, ∀ μ ∈ U i, a v m μ - c v m μ = ω * μ.toNNReal)
    {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) :
    ∃ (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0), (∀ m, n ≤ m → γ m = 0) ∧ AuxNs5949 n φ ∧
      (∀ m, ∀ μ ∈ aux_decl_165 p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * nnrealSumDef_14 U γ m μ = zmodNnrealFinsetDef_13 N (a - c) m μ ∧
        nnrealFinsetSumDef n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U γ m μ = zmodNnrealFinsetDef_26 N a c m μ) ∧
      (zmodNnrealFinsetDef_19 S n N U γ φ E₁ E₂ ⊞₂ aux_sym_8794 N y).AuxNs1207 ∧
      (∀ s : OnePoint (ZMod p), (zmodNnrealFinsetDef_19 S n N U γ φ E₁ E₂ ⊞₂ aux_sym_8794 N y).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s) =
        zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s ⊞₂ aux_sym_312 p N y s) ∧
      ∀ s : OnePoint (ZMod p), aux_sym_2804 (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s ⊞₂ aux_sym_312 p N y s) ^ 2 ≤
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (zmodNnrealFinsetDef S n N (U q.2) q.1 E₁ E₂)) +
          AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) +
          AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (aux_sym_8794 N y) := by
  classical
  obtain ⟨ω, hω⟩ : ∃ ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0,
      ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal := by
    refine ⟨fun v m i => if h : v ∈ N then Classical.choose (hconst v h m i) else 0, ?_⟩
    intro v aux_sym_6589 m i μ hμ
    simp only [aux_sym_6589, ↓reduceDIte]
    exact Classical.choose_spec (hconst v aux_sym_6589 m i) μ hμ
  have H : AuxNs6175.ZmodNnrealCardStruct N n a c U ω := ⟨hW, ha, hc, hac, hk, aux_sym_6465, hUc, hω⟩
  set γ := AuxNs6175.zmodNnrealCardDef N n ω with h_step_12806
  set φ := AuxNs6175.zmodNnrealFinsetDef_18 N n a c U γ with h_step_6776
  have hγ : ∀ m, n ≤ m → γ m = 0 := by
    intro m hm
    funext i
    simp [h_step_12806, AuxNs6175.zmodNnrealCardDef, not_lt.2 hm]
  have hφ : AuxNs5949 n φ := AuxNs6175.of_measurable_lem_35 H h_step_14736
  have hUI : ∀ i, U i ⊆ aux_decl_165 p := fun i => hUc ▸ Set.subset_iUnion U i
  obtain ⟨hsfin, -, h_step_1515, -⟩ := zmod_nnreal_le_of_measurable_lem_2 S hW hk hE h_step_14736 aux_sym_6465 hUI γ hγ hφ
  have hA := aux_lem_30060 (N := N) hW ha hc hac
  have hC := aux_lem_5679 (N := N) hW ha hc hac
  have hCA : ∀ i, ∀ μ ∈ aux_decl_165 p, zmodNnrealFinsetDef_26 N a c i μ ≤ zmodNnrealFinsetDef_12 N a c i μ := fun i μ hμ =>
    (aux_le_lem_7058 (N := N) hW ha hc hac i μ hμ).1
  have aux_sym_3785 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  have h_step_2971 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h_step_16847 : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
    rw [le_tsub_iff_right aux_sym_3785, ← NNReal.coe_le_coe]
    push_cast
    have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h_step_2971
    linarith
  have h_step_40041 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hoff : ∀ m μ, μ ∉ aux_decl_165 p → nnrealSumDef_14 U γ m μ = 0 := by
    intro m μ hμ
    unfold nnrealSumDef_14
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrFun (MeasurableMeasureNs101.aux_eq_lem_9078 (hUI i)) μ
    rw [← h]
    simp [aux_sym_9833.aux_sym_23, hμ]
  have h_step_11916 : ∀ j μ, μ ∉ aux_decl_165 p → φ j μ = 0 := by
    intro j μ hμ
    simp [h_step_6776, AuxNs6175.zmodNnrealFinsetDef_18, zmodNnrealFinsetDef_26, aux_sym_9833.aux_sym_23, hμ]
  have h_step_44749 : (fun m μ => nnrealFinsetSumDef n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U γ m μ) = zmodNnrealFinsetDef_26 N a c := by
    funext m μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · exact AuxNs6175.nnreal_card_lem H hμ m
    · simp [nnrealFinsetSumDef, hoff _ _ hμ, h_step_11916 _ _ hμ, zmodNnrealFinsetDef_26, aux_sym_9833.aux_sym_23, hμ]
  have h_step_25880 : (fun m μ => nnrealFinsetSumDef n U γ φ m μ + nnrealSumDef_14 U γ m μ - (N.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U γ m μ) =
      zmodNnrealFinsetDef_12 N a c := by
    funext m μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · have hle : (N.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U γ m μ ≤ nnrealFinsetSumDef n U γ φ m μ + nnrealSumDef_14 U γ m μ :=
        (mul_le_of_le_one_left (by positivity) aux_sym_3785).trans le_add_self
      have e1 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (AuxNs6175.nnreal_card_eq_lem_5 H m hμ)
      have e2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (AuxNs6175.nnreal_card_lem H hμ m)
      simp only [NNReal.coe_mul, NNReal.coe_add, AuxNs6175.nnreal_card_eq_lem_3 N hk, NNReal.coe_inv,
        NNReal.coe_natCast] at e1 e2
      rw [AuxNs6175.sum_eq_lem_407 H m hμ] at e2
      apply NNReal.eq
      rw [NNReal.coe_sub hle, AuxNs6175.sum_eq_lem_107 H m hμ]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
      linear_combination e2 + e1
    · simp [nnrealFinsetSumDef, hoff _ _ hμ, h_step_11916 _ _ hμ, zmodNnrealFinsetDef_12, aux_sym_9833.aux_sym_23, hμ]
  have hT : ∀ s : OnePoint (ZMod p), (zmodNnrealFinsetDef_19 S n N U γ φ E₁ E₂).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s) =
      zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s := by
    intro s
    rw [h_step_1515 s, h_step_25880, h_step_44749]
  have h_step_2463 : ∀ s, aux_sym_34 Z (aux_sym_312 p N y s) := fun s => by
    refine AuxNs2241.of_prime_finset_lem_2 (fun v aux_sym_6589 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    simpa only [AuxNs5099.eq_of_zmod_lem_284] using hy w hw
  have h_step_9984 : ∀ {b e : ℕ → ℝ → ℝ≥0}, AuxNs5949 n b → AuxNs5949 n e → ∀ (t : OnePoint (ZMod p)) (x : W.M.F),
      aux_sym_34 Z x → aux_sym_6129 (zmodNnrealDef_14 S n b e E₁ E₂ t) x = 0 := fun hb he t x hx =>
    aux_eq_zero_lem_338 aux_sym_5944 (AuxNs6175.of_zmod_nnreal_lem_25 S hb he hE t) (AuxNs4250.aux_sym_34.of_zmod_lem_104 S hb he hE t) hx
  have h_step_28198 : ∀ s : OnePoint (ZMod p), aux_sym_6129 ((zmodNnrealFinsetDef_19 S n N U γ φ E₁ E₂).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s))
      ((aux_sym_8794 N y).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s)) ≤ aux_sym_6129 (zmodNnrealFinsetDef_19 S n N U γ φ E₁ E₂) (aux_sym_8794 N y) := by
    intro s
    rw [hT s, eq_of_zmod_lem_134, h_step_9984 hA hC s _ (h_step_2463 s), aux_sym_876]
    have hpc : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        0 ≤ aux_sym_6129 (γ q.1 q.2 • zmodNnrealFinsetDef S n N (U q.2) q.1 E₁ E₂) (aux_sym_8794 N y) := by
      intro q hq
      rw [aux_sym_876, eq_of_nnreal_lem_359, zmodNnrealFinsetDef, eq_of_nnreal_lem_359]
      refine mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) ?_)
      refine le_trans (le_of_eq ?_) (sum_le_of_zmod_lem_6 N y _)
      refine (Finset.sum_eq_zero fun v aux_sym_6589 => Finset.sum_eq_zero fun w _ => ?_).symm
      rw [aux_sym_876]
      exact h_step_9984 (MeasurableMeasureNs101.aux_lem_15404 (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq))
        (MeasurableMeasureNs101.aux_lem_15404 (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq).le) w _ (hy v aux_sym_6589)
    have hcc : 0 ≤ aux_sym_6129 (aux_sym_8794 N y) (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
      rw [aux_sym_876]
      refine le_trans (le_of_eq ?_) (sum_le_of_zmod_lem_3 N y _)
      refine (Finset.sum_eq_zero fun w hw => ?_).symm
      rw [aux_sym_876]
      exact h_step_9984 hφ hφ _ _ (hy w hw)
    have aux_sym_903 := AuxNs6175.sum_le_of_finset_lem_48 (Finset.range n ×ˢ Finset.univ)
      (fun q : ℕ × ι => γ q.1 q.2 • zmodNnrealFinsetDef S n N (U q.2) q.1 E₁ E₂) (aux_sym_8794 N y)
    unfold zmodNnrealFinsetDef_19
    refine le_trans (add_nonneg ?_ hcc) (aux_lem_27896 _ _ _)
    rw [aux_sym_876]
    exact (Finset.sum_nonneg hpc).trans aux_sym_903
  refine ⟨γ, φ, hγ, hφ, fun m μ hμ => ⟨AuxNs6175.nnreal_card_eq_lem_5 H m hμ, AuxNs6175.nnreal_card_lem H hμ m⟩,
    hsfin.box (of_zmod_lem_193 N y).fin, fun s => ?_, fun s => ?_⟩
  · rw [AuxNs4528.aux_eq_lem_11007 _ _ _ (h_step_28198 s), hT s, eq_of_zmod_lem_134]
  have hn : aux_sym_2804 (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s ⊞₂ aux_sym_312 p N y s) ^ 2 =
      aux_sym_2804 (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s) ^ 2 + aux_sym_2804 (aux_sym_312 p N y s) ^ 2 :=
    AuxNs6175.aux_eq_lem_7184 aux_sym_5944 (AuxNs6175.of_zmod_nnreal_lem_25 S hA hC hE s)
      (AuxNs4250.aux_sym_34.of_zmod_lem_104 S hA hC hE s) (h_step_2463 s)
  have h_step_23329 : aux_sym_2804 (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s) ^ 2 =
      aux_decl_156 p n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_12 N a c) + aux_decl_156 p n (zmodNnrealFinsetDef_26 N a c) (zmodNnrealFinsetDef_26 N a c) := by
    rw [← aux_sym_2604]
    exact eq_of_zmod_lem_341 S hA hA hC hC hCA hCA hE s
  have h_step_55255 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), AuxNs5949 n (nnrealDef_63 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => MeasurableMeasureNs101.of_measurable_nnreal_lem_4 (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq)
  have h_step_36498 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), AuxNs5949 n (nnrealDef_76 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => MeasurableMeasureNs101.of_measurable_nnreal_lem_18 (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq) aux_sym_3785
  have h_step_19583 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (aux_decl_156 p n (zmodNnrealFinsetDef_12 N a c) (nnrealDef_63 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) +
        aux_decl_156 p n (zmodNnrealFinsetDef_26 N a c) (nnrealDef_76 (U q.2) q.1 (N.card : ℝ≥0)⁻¹)) ≤
      (γ q.1 q.2 : ℝ) * AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (zmodNnrealFinsetDef S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    by_cases h0 : γ q.1 q.2 = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    rw [← eq_of_zmod_lem_341 S hA (h_step_55255 q hq) hC (h_step_36498 q hq) hCA (fun i μ _ => MeasurableMeasureNs101.aux_le_lem_3543 h_step_16847 i μ) hE s]
    refine nnreal_card_le_of_measurable_lem S hW (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq) hk hE ha hc hac (fun v => ω v q.1 q.2)
      (fun v aux_sym_6589 μ hμ => hω v aux_sym_6589 q.1 q.2 μ hμ) ?_ aux_sym_5944 hy s
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans one_pos (AuxNs6175.aux_lt_lem_1033 hW (hUI q.2 hμ))
    rw [AuxNs6175.eq_of_zmod_nnreal_lem_51 N hω q.1 q.2 hμ0 hμ]
    have hg : AuxNs6175.zmodNnrealSumDef_2 N ω q.1 q.2 ≠ 0 := by
      intro hg0
      apply h0
      simp only [h_step_12806, AuxNs6175.zmodNnrealCardDef, hg0, zero_div, ite_self]
    exact mul_pos (pos_iff_ne_zero.2 hg) (Real.toNNReal_pos.2 hμ0)
  have hsum := Finset.sum_le_sum h_step_19583
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have h_step_3241 : ∑ w ∈ N, (aux_decl_156 p n (a w) φ + aux_decl_156 p n (c w) φ) ≤ AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))
      (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [AuxNs4528.sum_eq_lem_863, Finset.sum_map]
    simp only [AuxNs5099.eq_of_zmod_lem_284]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [aux_sym_876, ← zmod_eq_lem_187 S hφ hE w]
    refine le_trans (le_of_eq ?_) (aux_lem_27896 _ _ _)
    rw [aux_sym_876 (zmodNnrealDef_14 S n φ φ E₁ E₂ w), eq_of_zmod_lem_341 S (ha w) hφ (hc w) hφ (fun i μ hμ => (hac w i μ hμ).1)
      (fun _ _ _ => le_rfl) hE w, h_step_9984 hφ hφ w _ (hy w hw), add_zero]
  have h_step_12033 : aux_sym_2804 (aux_sym_312 p N y s) ^ 2 ≤ AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (aux_sym_8794 N y) := by
    have h1 : aux_sym_2804 (aux_sym_8794 N y) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, aux_sym_6129 (y w) (zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v) ≤
        AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂
          zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
            (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (aux_sym_8794 N y) :=
      sum_le_of_zmod_lem_2 N y fun w => zmodNnrealDef_14 S n (a w) (c w) E₁ E₂ w
    have h0 : ∑ v ∈ N, ∑ w ∈ N, aux_sym_6129 (y w) (zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v) = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
        rw [aux_sym_876]
        exact h_step_9984 (ha v) (hc v) v _ (hy w hw)
    have aux_sym_9320 : (fun v => y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂
          zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
            (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) = (fun v => zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) := funext fun v => aux_sym_7494 _ _
    have h_step_14260 : aux_sym_2804 (aux_sym_312 p N y s) = aux_sym_2804 (aux_sym_8794 N y) := by rw [← eq_of_zmod_lem_134 N y s, AuxNs4528.aux_eq_lem_8989]
    rw [aux_sym_9320, h0, add_zero, ← h_step_14260] at h1
    exact h1
  have h_step_50791 := sum_eq_of_nnreal_finset_lem_10 (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => nnrealDef_63 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hA h_step_55255 hφ (fun i => AuxNs6175.nnreal_finset_eq_lem H i)
  have h_step_26794 := sum_eq_of_nnreal_finset_lem_10 (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => nnrealDef_76 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hC h_step_36498 hφ (fun i => AuxNs6175.nnreal_finset_eq_lem_3 H i)
  beta_reduce at h_step_50791 h_step_26794
  have h_step_21987 := sum_eq_of_zmod_nnreal_lem_9 H hφ hA hC
  rw [hn, h_step_23329]
  linarith

end aux_sym_9833.Cone
