module
public import Proofs.Measure.MeasurableMeasureZmodEq19
public import Proofs.Measure.MeasurableMeasureZmodEq18
public import Proofs.Measure.MeasurableMeasureIntegral108
public import Proofs.Measure.MeasurableMeasureIntegral123
public import Proofs.Measure.MeasureZmodPrimeEq72
public import Proofs.Topology.TendstoNhdsFilter34
public import Proofs.Measure.MeasureIntegralPrimeEqZero4
public import Proofs.Measure.MeasurableMeasureIntegrable158
public import Proofs.Measure.MeasurableMeasureFinsetLe2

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

private theorem dist_le_of_zmod_nnreal_lem_21 {a c a' c' : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (ha' : AuxNs5949 n a') (hc' : AuxNs5949 n c') (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (zmodNnrealDef_14 S n a c E₁ E₂ v) (zmodNnrealDef_14 S n a' c' E₁ E₂ v) ≤ √(aux_sym_6029 p n a a') + √(aux_sym_6029 p n c c') := by
  have hl := (aux_lem_14401 (p := p) hE v).1
  have h1 := dist_eq_lem_91 S ha ha' hl.aux_decl_90
  have h2 := dist_eq_lem_91 S hc hc' hl.snd
  unfold zmodNnrealDef_14 aux_sym_5829
  refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [← h1, Real.sqrt_sq dist_nonneg]
  · rw [← h2, Real.sqrt_sq dist_nonneg]

private theorem eq_of_zmod_nnreal_lem_77 {A C : ℕ → ℝ → ℝ≥0} (hA : AuxNs5949 n A) (hC : AuxNs5949 n C)
    (hCA : ∀ i, ∀ μ ∈ aux_decl_165 p, C i μ ≤ A i μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {Δ : Type} {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, aux_sym_34 Z (y v))
    (s : OnePoint (ZMod p)) :
    aux_sym_2804 (zmodNnrealDef_14 S n A C E₁ E₂ s ⊞₂ aux_sym_312 p N y s) ^ 2 = aux_decl_156 p n A A + aux_decl_156 p n C C + aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  have hfix : aux_sym_34 Z (aux_sym_312 p N y s) := by
    refine AuxNs2241.of_prime_finset_lem_2 (fun v aux_sym_6589 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    simpa only [AuxNs5099.eq_of_zmod_lem_284] using hy w hw
  have aux_sym_7472 : AuxNs3846 (zmodNnrealDef_14 S n A C E₁ E₂ s) := by
    unfold zmodNnrealDef_14 aux_sym_5829
    exact AuxNs4096.AuxNs148.aux_lem_26905 (aux_sym_460 S hA) (aux_sym_460 S hC) (aux_lem_14401 (p := p) hE s).1
  have h_step_3502 : aux_sym_34 (aux_sym_352 E₁ E₂) (zmodNnrealDef_14 S n A C E₁ E₂ s) := by
    have hu := (aux_lem_14401 (p := p) hE s).1
    exact AuxNs1555.aux_sym_459 (aux_sym_34.mono (AuxNs933.of_zmod_nnreal_lem_85 S hA (AuxNs2909.aux_decl_90 hu)) (AuxNs6175.of_zmod_lem_19 E₁ E₂ s).1)
      (aux_sym_34.mono (AuxNs933.of_zmod_nnreal_lem_85 S hC (AuxNs2909.snd hu)) (AuxNs6175.of_zmod_lem_19 E₁ E₂ s).2)
  have h0 : aux_sym_6129 (zmodNnrealDef_14 S n A C E₁ E₂ s) (aux_sym_312 p N y s) = 0 := aux_eq_zero_lem_338 aux_sym_5944 aux_sym_7472 h_step_3502 hfix
  have hn : aux_sym_2804 (zmodNnrealDef_14 S n A C E₁ E₂ s) ^ 2 = aux_decl_156 p n A A + aux_decl_156 p n C C := by
    rw [← aux_sym_2604]
    exact eq_of_zmod_lem_341 S hA hA hC hC hCA hCA hE s
  rw [aux_sym_10020.aux_eq_lem_15214, h0, hn]
  ring

private theorem le_of_nnreal_lem_104 {a a' : ℕ → ℝ → ℝ≥0} {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ aux_decl_165 p, |(a m μ : ℝ) - a' m μ| ≤ δ) : aux_sym_6029 p n a a' ≤ n * δ ^ 2 * (measureEnnrealDef p).real (aux_decl_165 p) := by
  have hfin : IsFiniteMeasure (measureEnnrealDef p) := AuxNs4096.AuxStruct177.aux_lem_2555
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := measurable_lem_43
  have key : ∀ i, aux_decl_804 p (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_9833.aux_sym_23 p (a' i)) ≤ δ ^ 2 * (measureEnnrealDef p).real (aux_decl_165 p) := by
    intro i
    unfold aux_decl_804
    have hle : ∀ μ, (((aux_sym_9833.aux_sym_23 p (a i) μ : ℝ≥0) : ℝ) - (aux_sym_9833.aux_sym_23 p (a' i) μ : ℝ≥0)) ^ 2 ≤
        (aux_decl_165 p).indicator (fun _ => δ ^ 2) μ := by
      intro μ
      by_cases hμ : μ ∈ aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
        have := h i μ hμ
        nlinarith [abs_le.1 this, sq_abs ((a i μ : ℝ) - a' i μ)]
      · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
    calc ∫ μ, (((aux_sym_9833.aux_sym_23 p (a i) μ : ℝ≥0) : ℝ) - (aux_sym_9833.aux_sym_23 p (a' i) μ : ℝ≥0)) ^ 2 ∂measureEnnrealDef p
        ≤ ∫ μ, (aux_decl_165 p).indicator (fun _ => δ ^ 2) μ ∂measureEnnrealDef p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            ((integrable_const (δ ^ 2)).indicator h_step_41930) (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (measureEnnrealDef p).real (aux_decl_165 p) := by
          rw [integral_indicator_const _ h_step_41930, smul_eq_mul, mul_comm]
  unfold aux_sym_6029
  calc ∑ i ∈ Finset.range n, aux_decl_804 p (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_9833.aux_sym_23 p (a' i))
      ≤ ∑ i ∈ Finset.range n, δ ^ 2 * (measureEnnrealDef p).real (aux_decl_165 p) := Finset.sum_le_sum fun i _ => key i
    _ = n * δ ^ 2 * (measureEnnrealDef p).real (aux_decl_165 p) := by simp [mul_assoc]

theorem dist_le_of_zmod_nnreal_lem_20 (hW : auxDef_5356) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, AuxNs5949 n (a v))
    (hc : ∀ v, AuxNs5949 n (c v)) (hac : ∀ v i, ∀ μ ∈ aux_decl_165 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (s : OnePoint (ZMod p)) :
    dist (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s ⊞₂ aux_sym_312 p N y s) ^ 2 ≤ integralZmodPrimeDef p n N a c := by
  obtain ⟨K, hK⟩ := zmod_nnreal_le_lem_6 (N := N) hW ha hc hac
  set L : ℝ := (measureEnnrealDef p).real (aux_decl_165 p) with hL
  set D : ℝ := dist (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
    (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s ⊞₂ aux_sym_312 p N y s) with hD
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      D ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + √(integralZmodPrimeDef p n N a c + K * δ) + 2 * √(K * δ) ∧
        0 ≤ integralZmodPrimeDef p n N a c + K * δ := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', h_step_14736, aux_sym_6465, hUc, -, hst, hint, h_step_42453, -, hconst, -⟩ :=
      measurable_zmod_le_lem (p := p) (n := n) hW ha hc hac hδ (κ := Empty) Empty.elim (fun k => k.elim)
    have ha' : ∀ v, AuxNs5949 n (a' v) := fun v => (hst v).1
    have hc' : ∀ v, AuxNs5949 n (c' v) := fun v => (hst v).2
    obtain ⟨γ, φ, hγ, hφ, -, hfin, h_step_23817, hnorm⟩ :=
      zmod_nnreal_eq_zero_of_measurable_lem S hW ha' hc' hint hk hE h_step_14736 aux_sym_6465 hUc (fun v _ m i => hconst v m i) aux_sym_5944 hy
    have hUI : ∀ i, U i ⊆ aux_decl_165 p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, h_step_7036⟩ := zmod_nnreal_le_of_measurable_lem_2 S hW hk hE h_step_14736 aux_sym_6465 hUI γ hγ hφ
    have aux_sym_8921 := h_step_7036 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodNnrealDef_14 S n (a' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))
    have aux_sym_903 := AuxNs4528.aux_le_lem_7187 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodNnrealDef_14 S n (a' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))
      hsfin (of_zmod_lem_193 N y).fin
    have hn := hnorm s
    have H' : AuxNs4528.AuxNs3240 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodNnrealDef_14 S n (a' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))
        (aux_sym_8794 N fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) := of_zmod_lem_193 N (fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v)
    have h_step_2673 := H'.aux_sym_9212 hfin
    rw [← AuxNs4528.aux_eq_lem_8989 (s := (aux_sym_138 (K := aux_sym_7932 p) p) s), h_step_23817 s] at h_step_2673
    have hfd := AuxNs4528.dist_le_lem_139 (zmodNnrealFinsetDef_19 S n N U γ φ E₁ E₂ ⊞₂ aux_sym_8794 N y)
      (aux_sym_8794 N fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (aux_sym_138 (K := aux_sym_7932 p) p) s)
    rw [h_step_23817 s, eq_of_zmod_lem_134] at hfd
    have h_step_13461 : aux_sym_2804 (aux_sym_8794 N fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) =
        aux_sym_2804 (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := by
      rw [← eq_of_zmod_lem_134, AuxNs4528.aux_eq_lem_8989]
    rw [h_step_13461] at h_step_2673
    have aux_sym_10764 := integral_finset_le_of_zmod_lem_3 S ha' hc' (fun v i μ hμ => (hint v i μ hμ).1) hE aux_sym_5944 hy s
    rw [← integral_finset_mem_lem_4 hW ha' hc' hint] at aux_sym_10764
    have hA' := aux_lem_30060 (N := N) hW ha' hc' hint
    have hC' := aux_lem_5679 (N := N) hW ha' hc' hint
    have hT' := eq_of_zmod_nnreal_lem_77 S hA' hC' (fun i μ hμ => (aux_le_lem_7058 (N := N) hW ha' hc' hint i μ hμ).1) hE aux_sym_5944 hy s
    have h_step_26848 : dist (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a' c') (zmodNnrealFinsetDef_26 N a' c') E₁ E₂ s ⊞₂ aux_sym_312 p N y s) ^ 2 ≤ integralZmodPrimeDef p n N a' c' := by
      rw [dist_comm]
      have h0 : 0 ≤ dist (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a' c') (zmodNnrealFinsetDef_26 N a' c') E₁ E₂ s ⊞₂ aux_sym_312 p N y s)
          (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := dist_nonneg
      nlinarith [hfd, h_step_2673, aux_sym_10764, hT', aux_sym_8921, aux_sym_903, hn]
    obtain ⟨aux_sym_5082, hKA, hKC⟩ := hK δ hδ hδ1 a' c' ha' hc' hint h_step_42453
    have h_step_4308 : 0 ≤ integralZmodPrimeDef p n N a c + K * δ := by
      have := abs_le.1 aux_sym_5082
      nlinarith [sq_nonneg (dist (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a' c') (zmodNnrealFinsetDef_26 N a' c') E₁ E₂ s ⊞₂ aux_sym_312 p N y s))]
    refine ⟨?_, h_step_4308⟩
    have d1 : dist (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
      have h1 := AuxNs4528.dist_le_lem_139 (aux_sym_8794 N fun v => zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (aux_sym_8794 N fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (aux_sym_138 (K := aux_sym_7932 p) p) s)
      rw [eq_of_zmod_lem_134, eq_of_zmod_lem_134] at h1
      have h2 := (of_zmod_lem_193 N fun v => zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v ⊞₂ y v).aux_le_lem_87 H'
      rw [Finset.sum_map] at h2
      simp only [AuxNs5099.eq_of_zmod_lem_284] at h2
      refine h1.trans (h2.trans ?_)
      have aux_sym_514 : ∑ _v ∈ N, 2 * √(n * δ ^ 2 * L) = (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← aux_sym_514]
      refine Finset.sum_le_sum fun v _ => ?_
      refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (dist_le_of_zmod_nnreal_lem_21 S (ha v) (hc v) (ha' v) (hc' v) hE v).trans ?_
      rw [two_mul]
      exact add_le_add
        (Real.sqrt_le_sqrt (le_of_nnreal_lem_104 fun m μ hμ => (h_step_42453 v m μ hμ).1))
        (Real.sqrt_le_sqrt (le_of_nnreal_lem_104 fun m μ hμ => (h_step_42453 v m μ hμ).2))
    have d2 : dist (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a' c') (zmodNnrealFinsetDef_26 N a' c') E₁ E₂ s ⊞₂ aux_sym_312 p N y s) ≤
          √(integralZmodPrimeDef p n N a c + K * δ) := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt (h_step_26848.trans (by linarith [(abs_le.1 aux_sym_5082).2]))
    have d3 : dist (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a' c') (zmodNnrealFinsetDef_26 N a' c') E₁ E₂ s ⊞₂ aux_sym_312 p N y s)
        (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s ⊞₂ aux_sym_312 p N y s) ≤ 2 * √(K * δ) := by
      refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, add_zero, two_mul]
      refine (dist_le_of_zmod_nnreal_lem_21 S hA' hC' (aux_lem_30060 hW ha hc hac) (aux_lem_5679 hW ha hc hac) hE s).trans ?_
      exact add_le_add (Real.sqrt_le_sqrt hKA) (Real.sqrt_le_sqrt hKC)
    have := dist_triangle4 (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
      (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
      (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a' c') (zmodNnrealFinsetDef_26 N a' c') E₁ E₂ s ⊞₂ aux_sym_312 p N y s)
      (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s ⊞₂ aux_sym_312 p N y s)
    rw [hD]
    linarith
  have hD0 : 0 ≤ D := dist_nonneg
  set F : ℝ → ℝ := fun δ => (max (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0) ^ 2 - K * δ
    with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop
  have hF0 : F 0 = D ^ 2 := by
    simp [hF, hD0]
  have hlim : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (D ^ 2)) := by
    rw [← hF0]
    exact hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have aux_sym_398 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), F δ ≤ integralZmodPrimeDef p n N a c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    obtain ⟨h1, h2⟩ := key δ hδ.1 hδ.2.le
    simp only [hF]
    rcases le_total (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0 with hle | hle
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hle]
      have hs := Real.sq_sqrt h2
      have hs0 := Real.sqrt_nonneg (integralZmodPrimeDef p n N a c + K * δ)
      nlinarith
  exact le_of_tendsto hlim aux_sym_398

end aux_sym_9833.Cone
