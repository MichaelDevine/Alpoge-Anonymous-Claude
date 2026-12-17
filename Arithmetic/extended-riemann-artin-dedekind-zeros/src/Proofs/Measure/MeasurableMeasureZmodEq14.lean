module
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureIntegrable141

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem dist_eq_lem_132 (x y : W.M.F) : dist x y ^ 2 = aux_sym_6129 x x + aux_sym_6129 y y - 2 * aux_sym_6129 x y := by
  simp only [aux_sym_6129, dist_self]
  ring

theorem le_of_measurable_nnreal_lem_6 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h)
    (h_step_28942 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) : integralPrimeNnrealDef p f h ≤ integralPrimeNnrealDef p g h + √(aux_decl_804 p g f) * √(integralPrimeNnrealDef p h h) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have hd : Measurable fun μ => nndist (g μ) (f μ) := hg.nndist hf
  have hdb : ∃ C : ℝ≥0, ∀ μ, nndist (g μ) (f μ) ≤ C := ⟨B + A, fun μ => by
    rw [← NNReal.coe_le_coe, coe_nndist, NNReal.dist_eq]
    push_cast
    have h1 := NNReal.coe_le_coe.2 (hA μ)
    have h2 := NNReal.coe_le_coe.2 (hB μ)
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    rw [abs_le]; constructor <;> linarith⟩
  have key := aux_sym_9833.Cone.AuxNs2527.AuxStruct27.le_of_measurable_nnreal_lem_5 (p := p) hd hdb hh h_step_28942
  have h_step_12493 : integralPrimeNnrealDef p (fun μ => nndist (g μ) (f μ)) (fun μ => nndist (g μ) (f μ)) = aux_decl_804 p g f := by
    unfold integralPrimeNnrealDef aux_decl_804
    congr 1
    funext μ
    rw [coe_nndist, NNReal.dist_eq, ← _root_.sq, sq_abs]
  rw [h_step_12493] at key
  have aux_sym_7635 := aux_sym_9833.Cone.AuxNs2527.AuxStruct27.integrable_of_measurable_nnreal_lem_14 (p := p) hf ⟨A, hA⟩ hh h_step_28942
  have aux_sym_4725 := aux_sym_9833.Cone.AuxNs2527.AuxStruct27.integrable_of_measurable_nnreal_lem_14 (p := p) hg ⟨B, hB⟩ hh h_step_28942
  have aux_sym_5959 := aux_sym_9833.Cone.AuxNs2527.AuxStruct27.integrable_of_measurable_nnreal_lem_14 (p := p) hd hdb hh h_step_28942
  have hsub : integralPrimeNnrealDef p f h - integralPrimeNnrealDef p g h ≤ integralPrimeNnrealDef p (fun μ => nndist (g μ) (f μ)) h := by
    unfold integralPrimeNnrealDef
    rw [← integral_sub aux_sym_7635 aux_sym_4725]
    refine integral_mono (aux_sym_7635.sub aux_sym_4725) aux_sym_5959 fun μ => ?_
    show (f μ : ℝ) * h μ - g μ * h μ ≤ (nndist (g μ) (f μ) : ℝ) * h μ
    have h1 : (f μ : ℝ) - g μ ≤ (nndist (g μ) (f μ) : ℝ) := by
      rw [coe_nndist, NNReal.dist_eq, abs_sub_comm]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right h1 (NNReal.coe_nonneg (h μ))
    have h3 : ((f μ : ℝ) - g μ) * h μ = (f μ : ℝ) * h μ - g μ * h μ := by ring
    linarith
  linarith

theorem finset_sum_le_of_measurable_lem {r : ℕ} (n : ℕ) {a b : aux_decl_584 r} (ha : auxDef_3059 n a) (hb : auxDef_3059 n b) {h : ℝ → ℝ≥0}
    (hh : Measurable h) (h_step_28942 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) (wt : Fin (r + 1) → ℝ) {W : ℝ}
    (hW : ∀ i, |wt i| ≤ W) :
    ∑ i, wt i * ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i j)) h ≤
      ∑ i, wt i * ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (b i j)) h +
        (r + 1) * n * W * √(integralPrimeNnrealDef p h h) * √(∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (b i) (a i)) := by
  have h_step_41930 : MeasurableSet (aux_sym_4249.AuxNs4096.aux_decl_165 p) := by unfold aux_sym_4249.AuxNs4096.aux_decl_165; exact measurableSet_Ioo
  have aux_sym_7610 : ∀ c : aux_decl_584 r, auxDef_3059 n c → ∀ i j, Measurable (aux_sym_9833.aux_sym_23 p (c i j)) := fun c hc i j =>
    ((hc i).1 j).indicator h_step_41930
  have hcb : ∀ c : aux_decl_584 r, auxDef_3059 n c → ∀ i j, ∃ B : ℝ≥0, ∀ μ, aux_sym_9833.aux_sym_23 p (c i j) μ ≤ B := fun c hc i j => by
    obtain ⟨B, hB⟩ := (hc i).2.1
    refine ⟨B, fun μ => ?_⟩
    classical
    unfold aux_sym_9833.aux_sym_23
    rw [Set.indicator_apply]
    split_ifs
    exacts [hB j μ, by positivity]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (b i) (a i) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨C, hC⟩ : ∃ C, C = √(integralPrimeNnrealDef p h h) := ⟨_, rfl⟩
  rw [← hC]
  have aux_sym_9176 : 0 ≤ C := hC ▸ Real.sqrt_nonneg _
  have h_step_18920 : ∀ i j, 0 ≤ aux_decl_804 p (aux_sym_9833.aux_sym_23 p (b i j)) (aux_sym_9833.aux_sym_23 p (a i j)) := fun i j =>
    integral_nonneg fun μ => sq_nonneg _
  have hle : ∀ i, ∀ j ∈ Finset.range n, aux_decl_804 p (aux_sym_9833.aux_sym_23 p (b i j)) (aux_sym_9833.aux_sym_23 p (a i j)) ≤ X := by
    intro i j hj
    rw [hX]
    calc aux_decl_804 p (aux_sym_9833.aux_sym_23 p (b i j)) (aux_sym_9833.aux_sym_23 p (a i j)) ≤ aux_sym_9833.Cone.aux_sym_6029 p n (b i) (a i) :=
          Finset.single_le_sum (f := fun j => aux_decl_804 p (aux_sym_9833.aux_sym_23 p (b i j)) (aux_sym_9833.aux_sym_23 p (a i j)))
            (fun j _ => h_step_18920 i j) hj
      _ ≤ ∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (b i) (a i) :=
          Finset.single_le_sum (f := fun i => aux_sym_9833.Cone.aux_sym_6029 p n (b i) (a i))
            (fun i _ => Finset.sum_nonneg fun j _ => h_step_18920 i j) (Finset.mem_univ i)
  have hΔ : ∀ i, ∀ j ∈ Finset.range n,
      |integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i j)) h - integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (b i j)) h| ≤ C * √X := by
    intro i j hj
    have h1 := le_of_measurable_nnreal_lem_6 (p := p) (aux_sym_7610 a ha i j) (hcb a ha i j) (aux_sym_7610 b hb i j) (hcb b hb i j) hh h_step_28942
    have h2 := le_of_measurable_nnreal_lem_6 (p := p) (aux_sym_7610 b hb i j) (hcb b hb i j) (aux_sym_7610 a ha i j) (hcb a ha i j) hh h_step_28942
    have hs : aux_decl_804 p (aux_sym_9833.aux_sym_23 p (a i j)) (aux_sym_9833.aux_sym_23 p (b i j)) = aux_decl_804 p (aux_sym_9833.aux_sym_23 p (b i j)) (aux_sym_9833.aux_sym_23 p (a i j)) := by
      unfold aux_decl_804; congr 1; funext μ; ring
    rw [hs, ← hC] at h2
    rw [← hC] at h1
    have h3 : √(aux_decl_804 p (aux_sym_9833.aux_sym_23 p (b i j)) (aux_sym_9833.aux_sym_23 p (a i j))) ≤ √X := Real.sqrt_le_sqrt (hle i j hj)
    have h4 := mul_le_mul_of_nonneg_right h3 aux_sym_9176
    rw [abs_le]; constructor <;> linarith
  have aux_sym_10077 : ∀ i, wt i * ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i j)) h -
      wt i * ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (b i j)) h ≤ W * (n * (C * √X)) := by
    intro i
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hW i) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hW i))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hΔ i)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => aux_sym_10077 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

theorem dist_sum_eq_lem_9 (aux_sym_5944 : AuxNs2909 Z) {a b : aux_decl_584 r} (ha : auxDef_3059 n a) (hb : auxDef_3059 n b) (v : AuxNs269) :
    dist (zmodDef_159 S n a Z v) (zmodDef_159 S n b Z v) ^ 2 = ∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (a i) (b i) := by
  have hE : AuxNs2909 fun o => Z o 0 := ((aux_iff_lem_1763 (E := fun i o => Z o i)).1 aux_sym_5944).1 0
  rw [dist_eq_lem_132, aux_eq_lem_2989 S ha ha aux_sym_5944 v, aux_eq_lem_2989 S hb hb aux_sym_5944 v, aux_eq_lem_2989 S ha hb aux_sym_5944 v]
  unfold primeSumDef
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← aux_sym_9833.Cone.dist_eq_lem_91 S (ha i) (hb i) hE, dist_eq_lem_132, aux_sym_9833.Cone.aux_eq_lem_13245 S (ha i) (ha i) hE,
    aux_sym_9833.Cone.aux_eq_lem_13245 S (hb i) (hb i) hE, aux_sym_9833.Cone.aux_eq_lem_13245 S (ha i) (hb i) hE]

theorem sum_le_of_prime_lem_3 (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : aux_decl_584 r, auxDef_3059 n a → auxDef_3059 n b →
    aux_sym_8858 p n a ≤ aux_sym_8858 p n b + K * √(∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (b i) (a i)) := by
  refine ⟨(r + 1) * n * 1 * √(integralPrimeNnrealDef p (fun _ => 1) (fun _ => 1)), by positivity, fun a b ha hb => ?_⟩
  have hm : ∀ c : aux_decl_584 r, aux_sym_8858 p n c =
      ∑ i, (1 : ℝ) * ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i j)) (fun _ => 1) := by
    intro c
    unfold aux_sym_8858 aux_sym_9833.Cone.aux_sym_127
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold integralPrimeNnrealDef_3 integralPrimeNnrealDef
    simp
  rw [hm a, hm b]
  exact finset_sum_le_of_measurable_lem n ha hb measurable_const ⟨1, fun _ => le_rfl⟩ (fun _ => 1) fun _ => by simp

theorem sum_le_of_prime_lem_7 (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : aux_decl_584 r, auxDef_3059 n a → auxDef_3059 n b →
    primeFinsetSumDef_8 p n a ≤ primeFinsetSumDef_8 p n b + K * √(∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (b i) (a i)) := by
  have h_step_41930 : MeasurableSet (aux_sym_4249.AuxNs4096.aux_decl_165 p) := by unfold aux_sym_4249.AuxNs4096.aux_decl_165; exact measurableSet_Ioo
  have hh : Measurable (aux_sym_9833.aux_sym_23 p fun μ : ℝ => μ.toNNReal) := measurable_real_toNNReal.indicator h_step_41930
  have h_step_28942 : ∃ B : ℝ≥0, ∀ μ, aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ ≤ B := ⟨(p : ℝ≥0), fun μ => by
    classical
    unfold aux_sym_9833.aux_sym_23
    rw [Set.indicator_apply]
    split_ifs with hμ
    · rw [Real.toNNReal_le_iff_le_coe]
      have h2 : μ < p := by simp only [aux_sym_4249.AuxNs4096.aux_decl_165, Set.mem_Ioo] at hμ; exact hμ.2
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      push_cast
      linarith
    · exact by positivity⟩
  refine ⟨(r + 1) * n * r * √(integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p fun μ : ℝ => μ.toNNReal) (aux_sym_9833.aux_sym_23 p fun μ : ℝ => μ.toNNReal)),
    by positivity, fun a b ha hb => ?_⟩
  have hd : ∀ c : aux_decl_584 r, primeFinsetSumDef_8 p n c = ∑ i, (2 * aux_sym_7793 r i) *
      ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i j)) (aux_sym_9833.aux_sym_23 p fun μ : ℝ => μ.toNNReal) := by
    intro c
    unfold primeFinsetSumDef_8
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd a, hd b]
  refine finset_sum_le_of_measurable_lem n ha hb hh h_step_28942 _ fun i => ?_
  unfold aux_sym_7793
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have aux_sym_8999 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

end aux_sym_10207.AuxNs829.AuxNs6437
