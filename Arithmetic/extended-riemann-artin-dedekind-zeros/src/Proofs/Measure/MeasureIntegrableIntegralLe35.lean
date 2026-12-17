module
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Measure.MeasurePolyMatrixEq20
import Proofs.Measure.MeasureIntegrableIntegralEq64
import Proofs.Measure.MeasurePolyMatrixEq23
import Proofs.Polynomial.PolyMatrixSubmoduleLe2
import Proofs.Measure.MeasurableMeasureIntegrableLe61

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem aux_le_lem_10513 {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N) (D : AuxStruct29 M k) (D' : AuxStruct29 N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.aux_sym_4638 (D.z v)) (e : ℕ) : d.aux_sym_8744 _ (D.aux_decl_973 e) ≤ D'.aux_decl_973 e := by
  classical
  unfold AuxStruct29.aux_decl_973
  refine le_iInf fun v => ((d.aux_sym_8744 _).mono (iInf_le _ v)).trans ?_
  have hu := (det_ne_zero_of_matrix_lem_22 (D.det v) e).isUnit
  rw [d.eq_of_matrix_lem_506 (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu), hg, hR, hz v]
  refine AuxStruct26.Sub.aux_lem_91 _ ?_
  unfold aux_sym_3244
  exact le_iInf fun j => ((d.aux_sym_8744 _).mono (iInf_le _ j)).trans (d.le_comap _ _)
namespace AuxStruct29
variable (D : AuxStruct29 M k)
theorem aux_eq_lem_9634 (p : K × K) (a : ℝ) : (D.aux_sym_228.aux_sym_347 p).step a = (D.aux_sym_7152 (D.aux_sym_204 a)).aux_sym_347 p :=
  (D.aux_sym_228.aux_lem_22575 p).aux_sym_1662 a
theorem aux_eq_lem_13012 {p : K × K} (hp : D.aux_sym_10349 p) : D.aux_sym_228.aux_sym_347 p = D.aux_sym_347 p :=
  aux_sym_6440.ext (funext fun a => by rw [aux_eq_lem_9634, D.aux_eq_lem_9223 hp, D.aux_eq_lem_3714 _ hp])
set_option linter.unusedVariables false in
theorem aux_lem_3719 {p : K × K} (hp : p ≠ 0) : AuxNs2652 (D.aux_sym_228.aux_sym_347 p) D.aux_sym_5734 := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [aux_eq_lem_9634, aux_eq_lem_9634, aux_sym_204, aux_sym_204, Int.ceil_intCast]
  · rw [aux_eq_lem_9634, AuxNs784.aux_eq_lem_12756 D (by simp [aux_sym_204, Int.ceil_neg]; omega),
      AuxNs4727.aux_eq_lem_3140]
  · rw [aux_eq_lem_9634, show D.aux_sym_204 (D.aux_sym_5734 + 1) = 0 by simp [aux_sym_204], AuxNs784.aux_eq_lem_2962,
      AuxNs4727.aux_eq_lem_3140]
private theorem aux_eq_lem_10973 (p : K × K) (j : ℕ) :
    (D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j) = (D.aux_sym_7152 (j + 1)).aux_sym_347 p := by
  rw [aux_eq_lem_9634, AuxNs784.aux_eq_lem_9060]
theorem finset_sum_eq_lem_157 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e) = ∑ j ∈ Finset.range e, aux_sym_3844.aux_sym_6360 ((D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j)) := by
  simp only [aux_eq_lem_10973, AuxNs4727.aux_sym_5305 _ hp, aux_eq_lem_9195, aux_sym_7793, Nat.add_one_sub_one]
  rw [Finset.sum_range_sub (fun j => aux_sym_3844.aux_sym_6360 (D.aux_decl_973 j)), AuxNs1519.aux_eq_zero_lem_495, sub_zero]
theorem sum_eq_lem_765 {p : K × K} (hp : p ≠ 0) : (D.aux_sym_228.aux_sym_347 p).aux_sym_181 = ∑ v, (D.z v).aux_sym_181 := by
  have h := (D.aux_lem_3719 hp).aux_sym_5814
  have h' := D.sum_eq_lem_808 0
  rw [zero_add] at h'
  simp only [Nat.cast_zero, zero_mul, zero_add] at h'
  rw [← D.finset_sum_eq_lem_157 hp, h', Finset.sum_add_distrib, ← Finset.sum_mul] at h
  simp only [aux_sym_5734, Nat.cast_sum] at h
  linarith
theorem finset_sum_mem_lem_51 {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.aux_sym_5734), aux_sym_3844.aux_sym_6360 (D.aux_decl_973 (e + 1)) =
    (aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ^ 2 + (2 * D.aux_sym_5734 + 1) * ∑ v, (D.z v).aux_sym_181 + D.aux_sym_5734 * (D.aux_sym_5734 + 1) * M.aux_sym_127) / 2 := by
  have hI := D.aux_lem_3719 hp
  have h1 :=
    AuxNs784.finset_sum_eq_lem_32 (fun j => aux_sym_3844.aux_sym_6360 ((D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j))) (2 * D.aux_sym_5734)
  simp only [← D.finset_sum_eq_lem_157 hp] at h1
  rw [h1, hI.aux_sym_9005, ← D.sum_eq_lem_765 hp]
  have h2 := hI.aux_sym_5814
  have h3 : ∑ j ∈ Finset.range (2 * D.aux_sym_5734),
        ((2 * D.aux_sym_5734 : ℕ) - j : ℝ) * aux_sym_3844.aux_sym_6360 ((D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j)) =
      (∑ j ∈ Finset.range (2 * D.aux_sym_5734),
          (2 * ((D.aux_sym_5734 : ℝ) - j) - 1) * aux_sym_3844.aux_sym_6360 ((D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j)) +
        (2 * D.aux_sym_5734 + 1) *
          ∑ j ∈ Finset.range (2 * D.aux_sym_5734), aux_sym_3844.aux_sym_6360 ((D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j))) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h3, ← h2]
  ring
set_option linter.unusedSectionVars false in
theorem tendsto_nhds_lem_128 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) : Tendsto
    (fun e : ℕ => aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b e ⊓ D.aux_decl_973 e) - (e - D.aux_sym_5734) * 𝔟.aux_sym_332) atTop (𝓝 (D.sumDef_209 𝔟)) := by
  have hq : ∑ v, 2 * D.R v = 2 * D.aux_sym_5734 := by rw [aux_sym_5734, Finset.mul_sum]
  have hj := 𝔟.tendsto_nhds_lem_122 D.g D.det D.aux_sym_6434 (fun v => 2 * D.R v) fun v => aux_sym_640 (D.z v) (D.R v)
  beta_reduce at hj
  rw [hq] at hj
  simp only [← i_inf_eq_lem_3] at hj
  rw [← Filter.tendsto_add_atTop_iff_nat (2 * D.aux_sym_5734)]
  convert (hj.sub h.tendsto_nhds_lem_8).sub_const (D.aux_sym_5734 * 𝔟.aux_sym_332) using 1
  · funext e
    push_cast
    ring
  · simp only [sumDef_209, AuxNs4727.matrixDef_241, Finset.sum_sub_distrib, ← Finset.sum_mul, aux_sym_5734, Nat.cast_sum]
    ring_nf
theorem aux_le_lem_6499 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) {p : K × K} (hp : p ≠ 0) :
    D.sumDef_209 𝔟 ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 p)) (D.aux_sym_228.aux_sym_347 p) := by
  refine le_of_tendsto (D.tendsto_nhds_lem_128 h) (eventually_atTop.2 ⟨2 * D.aux_sym_5734, fun e he => ?_⟩)
  have h1 := AuxNs784.finset_sum_eq_lem_154 (D.aux_lem_3719 hp) (𝔟.aux_sym_347 p) he
  have h2 := AuxNs784.finset_sum_le_lem_72 D 𝔟 hp e
  simp only [aux_eq_lem_10973, AuxNs4727.aux_sym_5305 _ hp] at h1
  linarith
private theorem aux_eq_lem_7337 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 ((D.aux_sym_7152 e).aux_sym_347 p)) (D.aux_sym_228.aux_sym_347 p) = aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e) - (e - D.aux_sym_5734) * D.aux_sym_7793 e := by
  have h1 :=
    AuxNs784.finset_sum_eq_lem_154 (D.aux_lem_3719 hp) ((D.aux_sym_7152 e).aux_sym_347 p) (n := e + 2 * D.aux_sym_5734) (by omega)
  rw [Finset.sum_range_add] at h1
  have h2 : ∀ i ∈ Finset.range e,
      aux_sym_3844.aux_sym_6360 (M := M) ((D.aux_sym_7152 e).aux_sym_347 p ⊓ (D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - i)) =
        aux_sym_3844.aux_sym_6360 (M := M) ((D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - i)) := fun i hi => by
    rw [aux_eq_lem_10973,
      inf_eq_right.2 (AuxNs4727.aux_le_lem_53 (AuxNs784.aux_le_lem_2540 D (by simp at hi; omega)) p)]
  have h3 : ∀ i ∈ Finset.range (2 * D.aux_sym_5734),
      aux_sym_3844.aux_sym_6360 (M := M) ((D.aux_sym_7152 e).aux_sym_347 p ⊓ (D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - (e + i : ℕ))) =
        D.aux_sym_7793 e := fun i _ => by
    rw [aux_eq_lem_10973, inf_eq_left.2 (AuxNs4727.aux_le_lem_53 (AuxNs784.aux_le_lem_2540 D (by omega)) p),
      AuxNs4727.aux_sym_5305 _ hp, aux_eq_lem_9195]
  rw [Finset.sum_congr rfl h2, ← D.finset_sum_eq_lem_157 hp, Finset.sum_congr rfl h3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, AuxNs4727.aux_sym_5305 _ hp, aux_eq_lem_9195] at h1
  push_cast at h1
  linarith
theorem aux_eq_lem_11608 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.sumDef_209 (D.aux_sym_7152 e) = aux_sym_6129 (aux_sym_6440.aux_sym_294 ((D.aux_sym_7152 e).aux_sym_347 p)) (D.aux_sym_228.aux_sym_347 p) := by
  refine le_antisymm (D.aux_le_lem_6499 (D.aux_lem_24474 e) hp) ?_
  rw [D.aux_eq_lem_7337 e hp]
  refine ge_of_tendsto (D.tendsto_nhds_lem_128 (D.aux_lem_24474 e)) (eventually_atTop.2 ⟨e, fun n hn => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : D.aux_decl_813 e (e + j) ≤ (D.aux_sym_7152 e).b (e + j) ⊓ D.aux_decl_973 (e + j) :=
    le_inf (D.aux_le_lem_7788 (by omega)) (D.aux_le_lem_6530 (by omega))
  have h2 := aux_sym_3844.aux_le_lem_1915 h1
  rw [D.aux_eq_lem_8855] at h2
  rw [aux_eq_lem_9195]
  push_cast
  linarith
theorem aux_le_lem_8104 {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    D.sumDef_209 𝔟 + D.sumDef_209 h_step_20252 ≤ D.sumDef_209 (𝔟.aux_decl_351 h_step_20252) + D.sumDef_209 (𝔟.aux_decl_208 h_step_20252) := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_nhds_lem_128 h).add (D.tendsto_nhds_lem_128 h'))
    ((D.tendsto_nhds_lem_128 (h.aux_decl_351 h')).add (D.tendsto_nhds_lem_128 (h.aux_decl_208 h'))) fun e => ?_
  have hm := aux_sym_3844.aux_eq_lem_14465 (𝔟.b e ⊓ D.aux_decl_973 e) (h_step_20252.b e ⊓ D.aux_decl_973 e)
  have h1 : 𝔟.b e ⊓ D.aux_decl_973 e ⊔ h_step_20252.b e ⊓ D.aux_decl_973 e ≤ (𝔟.aux_decl_351 h_step_20252).b e ⊓ D.aux_decl_973 e :=
    sup_le (inf_le_inf_right _ (AuxNs4727.aux_iff_lem_16.1 AuxNs4727.aux_le_lem_2772 e))
      (inf_le_inf_right _ (AuxNs4727.aux_iff_lem_16.1 AuxNs4727.aux_le_lem_9201 e))
  have h2 : 𝔟.b e ⊓ D.aux_decl_973 e ⊓ (h_step_20252.b e ⊓ D.aux_decl_973 e) = (𝔟.aux_decl_208 h_step_20252).b e ⊓ D.aux_decl_973 e := by
    show _ = 𝔟.b e ⊓ h_step_20252.b e ⊓ D.aux_decl_973 e
    exact (inf_inf_distrib_right _ _ _).symm
  have hr : ((e : ℝ) - D.aux_sym_5734) * (𝔟.aux_decl_351 h_step_20252).aux_sym_332 + ((e : ℝ) - D.aux_sym_5734) * (𝔟.aux_decl_208 h_step_20252).aux_sym_332 =
      ((e : ℝ) - D.aux_sym_5734) * 𝔟.aux_sym_332 + ((e : ℝ) - D.aux_sym_5734) * h_step_20252.aux_sym_332 := by
    rw [← mul_add, ← mul_add, AuxNs4727.aux_eq_lem_5290 h h']
  rw [h2] at hm
  linarith [aux_sym_3844.aux_le_lem_1915 h1]
theorem aux_le_lem_2469 {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N) (D' : AuxStruct29 N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.aux_sym_4638 (D.z v)) {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) : D.sumDef_209 𝔟 ≤ D'.sumDef_209 (𝔟.aux_sym_10573 d) := by
  obtain ⟨hf, hrk, -, -⟩ := 𝔟.tendsto_nhds_le_lem_25 d h
  have h_step_10213 : D'.aux_sym_5734 = D.aux_sym_5734 := by simp [aux_sym_5734, hR]
  refine le_of_tendsto_of_tendsto' (D.tendsto_nhds_lem_128 h) (D'.tendsto_nhds_lem_128 hf) fun e => ?_
  rw [hrk, h_step_10213]
  have hs : d.aux_sym_8744 (Fin e) (𝔟.b e) ≤ (𝔟.aux_sym_10573 d).b e :=
    AuxNs1519.aux_le_lem_10704 (fun e => d.aux_sym_8744 (Fin e) (𝔟.b e)) e
  have h1 : d.aux_sym_8744 _ (𝔟.b e ⊓ D.aux_decl_973 e) ≤ (𝔟.aux_sym_10573 d).b e ⊓ D'.aux_decl_973 e :=
    ((d.aux_sym_8744 _).mono.map_inf_le _ _).trans (inf_le_inf hs (aux_le_lem_10513 d D D' hg hR hz e))
  linarith [aux_sym_3844.aux_le_lem_1915 h1, d.aux_sym_6370 _ (𝔟.b e ⊓ D.aux_decl_973 e)]
omit [Infinite K] in
private theorem integrable_integral_lt_lem (c : AuxStruct209 M) :
    Integrable (fun a => D.sumDef_209 (c.step a) - if a < 0 then ∑ v, (D.z v).aux_sym_181 else 0) ∧
      D.AuxNs6552 c = ∫ a, (D.sumDef_209 (c.step a) - if a < 0 then ∑ v, (D.z v).aux_sym_181 else 0) := by
  have hi : ∀ v, Integrable fun a =>
      (c.step a).matrixDef_241 (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).aux_sym_181 else 0 := fun v =>
    AuxNs784.integrable_lem_91 c (fun 𝔟 : AuxNs4727 M => 𝔟.matrixDef_241 (D.g v) (D.z v) (D.R v))
      ((AuxNs784.eq_of_matrix_det_lem_94 (D.det v) (D.int v) ⊥).trans
        (by rw [aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076]))
      ((AuxNs784.eq_of_matrix_det_lem_94 (D.det v) (D.int v) ⊤).trans (aux_sym_6440.aux_eq_lem_4633 _))
  have hd : Integrable fun a => (c.step a).aux_sym_92 := by
    simpa using
      AuxNs784.integrable_lem_91 c AuxNs4727.aux_sym_92 (AuxNs4727.aux_eq_zero_lem_212 ⊥).2 (AuxNs4727.aux_eq_zero_lem_212 ⊤).2
  have he : ∀ a, D.sumDef_209 (c.step a) - (if a < 0 then ∑ v, (D.z v).aux_sym_181 else 0) =
      ∑ v, ((c.step a).matrixDef_241 (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).aux_sym_181 else 0) -
        (c.step a).aux_sym_92 := by
    intro a
    split_ifs <;> simp [sumDef_209, Finset.sum_sub_distrib, sub_right_comm]
  simp only [he]
  refine ⟨(integrable_finsetSum _ fun v _ => hi v).sub hd, ?_⟩
  rw [integral_sub (integrable_finsetSum _ fun v _ => hi v) hd,
    integral_finsetSum _ fun v _ => hi v]
  rfl
private theorem aux_le_lem_10457 (c : AuxStruct209 M) {p : K × K} (hp : p ≠ 0) :
    D.AuxNs6552 c ≤ aux_sym_6129 (c.aux_sym_347 p) (D.aux_sym_228.aux_sym_347 p) := by
  obtain ⟨hi, he⟩ := D.integrable_integral_lt_lem c
  obtain ⟨hi', aux_sym_7719⟩ := AuxNs784.integral_lem_11 (c.aux_sym_347 p) (D.aux_sym_228.aux_sym_347 p)
  rw [D.sum_eq_lem_765 hp] at hi' aux_sym_7719
  rw [he, aux_sym_7719]
  refine integral_mono hi hi' fun a => ?_
  simp only [AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662]
  exact sub_le_sub_right (D.aux_le_lem_6499 (c.deg a) hp) _
theorem aux_sym_2988 (c : AuxStruct209 M) : D.AuxNs6552 c ≤ c.auxDef_7978 D.aux_sym_228 :=
  ge_of_tendsto' (AuxStruct209.tendsto_nhds_lem_288 c D.aux_sym_228) fun s => D.aux_le_lem_10457 c (aux_ne_zero_lem_515 s)
theorem aux_eq_lem_4728 : D.AuxNs6552 D.aux_sym_228 = D.aux_sym_228.auxDef_7978 D.aux_sym_228 := by
  have hp : ((1 : K), (0 : K)) ≠ 0 := by simp
  refine le_antisymm (D.aux_sym_2988 _) (le_of_eq ?_)
  rw [AuxStruct209.aux_eq_lem_7502 _ hp, ← aux_sym_2604, (D.integrable_integral_lt_lem _).2,
    (AuxNs784.integral_lem_11 _ _).2, D.sum_eq_lem_765 hp]
  congr 1
  funext a
  rw [aux_eq_lem_9634, ← D.aux_eq_lem_11608 _ hp]
  rfl
end AuxStruct29
theorem dist_sum_le_lem_5 (D D' : AuxStruct29 M k) (hg : D.g = D'.g) : D.aux_sym_228.auxDef_8988 D'.aux_sym_228 ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have hD : ∀ c : AuxStruct209 M, D.AuxNs6552 c = ∑ v, c.aux_sym_281 (D.g v) (D.z v) - c.aux_sym_92 := fun c => by
    rw [AuxStruct29.AuxNs6552, Finset.sum_congr rfl fun v _ => (AuxStruct209.aux_eq_lem_10030 (D.det v) c (D.int v)).symm]
  have hD' : ∀ c : AuxStruct209 M, D'.AuxNs6552 c = ∑ v, c.aux_sym_281 (D.g v) (D'.z v) - c.aux_sym_92 := fun c => by
    rw [AuxStruct29.AuxNs6552,
      Finset.sum_congr rfl fun v _ => (AuxStruct209.aux_eq_lem_10030 (D'.det v) c (D'.int v)).symm, hg]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    AuxStruct209.dist_le_lem_66 (D.det v) D.aux_sym_228 D'.aux_sym_228 (D.z v) (D'.z v)
  rw [← Finset.sum_mul] at hs
  simp only [Finset.sum_sub_distrib] at hs
  have a1 := hD D'.aux_sym_228 ▸ D.aux_sym_2988 D'.aux_sym_228
  have a2 := hD' D.aux_sym_228 ▸ D'.aux_sym_2988 D.aux_sym_228
  have a3 := hD D.aux_sym_228 ▸ D.aux_eq_lem_4728
  have aux_sym_6438 := hD' D'.aux_sym_228 ▸ D'.aux_eq_lem_4728
  have hc := AuxNs784.aux_eq_lem_6157 D.aux_sym_228 D'.aux_sym_228
  unfold AuxStruct209.auxDef_8988 at hs ⊢
  exact AuxNs784.aux_le_lem_468 (Finset.sum_nonneg fun v _ => dist_nonneg) (by linarith)
theorem dist_sum_le_lem_20 (D D' : AuxStruct29 M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.aux_sym_228.aux_sym_347 p) (D'.aux_sym_228.aux_sym_347 p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine le_trans ?_ (dist_sum_le_lem_5 D D' hg)
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_lem, ← AuxStruct209.aux_eq_lem_7502 _ hp, ← AuxStruct209.aux_eq_lem_7502 _ hp]
  linarith [AuxStruct209.aux_le_lem_5104 D.aux_sym_228 D'.aux_sym_228 hp]
theorem aux_sym_233 (D : AuxStruct29 M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 p) y := by
  have hS : ∀ S : M.Sub Unit,
      ∑ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (D.z v) ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (D.aux_sym_228.aux_sym_347 p) := fun S => by
    have := D.aux_le_lem_6499 (AuxNs4727.aux_eq_zero_lem_212 S).1 hp
    rwa [AuxStruct29.sumDef_209, (AuxNs4727.aux_eq_zero_lem_212 S).2, sub_zero, AuxNs4727.aux_eq_lem_3140,
      Finset.sum_congr rfl fun v _ => AuxNs784.eq_of_matrix_det_lem_94 (D.det v) (D.int v) S] at this
  have aux_sym_6589 := fun v => AuxNs784.integral_lem_11 y (D.z v)
  obtain ⟨hi, he⟩ := AuxNs784.integral_lem_11 y (D.aux_sym_228.aux_sym_347 p)
  rw [aux_sym_876, he, Finset.sum_congr rfl fun v _ => (aux_sym_876 _ _).trans (aux_sym_6589 v).2,
    ← integral_finsetSum _ fun v _ => (aux_sym_6589 v).1]
  refine integral_mono (integrable_finsetSum _ fun v _ => (aux_sym_6589 v).1) hi fun a => ?_
  have := hS (y.step a)
  simp only [Finset.sum_sub_distrib, D.sum_eq_lem_765 hp]
  split_ifs <;> simp <;> linarith
theorem aux_eq_lem_5318 (D : AuxStruct29 M 2) (p : K × K) (hp : p ≠ 0) : D.aux_sym_228.aux_sym_347 p = D.z 0 ⊞₂ D.z 1 := by
  refine (aux_sym_6440.aux_eq_lem_1030 (fun a b => ?_) ?_).symm
  · have h := AuxNs784.i_inf_sum_le_lem_2 D ![a, b] p
    rw [Fin.sum_univ_two] at h
    refine le_trans (le_iInf fun v => ?_) h
    fin_cases v
    exacts [inf_le_left, inf_le_right]
  · rw [D.sum_eq_lem_765 hp, Fin.sum_univ_two]
theorem aux_eq_lem_13103 (D : AuxStruct29 M 1) (p : K × K) (hp : p ≠ 0) : D.aux_sym_228.aux_sym_347 p = D.z 0 := by
  refine (aux_sym_6440.aux_eq_lem_2248 (fun a => ?_) ?_).symm
  · simpa using AuxNs784.i_inf_sum_le_lem_2 D (fun _ => a) p
  · rw [D.sum_eq_lem_765 hp, Fin.sum_univ_one]
theorem aux_eq_zero_lem_1907 (D : AuxStruct29 M 0) (p : K × K) (hp : p ≠ 0) : D.aux_sym_228.aux_sym_347 p = 0 := by
  have hI := D.aux_lem_3719 hp
  rw [show D.aux_sym_5734 = 0 by simp [AuxStruct29.aux_sym_5734]] at hI
  refine (aux_sym_6440.aux_eq_lem_2248 (fun a => ?_) ?_).symm
  · rw [aux_sym_6440.aux_sym_8603]
    split_ifs with ha
    · exact hI.2.1.symm.trans_le ((D.aux_sym_228.aux_sym_347 p).anti (by simpa using ha))
    · exact bot_le
  · rw [D.sum_eq_lem_765 hp, aux_sym_6440.aux_sym_8397]
    simp
end aux_sym_10033
end aux_sym_4249
