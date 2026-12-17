module

public import Proofs.Measure.MeasurePolyMatrixMono
public import Proofs.Measure.MeasurePolyMatrix6
import Proofs.Measure.MeasureIntegrableIntegralEq18
import Proofs.Measure.MeasurePolyMatrixEq12
import Proofs.Polynomial.PolyMatrixTendstoEq
import Proofs.Measure.MeasureIntegrableIntegralLe20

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
  refine le_iInf (α := N.Sub _) fun v => ((d.aux_sym_8744 _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
  have unit : IsUnit (matrixDef_277 (D.g v) e).det := (det_ne_zero_of_matrix_lem_22 (D.det v) e).isUnit
  rw [d.eq_of_matrix_lem_506 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
  exact AuxStruct26.Sub.aux_lem_91 _ (le_iInf (α := N.Sub _) fun j =>
    ((d.aux_sym_8744 _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
namespace AuxStruct29
variable (D : AuxStruct29 M k)
theorem aux_eq_lem_9634 (p : K × K) (a : ℝ) : (D.aux_sym_228.aux_sym_347 p).step a = (D.aux_sym_7152 (D.aux_sym_204 a)).aux_sym_347 p := rfl
private theorem aux_eq_lem_10973 (p : K × K) (j : ℕ) : (D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j) = (D.aux_sym_7152 (j + 1)).aux_sym_347 p := by
  rw [aux_eq_lem_9634, AuxNs784.aux_eq_lem_9060]
theorem aux_eq_lem_13012 {p : K × K} (hp : D.aux_sym_10349 p) : D.aux_sym_228.aux_sym_347 p = D.aux_sym_347 p :=
  aux_sym_6440.ext (funext fun a => by rw [aux_eq_lem_9634, D.aux_eq_lem_3714 _ hp, D.aux_eq_lem_9223 hp])
set_option linter.unusedVariables false in
theorem aux_lem_3719 {p : K × K} (hp : p ≠ 0) : AuxNs2652 (D.aux_sym_228.aux_sym_347 p) D.aux_sym_5734 := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [aux_eq_lem_9634, aux_sym_204, Int.ceil_intCast]
  · have := D.aux_eq_lem_10973 p (2 * D.aux_sym_5734)
    rwa [AuxNs784.aux_eq_lem_12756 D (Nat.lt_succ_self _), AuxNs4727.aux_eq_lem_3140,
      show (D.aux_sym_5734 - (2 * D.aux_sym_5734 : ℕ) : ℝ) = -D.aux_sym_5734 by push_cast; ring] at this
  · have : D.aux_sym_204 (D.aux_sym_5734 + 1) = 0 := by
      rw [aux_sym_204, Int.ceil_add_one, Int.ceil_natCast]
      omega
    rw [aux_eq_lem_9634, this, AuxNs784.aux_eq_lem_2962, AuxNs4727.aux_eq_lem_3140]
theorem finset_sum_eq_lem_157 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e) = ∑ j ∈ Finset.range e, aux_sym_3844.aux_sym_6360 ((D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j)) := by
  have aux_sym_700 : ∀ j, D.aux_sym_7793 (j + 1) = aux_sym_3844.aux_sym_6360 (D.aux_decl_973 (j + 1)) - aux_sym_3844.aux_sym_6360 (D.aux_decl_973 j) := fun _ => rfl
  simp only [aux_eq_lem_10973, AuxNs4727.aux_sym_5305 _ hp, aux_eq_lem_9195, aux_sym_700]
  rw [Finset.sum_range_sub fun e => aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e), AuxNs1519.aux_eq_zero_lem_495, sub_zero]
theorem sum_eq_lem_765 {p : K × K} (hp : p ≠ 0) : (D.aux_sym_228.aux_sym_347 p).aux_sym_181 = ∑ v, (D.z v).aux_sym_181 := by
  have hermite := D.sum_eq_lem_808 0
  rw [zero_add, D.finset_sum_eq_lem_157 hp, ← (D.aux_lem_3719 hp).aux_sym_5814, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
  exact add_right_cancel hermite
theorem finset_sum_mem_lem_51 {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.aux_sym_5734), aux_sym_3844.aux_sym_6360 (D.aux_decl_973 (e + 1)) =
    (aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ^ 2 + (2 * D.aux_sym_5734 + 1) * ∑ v, (D.z v).aux_sym_181 + D.aux_sym_5734 * (D.aux_sym_5734 + 1) * M.aux_sym_127) / 2 := by
  have first := (D.aux_lem_3719 hp).aux_sym_5814
  have split : 2 * ∑ j ∈ Finset.range (2 * D.aux_sym_5734), ((2 * D.aux_sym_5734 : ℕ) - j : ℝ) * aux_sym_3844.aux_sym_6360 ((D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j)) =
      ∑ j ∈ Finset.range (2 * D.aux_sym_5734), (2 * (D.aux_sym_5734 - j : ℝ) - 1) * aux_sym_3844.aux_sym_6360 ((D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j)) +
        (2 * D.aux_sym_5734 + 1) * ∑ j ∈ Finset.range (2 * D.aux_sym_5734), aux_sym_3844.aux_sym_6360 ((D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [D.finset_sum_eq_lem_157 hp, AuxNs784.finset_sum_eq_lem_32]
  rw [(D.aux_lem_3719 hp).aux_sym_9005, ← D.sum_eq_lem_765 hp]
  linear_combination split / 2 - (2 * D.aux_sym_5734 + 1) / 2 * first
set_option linter.unusedSectionVars false in
theorem tendsto_nhds_lem_128 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) : Tendsto
    (fun e : ℕ => aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b e ⊓ D.aux_decl_973 e) - (e - D.aux_sym_5734) * 𝔟.aux_sym_332) atTop (𝓝 (D.sumDef_209 𝔟)) := by
  have aux_sym_5969 := 𝔟.tendsto_nhds_lem_122 D.g D.det D.aux_sym_6434 (fun v => 2 * D.R v) fun v => aux_sym_640 (D.z v) (D.R v)
  have lim := (aux_sym_5969.sub h.tendsto_nhds_lem_8).sub_const (D.aux_sym_5734 * 𝔟.aux_sym_332)
  rw [← tendsto_add_atTop_iff_nat (∑ v, 2 * D.R v)]
  convert lim using 2 with e
  · rw [i_inf_eq_lem_3, ← Finset.mul_sum, aux_sym_5734]
    push_cast
    ring
  · simp only [sumDef_209, AuxNs4727.matrixDef_241, aux_sym_5734, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
    ring
theorem aux_le_lem_6499 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) {p : K × K} (hp : p ≠ 0) :
    D.sumDef_209 𝔟 ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 p)) (D.aux_sym_228.aux_sym_347 p) := by
  refine le_of_tendsto (D.tendsto_nhds_lem_128 h) ((eventually_ge_atTop (2 * D.aux_sym_5734)).mono fun e he => ?_)
  have aux_sym_8131 := AuxNs784.finset_sum_eq_lem_154 (D.aux_lem_3719 hp) (𝔟.aux_sym_347 p) he
  simp only [aux_eq_lem_10973, 𝔟.aux_sym_5305 hp] at aux_sym_8131
  linarith [AuxNs784.finset_sum_le_lem_72 D 𝔟 hp e]
private theorem aux_eq_lem_7337 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 ((D.aux_sym_7152 e).aux_sym_347 p)) (D.aux_sym_228.aux_sym_347 p) = aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e) - (e - D.aux_sym_5734) * D.aux_sym_7793 e := by
  have aux_sym_8131 := AuxNs784.finset_sum_eq_lem_154 (D.aux_lem_3719 hp) ((D.aux_sym_7152 e).aux_sym_347 p) (Nat.le_add_left (2 * D.aux_sym_5734) e)
  have low : ∑ j ∈ Finset.range e, aux_sym_3844.aux_sym_6360 (M := M) ((D.aux_sym_7152 e).aux_sym_347 p ⊓ (D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - j)) =
      aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e) := by
    rw [D.finset_sum_eq_lem_157 hp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inf_eq_right.2 ((D.aux_eq_lem_10973 p j).trans_le (AuxNs4727.aux_le_lem_53 (AuxNs784.aux_le_lem_2540 D (Finset.mem_range.1 hj)) p))]
  have high : ∀ j : ℕ, (D.aux_sym_7152 e).aux_sym_347 p ⊓ (D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - (e + j : ℕ)) = (D.aux_sym_7152 e).aux_sym_347 p := fun j =>
    inf_eq_left.2 ((AuxNs4727.aux_le_lem_53 (AuxNs784.aux_le_lem_2540 D (by omega)) p).trans_eq (D.aux_eq_lem_10973 p _).symm)
  simp only [Finset.sum_range_add, low, high, AuxNs4727.aux_sym_5305 _ hp, aux_eq_lem_9195, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at aux_sym_8131
  push_cast at aux_sym_8131
  linarith
theorem aux_eq_lem_11608 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.sumDef_209 (D.aux_sym_7152 e) = aux_sym_6129 (aux_sym_6440.aux_sym_294 ((D.aux_sym_7152 e).aux_sym_347 p)) (D.aux_sym_228.aux_sym_347 p) := by
  refine (D.aux_le_lem_6499 (D.aux_lem_24474 e) hp).antisymm
    (ge_of_tendsto (D.tendsto_nhds_lem_128 (D.aux_lem_24474 e)) ((eventually_ge_atTop e).mono fun e' he => ?_))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have le : aux_sym_3844.aux_sym_6360 (D.aux_decl_813 e (e + j)) ≤ aux_sym_3844.aux_sym_6360 (M := M) ((D.aux_sym_7152 e).b (e + j) ⊓ D.aux_decl_973 (e + j)) :=
    aux_sym_3844.aux_sym_4351.monotone (le_inf (D.aux_le_lem_7788 he) (D.aux_le_lem_6530 he))
  rw [aux_eq_lem_8855] at le
  rw [D.aux_eq_lem_7337 e hp, aux_eq_lem_9195]
  push_cast
  linarith
theorem aux_le_lem_8104 {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    D.sumDef_209 𝔟 + D.sumDef_209 h_step_20252 ≤ D.sumDef_209 (𝔟.aux_decl_351 h_step_20252) + D.sumDef_209 (𝔟.aux_decl_208 h_step_20252) := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_nhds_lem_128 h).add (D.tendsto_nhds_lem_128 h'))
    ((D.tendsto_nhds_lem_128 (h.aux_decl_351 h')).add (D.tendsto_nhds_lem_128 (h.aux_decl_208 h'))) fun e => ?_
  have aux_sym_4634 := aux_sym_3844.aux_eq_lem_14465 (M := M) (𝔟.b e ⊓ D.aux_decl_973 e) (h_step_20252.b e ⊓ D.aux_decl_973 e)
  have join : aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b e ⊓ D.aux_decl_973 e ⊔ h_step_20252.b e ⊓ D.aux_decl_973 e) ≤
      aux_sym_3844.aux_sym_6360 (M := M) ((𝔟.aux_decl_351 h_step_20252).b e ⊓ D.aux_decl_973 e) := aux_sym_3844.aux_sym_4351.monotone
    (sup_le (inf_le_inf_right _ (AuxNs4727.aux_le_lem_2772 e)) (inf_le_inf_right _ (AuxNs4727.aux_le_lem_9201 e)))
  have meet : 𝔟.b e ⊓ D.aux_decl_973 e ⊓ (h_step_20252.b e ⊓ D.aux_decl_973 e) = (𝔟.aux_decl_208 h_step_20252).b e ⊓ D.aux_decl_973 e := (inf_inf_distrib_right ..).symm
  rw [meet] at aux_sym_4634
  linear_combination join - aux_sym_4634 + (e - D.aux_sym_5734) * AuxNs4727.aux_eq_lem_5290 h h'
theorem aux_le_lem_2469 {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N) (D' : AuxStruct29 N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.aux_sym_4638 (D.z v)) {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) : D.sumDef_209 𝔟 ≤ D'.sumDef_209 (𝔟.aux_sym_10573 d) := by
  obtain ⟨fin, rk, -⟩ := 𝔟.tendsto_nhds_le_lem_25 d h
  refine le_of_tendsto_of_tendsto' (D.tendsto_nhds_lem_128 h) (D'.tendsto_nhds_lem_128 fin) fun e => ?_
  rw [rk, aux_sym_5734, aux_sym_5734, hR, ← d.aux_sym_6370]
  refine sub_le_sub_right (aux_sym_3844.aux_sym_4351.monotone (((d.aux_sym_8744 _).mono.map_inf_le _ _).trans ?_)) _
  exact inf_le_inf (AuxNs1519.aux_le_lem_10704 (fun e => d.aux_sym_8744 (Fin e) (𝔟.b e)) e) (aux_le_lem_10513 d D D' hg hR hz e)
omit [Infinite K] in
private theorem integrable_integral_lt_lem (c : AuxStruct209 M) :
    Integrable (fun a => D.sumDef_209 (c.step a) - if a < 0 then ∑ v, (D.z v).aux_sym_181 else 0) ∧
      D.AuxNs6552 c = ∫ a, (D.sumDef_209 (c.step a) - if a < 0 then ∑ v, (D.z v).aux_sym_181 else 0) := by
  have con := fun v => AuxNs784.integrable_lem_91 c (·.matrixDef_241 (D.g v) (D.z v) (D.R v))
    (by rw [AuxNs784.eq_of_matrix_det_lem_94 (D.det v) (D.int v), aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076])
    ((AuxNs784.eq_of_matrix_det_lem_94 (D.det v) (D.int v) ⊤).trans (aux_sym_6440.aux_eq_lem_4633 _))
  have dg := AuxNs784.integrable_lem_91 c AuxNs4727.aux_sym_92 (AuxNs4727.aux_eq_zero_lem_212 _).2 (AuxNs4727.aux_eq_zero_lem_212 _).2
  simp only [ite_self, sub_zero] at dg
  have split : (fun a => D.sumDef_209 (c.step a) - if a < 0 then ∑ v, (D.z v).aux_sym_181 else 0) = fun a =>
      ∑ v, ((c.step a).matrixDef_241 (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).aux_sym_181 else 0) - (c.step a).aux_sym_92 := by
    funext a
    rw [sumDef_209, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩
private theorem aux_le_lem_10457 (c : AuxStruct209 M) {p : K × K} (hp : p ≠ 0) : D.AuxNs6552 c ≤ aux_sym_6129 (c.aux_sym_347 p) (D.aux_sym_228.aux_sym_347 p) := by
  obtain ⟨int, eq⟩ := D.integrable_integral_lt_lem c
  obtain ⟨aux_sym_3811, eq'⟩ := AuxNs784.integral_lem_11 (c.aux_sym_347 p) (D.aux_sym_228.aux_sym_347 p)
  rw [D.sum_eq_lem_765 hp] at aux_sym_3811 eq'
  rw [eq, eq']
  exact integral_mono int aux_sym_3811 fun a => sub_le_sub_right (D.aux_le_lem_6499 (c.deg a) hp) _
theorem aux_sym_2988 (c : AuxStruct209 M) : D.AuxNs6552 c ≤ c.auxDef_7978 D.aux_sym_228 :=
  ge_of_tendsto' (c.tendsto_nhds_lem_288 D.aux_sym_228) fun s => D.aux_le_lem_10457 c (aux_ne_zero_lem_515 s)
theorem aux_eq_lem_4728 : D.AuxNs6552 D.aux_sym_228 = D.aux_sym_228.auxDef_7978 D.aux_sym_228 := by
  have hp := aux_ne_zero_lem_515 (K := K) OnePoint.infty
  rw [D.aux_sym_228.aux_eq_lem_7502 hp, ← aux_sym_2604, (AuxNs784.integral_lem_11 _ _).2, D.sum_eq_lem_765 hp, (D.integrable_integral_lt_lem _).2]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (D.aux_eq_lem_11608 _ hp))
end AuxStruct29
theorem dist_sum_le_lem_5 (D D' : AuxStruct29 M k) (hg : D.g = D'.g) : D.aux_sym_228.auxDef_8988 D'.aux_sym_228 ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have deg : ∀ (E : AuxStruct29 M k) (c : AuxStruct209 M), E.AuxNs6552 c = ∑ v, c.aux_sym_281 (E.g v) (E.z v) - c.aux_sym_92 := fun E c => by
    simp only [AuxStruct29.AuxNs6552, fun v => AuxStruct209.aux_eq_lem_10030 (E.det v) c (E.int v)]
  have h₁ := D.aux_sym_2988 D'.aux_sym_228
  have h₂ := D'.aux_sym_2988 D.aux_sym_228
  have h₃ := D.aux_eq_lem_4728
  have h₄ := D'.aux_eq_lem_4728
  have aux_sym_1413 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    AuxStruct209.dist_le_lem_66 (D.det v) D.aux_sym_228 D'.aux_sym_228 (D.z v) (D'.z v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at aux_sym_1413
  rw [AuxNs784.aux_eq_lem_6157] at h₁
  simp only [deg, ← hg] at h₁ h₂ h₃ h₄
  exact AuxNs784.aux_le_lem_468 (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_trans (by linarith) aux_sym_1413)
theorem dist_sum_le_lem_20 (D D' : AuxStruct29 M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.aux_sym_228.aux_sym_347 p) (D'.aux_sym_228.aux_sym_347 p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (dist_sum_le_lem_5 D D' hg)
  rw [dist_lem, D.aux_sym_228.aux_eq_lem_7502 hp, D'.aux_sym_228.aux_eq_lem_7502 hp]
  linarith [D.aux_sym_228.aux_le_lem_5104 D'.aux_sym_228 hp]
theorem aux_sym_233 (D : AuxStruct29 M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 p) y := by
  have step : ∀ S, ∑ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (D.z v) ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (D.aux_sym_228.aux_sym_347 p) := fun S => by
    simpa only [AuxStruct29.sumDef_209, fun v => AuxNs784.eq_of_matrix_det_lem_94 (D.det v) (D.int v), (AuxNs4727.aux_eq_zero_lem_212 S).2, sub_zero,
      AuxNs4727.aux_eq_lem_3140] using D.aux_le_lem_6499 (AuxNs4727.aux_eq_zero_lem_212 S).1 hp
  simp only [aux_sym_876 _ y, aux_sym_6440.integral_lem_11 y]
  rw [← integral_finsetSum _ fun v _ => y.integrable_le_lem_5 _]
  refine integral_mono (integrable_finsetSum _ fun v _ => y.integrable_le_lem_5 _) (y.integrable_le_lem_5 _) fun a => ?_
  simp only [Finset.sum_sub_distrib, D.sum_eq_lem_765 hp, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sub_le_sub_right (step _) _
theorem aux_eq_lem_5318 (D : AuxStruct29 M 2) (p : K × K) (hp : p ≠ 0) : D.aux_sym_228.aux_sym_347 p = D.z 0 ⊞₂ D.z 1 := by
  refine (aux_sym_6440.aux_eq_lem_1030 (fun a b => ?_) (by rw [D.sum_eq_lem_765 hp, Fin.sum_univ_two])).symm
  have := AuxNs784.i_inf_sum_le_lem_2 D ![a, b] p
  rw [Fin.sum_univ_two] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans this
theorem aux_eq_lem_13103 (D : AuxStruct29 M 1) (p : K × K) (hp : p ≠ 0) : D.aux_sym_228.aux_sym_347 p = D.z 0 := by
  refine (aux_sym_6440.aux_eq_lem_2248 (fun a => ?_) (by rw [D.sum_eq_lem_765 hp, Fin.sum_univ_one])).symm
  have := AuxNs784.i_inf_sum_le_lem_2 D ![a] p
  rw [Fin.sum_univ_one] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_one.2 le_rfl)).trans this
theorem aux_eq_zero_lem_1907 (D : AuxStruct29 M 0) (p : K × K) (hp : p ≠ 0) : D.aux_sym_228.aux_sym_347 p = 0 := by
  have int : AuxNs2652 (D.aux_sym_228.aux_sym_347 p) 0 := D.aux_lem_3719 hp
  refine (aux_sym_6440.aux_eq_lem_2248 (fun a => ?_) (by simp [D.sum_eq_lem_765 hp, aux_sym_6440.aux_sym_8397])).symm
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs with ha
  · exact int.2.1.ge.trans ((D.aux_sym_228.aux_sym_347 p).anti (by simpa using ha))
  · exact bot_le

end aux_sym_10033
end aux_sym_4249
