module
public import Proofs.Measure.MeasureIntegralPolyEq5
import Proofs.Measure.MeasurePolyMatrixEq14
import Proofs.Measure.MeasurePolyMatrixEq18
import Proofs.Measure.MeasurePolyMatrixLe8

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section AuxNs4651
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 h_step_20252 : AuxNs4727 M) (c c' : AuxStruct209 M)
private theorem aux_eq_lem_1255 (p : K × K) (a : ℝ) : (c.aux_sym_347 p).step a = (c.step a).aux_sym_347 p := AuxNs639.aux_sym_1662 _ a
private theorem aux_eq_lem_14460 (q : ℕ) (a : ℝ) : (c.aux_sym_3864 g hg q).step a = (c.step a).aux_sym_3864 g q := AuxNs639.aux_sym_1662 _ a
private theorem dist_eq_lem_22 (z z' : M.F) (q : ℕ) : dist (auxDef_6773 z q) (auxDef_6773 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, dist_eq_lem_10, Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]
variable [Infinite K]
theorem AuxStruct209.tendsto_nhds_lem_288 :
    Tendsto (fun s : OnePoint K => aux_sym_6129 (c.aux_sym_347 (aux_sym_283 s)) (c'.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 (c.auxDef_7978 c')) :=
  c.aux_eq_lem_12377 c' ▸ c.tendsto_nhds_lem_119 c'
theorem AuxStruct209.aux_le_lem_5104 {p : K × K} (hp : p ≠ 0) : c.auxDef_7978 c' ≤ aux_sym_6129 (c.aux_sym_347 p) (c'.aux_sym_347 p) := by
  simpa [← c.aux_eq_lem_12377] using (aux_lem_31762 (M := M) hp).aux_le_lem_7919 (aux_eq_lem_1255 c p) (aux_eq_lem_1255 c' p)
theorem AuxStruct209.aux_eq_lem_7502 {p : K × K} (hp : p ≠ 0) : c.auxDef_7978 c = aux_sym_2804 (c.aux_sym_347 p) ^ 2 := by
  simpa [← c.aux_eq_lem_12377] using (aux_lem_31762 (M := M) hp).aux_eq_lem_5173 (aux_eq_lem_1255 c p)
theorem AuxStruct209.tendsto_nhds_exists_lem_10 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 r) := c.tendsto_nhds_exists_lem_12 z
include hg
theorem AuxStruct209.aux_le_lem_2372 (q : ℕ) : q * c.auxDef_7978 c' ≤ aux_sym_6129 (c.aux_sym_3864 g hg q) (c'.aux_sym_3864 g hg q) :=
  c.aux_eq_lem_12377 c' ▸ (of_matrix_det_lem_14 hg q).aux_le_lem_7919 (aux_eq_lem_14460 hg c q) (aux_eq_lem_14460 hg c' q)
theorem AuxStruct209.aux_eq_lem_5304 (q : ℕ) : aux_sym_2804 (c.aux_sym_3864 g hg q) ^ 2 = q * c.auxDef_7978 c :=
  c.aux_eq_lem_12377 c ▸ ((of_matrix_det_lem_14 hg q).aux_eq_lem_5173 (aux_eq_lem_14460 hg c q)).symm
private theorem AuxStruct209.aux_eq_lem_7365 (q : ℕ) : aux_sym_2804 (c.aux_sym_3864 g hg q) = √q * √(c.auxDef_7978 c) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg q), ← c.aux_eq_lem_5304 hg q, Real.sqrt_sq (aux_sym_6881 _)]
private theorem AuxStruct209.dist_le_lem_125 (q : ℕ) : dist (c.aux_sym_3864 g hg q) (c'.aux_sym_3864 g hg q) ≤ √q * c.auxDef_8988 c' := by
  rw [AuxStruct209.auxDef_8988, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_lem, c.aux_eq_lem_5304 hg, c'.aux_eq_lem_5304 hg]
  nlinarith [c.aux_le_lem_2372 hg c' q]
theorem AuxStruct209.aux_le_lem_10053 (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => aux_sym_6129 z' (c.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 r)) :
    c.aux_sym_281 g z + r ≤ c.aux_sym_281 g (z ⊞₂ z') := by
  refine AuxNs4555.le_of_tendsto_nhds_lem_3 (((c.tendsto_nhds_lem_195 hg z).add (AuxNs4555.tendsto_nhds_lem_188 r)).congr
    fun q => (add_div _ _ _).symm) (c.tendsto_nhds_lem_195 hg (z ⊞₂ z')) fun q => ?_
  simp only [aux_eq_lem_9942, aux_sym_876 _ (c.aux_sym_3864 g hg q)]
  linarith [c.le_of_matrix_det_lem_5 hg hr q, aux_lem_27896 (c.aux_sym_3864 g hg q) (auxDef_6773 z q) (auxDef_11050 fun _ => z')]
set_option linter.unusedSectionVars false in
theorem AuxStruct209.aux_le_lem_9326 (z : M.F) : c.aux_sym_281 g z ≤ aux_sym_6129 z (c.aux_sym_347 (aux_sym_1536 g)) := by
  have R := aux_lem_31762 (M := M) (p := aux_sym_1536 g) fun h => hg <| by
    simp_all [aux_sym_1536, Prod.ext_iff, Matrix.det_fin_two]
  rw [c.eq_of_matrix_lem_888 (z := z) (by rw [AuxNs4727.aux_eq_lem_1293 hg, aux_sym_6440.aux_eq_lem_4633]), aux_sym_876, R.aux_eq_lem_1072 (aux_eq_lem_1255 c _)]
  refine c.aux_le_lem_5332 ?_ ?_ ?_ fun a => AuxNs4727.aux_le_lem_9326 _ hg z <;>
    simp [AuxNs4727.aux_eq_lem_1293 hg, aux_sym_6440.aux_eq_zero_lem_892, aux_sym_6129, aux_sym_2804, dist_comm,
      R.aux_decl_417, R.top]
theorem AuxStruct209.dist_le_lem_66 (z z' : M.F) :
    (c.aux_sym_281 g z - c.aux_sym_281 g z') - (c'.aux_sym_281 g z - c'.aux_sym_281 g z') ≤ dist z z' * c.auxDef_8988 c' := by
  refine AuxNs4555.le_of_tendsto_nhds_lem_3 (((c.tendsto_nhds_lem_113 hg z' z).sub (c'.tendsto_nhds_lem_113 hg z' z)).congr
    fun q => (sub_div _ _ _).symm) (AuxNs4555.tendsto_nhds_lem_188 _) fun q => ?_
  have hq := dist_le_lem_38 (auxDef_6773 z q) (auxDef_6773 z' q) (c.aux_sym_3864 g hg q) (c'.aux_sym_3864 g hg q)
  rw [dist_eq_lem_22] at hq
  have := mul_le_mul_of_nonneg_left (c.dist_le_lem_125 hg c' q) (by positivity : 0 ≤ √q * dist z z')
  simp only [AuxStruct209.aux_sym_700]
  linarith [AuxNs4555.aux_eq_lem_16369 q (dist z z') (c.auxDef_8988 c')]
theorem AuxStruct209.dist_le_lem_345 (z z' : M.F) : c.aux_sym_281 g z - c.aux_sym_281 g z' ≤ dist z z' * √(c.auxDef_7978 c) := by
  refine AuxNs4555.le_of_tendsto_nhds_lem_3 (c.tendsto_nhds_lem_113 hg z' z) (AuxNs4555.tendsto_nhds_lem_188 _) fun q => ?_
  have h := dist_le_lem_5 (c.aux_sym_3864 g hg q) (auxDef_6773 z q) (auxDef_6773 z' q)
  rw [c.aux_eq_lem_7365 hg, dist_eq_lem_22] at h
  simp only [AuxStruct209.aux_sym_700, aux_sym_876 _ (c.aux_sym_3864 g hg q)]
  linarith [AuxNs4555.aux_eq_lem_16369 q (dist z z') √(c.auxDef_7978 c)]
set_option linter.unusedSectionVars false in
theorem AuxStruct209.aux_lem_17396 : auxDef_7301 (c.aux_sym_281 g) := fun x y t ht => by
  refine AuxNs4555.le_of_tendsto_nhds_lem_3 (u := fun q => (1 - t) * c.aux_sym_700 hg 0 x q + t * c.aux_sym_700 hg 0 y q)
    ((((c.tendsto_nhds_lem_195 hg x).const_mul (1 - t)).add ((c.tendsto_nhds_lem_195 hg y).const_mul t)).congr fun q => by
      unfold AuxStruct209.aux_sym_700; ring)
    (c.tendsto_nhds_lem_195 hg (aux_sym_3431 x y t)) fun q => ?_
  have h := aux_lem_5031 (c.aux_sym_3864 g hg q) (auxDef_6773 x q) (auxDef_6773 y q) t ht
  rw [← aux_eq_lem_10164 x y q ht] at h
  simp only [AuxStruct209.aux_sym_700, aux_sym_876 _ (c.aux_sym_3864 g hg q)]
  linarith
theorem AuxStruct209.aux_le_lem_8048 (z z' : M.F) :
    c.auxDef_7978 c' - √(dist z z' ^ 2 + c.auxDef_7978 c - 2 * (c.aux_sym_281 g z' - c.aux_sym_281 g z)) * √(c'.auxDef_7978 c') ≤
      c'.aux_sym_281 g z' - c'.aux_sym_281 g z := by
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (((tendsto_const_nhds.sub
      ((c.tendsto_nhds_lem_113 hg z z').const_mul 2)).sqrt).mul_const _)) (c'.tendsto_nhds_lem_113 hg z z') ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key := AuxNs4555.aux_lem_33220 (auxDef_6773 z q) (auxDef_6773 z' q) (c.aux_sym_3864 g hg q) (c'.aux_sym_3864 g hg q)
  have e : dist (auxDef_6773 z q) (auxDef_6773 z' q) ^ 2 + aux_sym_2804 (c.aux_sym_3864 g hg q) ^ 2 -
      2 * (aux_sym_6129 (auxDef_6773 z' q) (c.aux_sym_3864 g hg q) - aux_sym_6129 (auxDef_6773 z q) (c.aux_sym_3864 g hg q)) =
      q * (dist z z' ^ 2 + c.auxDef_7978 c - 2 * (c.aux_sym_700 hg z z' q / q)) := by
    rw [dist_eq_lem_10, c.aux_eq_lem_5304 hg, AuxStruct209.aux_sym_700]; field_simp
  rw [e, Real.sqrt_mul hq'.le, c'.aux_eq_lem_7365 hg, AuxNs4555.aux_eq_lem_16369] at key
  rw [le_div_iff₀ hq']
  simp only [AuxStruct209.aux_sym_700] at key ⊢
  nlinarith [c.aux_le_lem_2372 hg c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem AuxNs4727.aux_le_lem_2807 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) (z : M.F) :
    𝔟.aux_sym_281 g z - h_step_20252.aux_sym_281 g z ≤ aux_sym_2804 z * √(𝔟.aux_sym_332 + h_step_20252.aux_sym_332 - 2 * (𝔟.aux_decl_208 h_step_20252).aux_sym_332) := by
  refine AuxNs4555.le_of_tendsto_nhds_lem_3 (((𝔟.tendsto_nhds_lem_195 hg z).sub (h_step_20252.tendsto_nhds_lem_195 hg z)).congr
    fun q => (sub_div _ _ _).symm) (AuxNs4555.tendsto_nhds_lem_188 _) fun q => ?_
  have R := of_matrix_det_lem_14 (M := M) hg q
  have aux_sym_5952 : dist (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) (aux_sym_6440.aux_sym_294 (h_step_20252.aux_sym_3864 g q)) ≤
      √q * √(𝔟.aux_sym_332 + h_step_20252.aux_sym_332 - 2 * (𝔟.aux_decl_208 h_step_20252).aux_sym_332) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_lem, aux_sym_6440.aux_eq_lem_10643, aux_sym_6440.aux_eq_lem_10643, aux_sym_6440.aux_eq_lem_4130]
    nlinarith [R.val_eq 𝔟, R.val_eq h_step_20252, R.aux_le_lem_9253 𝔟 h_step_20252]
  have hq := dist_le_lem_38 (auxDef_6773 z q) (auxDef_6773 0 q) (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) (aux_sym_6440.aux_sym_294 (h_step_20252.aux_sym_3864 g q))
  rw [show dist (auxDef_6773 z q) (auxDef_6773 (0 : M.F) q) = √q * aux_sym_2804 z from dist_eq_lem_22 z 0 q] at hq
  have := mul_le_mul_of_nonneg_left aux_sym_5952 (mul_nonneg (Real.sqrt_nonneg (q : ℝ)) (aux_sym_6881 z))
  linarith [AuxNs4555.aux_eq_lem_16369 q (aux_sym_2804 z) √(𝔟.aux_sym_332 + h_step_20252.aux_sym_332 - 2 * (𝔟.aux_decl_208 h_step_20252).aux_sym_332)]
theorem aux_le_lem_914 (c : AuxStruct209 M) (z : M.F) (R : ℕ) (hz : AuxNs2652 z R) :
    limUnder cofinite (fun s : K => aux_sym_6129 z (c.aux_sym_347 (s, 1))) ≤ c.matrixDef_241 g z R ∧
      c.matrixDef_241 g z R ≤ aux_sym_6129 z (c.aux_sym_347 (-g 0 1, g 0 0)) := by
  rw [← c.aux_eq_lem_10030 hg hz]
  obtain ⟨r, hr⟩ := c.tendsto_nhds_exists_lem_10 z
  have h0 : c.aux_sym_281 g 0 = 0 := tendsto_nhds_unique (c.tendsto_nhds_lem_195 hg 0) (by simp)
  refine ⟨((tendsto_nhds_lem_226 (F := fun p => aux_sym_6129 z (c.aux_sym_347 p)) hr).limUnder_eq).trans_le ?_, c.aux_le_lem_9326 hg z⟩
  have := c.aux_le_lem_10053 hg 0 z hr
  rwa [h0, zero_add, aux_sym_7494, aux_sym_6440.aux_eq_lem_274, aux_sym_6440.aux_eq_lem_10516, aux_sym_6440.aux_eq_lem_6083] at this
end AuxNs4651
end aux_sym_10033
end aux_sym_4249
