module

public import Proofs.Measure.MeasureIntegralPolyEq
import Proofs.Measure.MeasurePolyMatrixEq
import Proofs.Measure.MeasurePolyMatrixEq5
import Proofs.Measure.MeasurePolyMatrixLe3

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
include hg
variable [Infinite K]
omit hg in
theorem AuxStruct209.tendsto_nhds_lem_288 :
    Tendsto (fun s : OnePoint K => aux_sym_6129 (c.aux_sym_347 (aux_sym_283 s)) (c'.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 (c.auxDef_7978 c')) :=
  c.aux_eq_lem_12377 c' ▸ c.tendsto_nhds_lem_119 c'
omit hg in
theorem AuxStruct209.aux_le_lem_5104 {p : K × K} (hp : p ≠ 0) : c.auxDef_7978 c' ≤ aux_sym_6129 (c.aux_sym_347 p) (c'.aux_sym_347 p) := by
  rw [c.aux_eq_lem_12377, ← one_mul (c.auxDef_11120 c')]
  exact (aux_lem_31762 hp).aux_le_lem_7919 (fun _ => rfl) fun _ => rfl
omit hg in
theorem AuxStruct209.aux_eq_lem_7502 {p : K × K} (hp : p ≠ 0) : c.auxDef_7978 c = aux_sym_2804 (c.aux_sym_347 p) ^ 2 := by
  rw [c.aux_eq_lem_12377, ← one_mul (c.auxDef_11120 c)]
  exact (aux_lem_31762 hp).aux_eq_lem_5173 fun _ => rfl
theorem AuxStruct209.aux_le_lem_2372 (q : ℕ) : q * c.auxDef_7978 c' ≤ aux_sym_6129 (c.aux_sym_3864 g hg q) (c'.aux_sym_3864 g hg q) :=
  c.aux_eq_lem_12377 c' ▸ (of_matrix_det_lem_14 hg q).aux_le_lem_7919 (fun _ => rfl) fun _ => rfl
theorem AuxStruct209.aux_eq_lem_5304 (q : ℕ) : aux_sym_2804 (c.aux_sym_3864 g hg q) ^ 2 = q * c.auxDef_7978 c :=
  c.aux_eq_lem_12377 c ▸ ((of_matrix_det_lem_14 hg q).aux_eq_lem_5173 fun _ => rfl).symm
private theorem AuxStruct209.aux_eq_lem_7365 (q : ℕ) : aux_sym_2804 (c.aux_sym_3864 g hg q) = √q * √(c.auxDef_7978 c) := by
  rw [← Real.sqrt_mul q.cast_nonneg, ← c.aux_eq_lem_5304 hg, Real.sqrt_sq (aux_sym_6881 _)]
private theorem AuxStruct209.dist_le_lem_125 (q : ℕ) : dist (c.aux_sym_3864 g hg q) (c'.aux_sym_3864 g hg q) ≤ √q * c.auxDef_8988 c' := by
  rw [AuxStruct209.auxDef_8988, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_lem, c.aux_eq_lem_5304 hg, c'.aux_eq_lem_5304 hg]
  linarith [AuxStruct209.aux_le_lem_2372 hg c c' q]
omit hg in
theorem AuxStruct209.tendsto_nhds_exists_lem_10 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 r) := c.tendsto_nhds_exists_lem_12 z
theorem AuxStruct209.aux_le_lem_10053 (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => aux_sym_6129 z' (c.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 r)) :
    c.aux_sym_281 g z + r ≤ c.aux_sym_281 g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (AuxNs4555.le_of_tendsto_nhds_lem_3 (AuxNs4555.tendsto_nhds_lem_188 r) (c.tendsto_nhds_lem_113 hg z _) fun q => ?_)
  have := aux_lem_27896 (c.aux_sym_3864 g hg q) (auxDef_6773 z q) (auxDef_11050 fun _ => z')
  rw [AuxStruct209.aux_sym_700, aux_eq_lem_9942, aux_sym_876, aux_sym_876 (auxDef_6773 z q)]
  linarith [c.le_of_matrix_det_lem_5 hg hr q]
set_option linter.unusedSectionVars false in
theorem AuxStruct209.aux_le_lem_9326 (z : M.F) : c.aux_sym_281 g z ≤ aux_sym_6129 z (c.aux_sym_347 (aux_sym_1536 g)) := by
  have hp : aux_sym_1536 g ≠ 0 := fun h => hg (by
    rw [aux_sym_1536, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have const : ∀ S, (AuxNs4727.const S).aux_sym_281 g z = aux_sym_6129 (aux_sym_6440.aux_sym_294 ((AuxNs4727.const S).aux_sym_347 (aux_sym_1536 g))) z := fun S => by
    rw [AuxNs4727.aux_eq_lem_1293 hg, AuxNs4727.aux_eq_lem_3140]
  have bot : aux_sym_6129 (aux_sym_6440.aux_sym_294 ((AuxNs4727.const ⊥).aux_sym_347 (aux_sym_1536 g))) z = 0 := by rw [AuxNs4727.aux_eq_lem_3140, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076]
  rw [c.eq_of_matrix_lem_888 (by rw [AuxNs4727.aux_eq_lem_1293 hg, aux_sym_6440.aux_eq_lem_4633]), aux_sym_876,
    (aux_lem_31762 hp).aux_eq_lem_1072 (c := c) (fun _ => rfl)]
  exact c.aux_le_lem_5332 ((const _).trans bot) bot (const _) fun a => (c.step a).aux_le_lem_9326 hg z
theorem AuxStruct209.dist_le_lem_66 (z z' : M.F) :
    (c.aux_sym_281 g z - c.aux_sym_281 g z') - (c'.aux_sym_281 g z - c'.aux_sym_281 g z') ≤ dist z z' * c.auxDef_8988 c' := by
  refine AuxNs4555.le_of_tendsto_nhds_lem_3 (u := fun q => c.aux_sym_700 hg z' z q - c'.aux_sym_700 hg z' z q) ?_ (AuxNs4555.tendsto_nhds_lem_188 _) fun q => ?_
  · simpa only [sub_div] using (c.tendsto_nhds_lem_113 hg z' z).sub (c'.tendsto_nhds_lem_113 hg z' z)
  have := (dist_le_lem_38 (auxDef_6773 z q) (auxDef_6773 z' q) _ _).trans
    (mul_le_mul_of_nonneg_left (AuxStruct209.dist_le_lem_125 hg c c' q) dist_nonneg)
  rw [dist_eq_lem_117, AuxNs4555.aux_eq_lem_16369] at this
  rw [AuxStruct209.aux_sym_700, AuxStruct209.aux_sym_700]
  linarith
theorem AuxStruct209.dist_le_lem_345 (z z' : M.F) : c.aux_sym_281 g z - c.aux_sym_281 g z' ≤ dist z z' * √(c.auxDef_7978 c) := by
  refine AuxNs4555.le_of_tendsto_nhds_lem_3 (c.tendsto_nhds_lem_113 hg z' z) (AuxNs4555.tendsto_nhds_lem_188 _) fun q => ?_
  rw [AuxStruct209.aux_sym_700, aux_sym_876, aux_sym_876 (auxDef_6773 z' q), ← AuxNs4555.aux_eq_lem_16369, ← dist_eq_lem_117, ← c.aux_eq_lem_7365 hg, mul_comm]
  exact dist_le_lem_5 _ _ _
set_option linter.unusedSectionVars false in
theorem AuxStruct209.aux_lem_17396 : auxDef_7301 (c.aux_sym_281 g) := fun z z' t ht => by
  refine le_of_tendsto_of_tendsto' (((c.tendsto_nhds_lem_195 hg z).const_mul _).add ((c.tendsto_nhds_lem_195 hg z').const_mul _))
    (c.tendsto_nhds_lem_195 hg _) fun q => ?_
  have := aux_lem_5031 (c.aux_sym_3864 g hg q) (auxDef_6773 z q) (auxDef_6773 z' q) t ht
  simp only [← mul_div_assoc, ← add_div, aux_eq_lem_10164 z z' q ht, aux_sym_876 _ (c.aux_sym_3864 g hg q)]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
theorem AuxStruct209.aux_le_lem_8048 (z z' : M.F) :
    c.auxDef_7978 c' - √(dist z z' ^ 2 + c.auxDef_7978 c - 2 * (c.aux_sym_281 g z' - c.aux_sym_281 g z)) * √(c'.auxDef_7978 c') ≤
      c'.aux_sym_281 g z' - c'.aux_sym_281 g z := by
  refine le_of_tendsto_of_tendsto (((((c.tendsto_nhds_lem_113 hg z z').const_mul 2).const_sub _).sqrt.mul_const _).const_sub _)
    (c'.tendsto_nhds_lem_113 hg z z') ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have aux_sym_7026 := AuxNs4555.aux_lem_33220 (auxDef_6773 z q) (auxDef_6773 z' q) (c.aux_sym_3864 g hg q) (c'.aux_sym_3864 g hg q)
  have root : dist (auxDef_6773 z q) (auxDef_6773 z' q) ^ 2 + aux_sym_2804 (c.aux_sym_3864 g hg q) ^ 2 - 2 * c.aux_sym_700 hg z z' q =
      q * (dist z z' ^ 2 + c.auxDef_7978 c - 2 * (c.aux_sym_700 hg z z' q / q)) := by
    rw [dist_eq_lem_10, c.aux_eq_lem_5304 hg]
    field_simp
  rw [← AuxStruct209.aux_sym_700, ← AuxStruct209.aux_sym_700, root, Real.sqrt_mul pos.le, c'.aux_eq_lem_7365 hg, AuxNs4555.aux_eq_lem_16369] at aux_sym_7026
  rw [le_div_iff₀' pos]
  linarith [AuxStruct209.aux_le_lem_2372 hg c c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem AuxNs4727.aux_le_lem_2807 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) (z : M.F) :
    𝔟.aux_sym_281 g z - h_step_20252.aux_sym_281 g z ≤ aux_sym_2804 z * √(𝔟.aux_sym_332 + h_step_20252.aux_sym_332 - 2 * (𝔟.aux_decl_208 h_step_20252).aux_sym_332) := by
  refine AuxNs4555.le_of_tendsto_nhds_lem_3 (u := fun q => 𝔟.matrixDef_181 g z q - h_step_20252.matrixDef_181 g z q) ?_ (AuxNs4555.tendsto_nhds_lem_188 _) fun q => ?_
  · simpa only [sub_div] using (𝔟.tendsto_nhds_lem_103 hg z).sub (h_step_20252.tendsto_nhds_lem_103 hg z)
  have aux_sym_3679 : dist (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) (aux_sym_6440.aux_sym_294 (h_step_20252.aux_sym_3864 g q)) ≤ √q * √(𝔟.aux_sym_332 + h_step_20252.aux_sym_332 - 2 * (𝔟.aux_decl_208 h_step_20252).aux_sym_332) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_lem, aux_sym_6440.aux_eq_lem_10643, aux_sym_6440.aux_eq_lem_10643, aux_sym_6440.aux_eq_lem_4130, (of_matrix_det_lem_14 hg q).val_eq,
      (of_matrix_det_lem_14 hg q).val_eq]
    linarith [(of_matrix_det_lem_14 hg q).aux_le_lem_9253 𝔟 h_step_20252]
  have := (dist_le_lem_38 (auxDef_6773 z q) (auxDef_6773 0 q) _ _).trans (mul_le_mul_of_nonneg_left aux_sym_3679 dist_nonneg)
  rw [dist_eq_lem_117, AuxNs4555.aux_eq_lem_16369] at this
  rw [AuxNs4727.matrixDef_181, AuxNs4727.matrixDef_181, aux_sym_2804]
  linarith
theorem aux_le_lem_914 (c : AuxStruct209 M) (z : M.F) (R : ℕ) (hz : AuxNs2652 z R) :
    limUnder cofinite (fun s : K => aux_sym_6129 z (c.aux_sym_347 (s, 1))) ≤ c.matrixDef_241 g z R ∧
      c.matrixDef_241 g z R ≤ aux_sym_6129 z (c.aux_sym_347 (-g 0 1, g 0 0)) := by
  obtain ⟨r, hr⟩ := c.tendsto_nhds_exists_lem_10 z
  have zero : c.aux_sym_281 g 0 = 0 := by simp [AuxStruct209.aux_sym_281, AuxNs4727.aux_lem_6402 hg, aux_sym_6440.aux_sym_8397]
  rw [← c.aux_eq_lem_10030 hg hz, (tendsto_nhds_lem_226 (F := fun p => aux_sym_6129 z (c.aux_sym_347 p)) hr).limUnder_eq]
  exact ⟨by simpa only [zero, zero_add, aux_sym_3680] using c.aux_le_lem_10053 hg 0 z hr, c.aux_le_lem_9326 hg z⟩
end AuxNs4651
end aux_sym_10033
end aux_sym_4249
