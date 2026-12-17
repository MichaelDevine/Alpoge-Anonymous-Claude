module

public import Proofs.Measure.MeasurePolyMatrix3
import Proofs.Polynomial.PolyMatrixTendstoEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

namespace AuxNs4727
variable (𝔟 h_step_20252 : AuxNs4727 M)
theorem aux_sym_9627 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (M := M) ((𝔟.b (e + 1)).map (aux_sym_8762 p (e + 1))) = aux_sym_3844.aux_sym_6360 (𝔟.b (e + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b e) := by
  rw [AuxNs1519.aux_eq_lem_10335 hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (AuxNs1519.aux_ne_zero_lem_252 hp), add_sub_cancel_right]

theorem aux_lem_9123 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (aux_sym_8762 p e) := AuxNs1519.aux_lem_9123 𝔟.sat.mul hp

private theorem aux_le_lem_10702 (p : K × K) (e : ℕ) : (𝔟.b e).map (aux_sym_8762 p e) ≤ 𝔟.aux_sym_347 p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (aux_sym_8762 p e)) e

private theorem tendsto_nhds_lem_88 {p : K × K} (hp : p ≠ 0) :
    Tendsto (fun e => aux_sym_3844.aux_sym_6360 (𝔟.b (e + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b e)) atTop (𝓝 (aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_347 p))) := by
  simp only [← 𝔟.aux_sym_9627 hp]
  exact (aux_sym_7861.tendsto_nhds_lem_146 (L := M.Sub Unit) (𝔟.aux_lem_9123 hp)).comp (tendsto_add_atTop_nat 1)

private theorem aux_lem_30095 : Monotone fun e => aux_sym_3844.aux_sym_6360 (𝔟.b (e + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b e) := fun e e' h => by
  simp only [← 𝔟.aux_sym_9627 (aux_ne_zero_lem_515 OnePoint.infty)]
  exact aux_sym_3844.aux_le_lem_1915 (𝔟.aux_lem_9123 (aux_ne_zero_lem_515 _) (Nat.succ_le_succ h))

theorem tendsto_nhds_lem_251 : Tendsto (fun e => aux_sym_3844.aux_sym_6360 (𝔟.b (e + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b e)) atTop (𝓝 𝔟.aux_sym_332) :=
  tendsto_atTop_ciSup 𝔟.aux_lem_30095
    ⟨_, Set.forall_mem_range.2 (𝔟.aux_lem_30095.ge_of_tendsto (𝔟.tendsto_nhds_lem_88 (aux_ne_zero_lem_515 OnePoint.infty)))⟩

theorem aux_sym_5305 {p : K × K} (hp : p ≠ 0) : aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_347 p) = 𝔟.aux_sym_332 :=
  tendsto_nhds_unique (𝔟.tendsto_nhds_lem_88 hp) 𝔟.tendsto_nhds_lem_251

theorem aux_eq_lem_6979 (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.aux_sym_347 (c • p) = 𝔟.aux_sym_347 p :=
  iSup_congr fun e => by rw [AuxNs1519.aux_eq_lem_6647, AuxStruct26.Sub.eq_of_matrix_lem_555 (pow_ne_zero _ hc).isUnit]

theorem aux_le_lem_53 {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟 ≤ h_step_20252) (p : K × K) : 𝔟.aux_sym_347 p ≤ h_step_20252.aux_sym_347 p :=
  iSup_mono fun e => AuxStruct26.Sub.aux_lem_91 _ (aux_iff_lem_16.1 h e)

theorem aux_mono_lem_150 : Monotone fun e : ℕ => e * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by
    have := 𝔟.aux_lem_30095.ge_of_tendsto 𝔟.tendsto_nhds_lem_251 e
    push_cast
    linarith

private theorem aux_sym_5371 (e : ℕ) : aux_sym_3844.aux_sym_6360 (𝔟.b e) ≤ e * 𝔟.aux_sym_332 := by
  simpa [AuxNs1519.aux_eq_zero_lem_495] using 𝔟.aux_mono_lem_150 e.zero_le

theorem aux_le_lem_6648 : 0 ≤ 𝔟.aux_sym_92 := Real.iSup_nonneg fun e => sub_nonneg.2 (𝔟.aux_sym_5371 e)

theorem AuxNs586.tendsto_nhds_lem_8 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) :
    Tendsto (fun e : ℕ => e * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b e)) atTop (𝓝 𝔟.aux_sym_92) := tendsto_atTop_ciSup 𝔟.aux_mono_lem_150 h

private theorem AuxNs586.aux_le_lem_6012 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (e : ℕ) : e * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b e) ≤ 𝔟.aux_sym_92 := le_ciSup h e

private theorem aux_le_lem_8059 {𝔟 : AuxNs4727 M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b e) ≤ C) :
    𝔟.AuxNs586 ∧ 𝔟.aux_sym_92 ≤ C := ⟨⟨C, Set.forall_mem_range.2 h⟩, ciSup_le h⟩

private theorem aux_eq_lem_3482 {𝔟 : AuxNs4727 M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ aux_sym_3844.aux_sym_6360 (𝔟.b e))
    (high : ∀ e : ℕ, aux_sym_3844.aux_sym_6360 (𝔟.b e) ≤ e * ρ) : 𝔟.aux_sym_332 = ρ := by
  have h₁ : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ * aux_sym_3844.aux_sym_6360 (𝔟.b e)) atTop (𝓝 𝔟.aux_sym_332) := by
    simpa only [Finset.sum_range_sub fun e => aux_sym_3844.aux_sym_6360 (𝔟.b e), AuxNs1519.aux_eq_zero_lem_495, sub_zero] using 𝔟.tendsto_nhds_lem_251.cesaro
  have h₂ : Tendsto (fun e : ℕ => ρ - (e : ℝ)⁻¹ * C) atTop (𝓝 ρ) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const C).const_sub ρ
  refine tendsto_nhds_unique h₁ (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_)
  all_goals filter_upwards [eventually_gt_atTop 0] with e he
  all_goals have aux_sym_7719 : (0 : ℝ) < e := Nat.cast_pos.2 he
  · rw [le_inv_mul_iff₀ aux_sym_7719, mul_sub, mul_inv_cancel_left₀ aux_sym_7719.ne']
    exact low e
  · exact (inv_mul_le_iff₀ aux_sym_7719).2 (high e)

theorem aux_eq_lem_3140 (S : M.Sub Unit) (p : K × K) : (const S).aux_sym_347 p = S := by
  have hb : ∀ e, (const S).b e = S.pow (Fin e) := fun e => AuxNs1519.aux_lem_13448 S
  refine le_antisymm (iSup_le fun e => ?_) (((const S).aux_le_lem_10702 p 1).trans_eq' ?_)
  · rw [hb]
    exact (AuxStruct26.Sub.le_of_matrix_lem_94 _ S).trans_eq (AuxStruct26.Sub.aux_eq_lem_16223 S)
  · rw [hb, AuxStruct26.Sub.aux_eq_lem_240 (s := Matrix.of fun _ _ => 1), AuxStruct26.Sub.aux_eq_lem_16223]
    ext
    simp [Matrix.mul_apply, aux_sym_8762]

theorem aux_eq_lem_12304 (S : M.Sub Unit) : (const S).aux_sym_332 = aux_sym_3844.aux_sym_6360 S := by
  rw [← (const S).aux_sym_5305 (aux_ne_zero_lem_515 OnePoint.infty), aux_eq_lem_3140]

theorem aux_eq_zero_lem_212 (S : M.Sub Unit) : (const S).AuxNs586 ∧ (const S).aux_sym_92 = 0 := by
  have h := aux_le_lem_8059 (𝔟 := const S) (C := 0) fun e => by
    rw [aux_eq_lem_12304, show (const S).b e = aux_sym_3244 fun _ => S from rfl, sum_eq_lem_866]
    simp
  exact ⟨h.1, h.2.antisymm (aux_le_lem_6648 _)⟩

theorem aux_eq_lem_15885 (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := aux_eq_lem_13467
theorem aux_eq_lem_1469 (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := aux_eq_lem_12432

section
variable [Infinite K] {𝔟 h_step_20252}
set_option linter.unusedSectionVars false
omit [Infinite K] in
private theorem aux_lem_23507 (𝔟 h_step_20252 : AuxNs4727 M) (e : ℕ) : aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b e ⊔ h_step_20252.b e) =
    aux_sym_3844.aux_sym_6360 (𝔟.b e) + aux_sym_3844.aux_sym_6360 (h_step_20252.b e) - aux_sym_3844.aux_sym_6360 ((𝔟.aux_decl_208 h_step_20252).b e) :=
  eq_sub_of_add_eq (aux_sym_3844.aux_eq_lem_14465 _ _)

omit [Infinite K] in
private theorem aux_le_lem_1338 (𝔟 h_step_20252 : AuxNs4727 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (M := M) ((𝔟.b e ⊔ h_step_20252.b e).map (aux_sym_8762 p e)) ≤ 𝔟.aux_sym_332 + h_step_20252.aux_sym_332 - aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 p ⊓ h_step_20252.aux_sym_347 p) := by
  rw [← 𝔟.aux_sym_5305 hp, ← h_step_20252.aux_sym_5305 hp, ← aux_sym_3844.aux_eq_lem_14465, add_sub_cancel_right, AuxStruct26.Sub.of_matrix_lem_4]
  exact aux_sym_3844.aux_le_lem_1915 (sup_le_sup (𝔟.aux_le_lem_10702 p e) (h_step_20252.aux_le_lem_10702 p e))

theorem aux_le_lem_9253 (𝔟 h_step_20252 : AuxNs4727 M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.aux_decl_208 h_step_20252).aux_sym_332 ≤ aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 p ⊓ h_step_20252.aux_sym_347 p) := by
  rw [← aux_sym_5305 _ hp]
  exact aux_sym_3844.aux_le_lem_1915 (le_inf (aux_le_lem_53 (aux_iff_lem_16.2 fun _ => inf_le_left) p) (aux_le_lem_53 (aux_iff_lem_16.2 fun _ => inf_le_right) p))

private theorem aux_le_lem_7334 (𝔟 h_step_20252 : AuxNs4727 M) (s : OnePoint K) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (M := M) ((𝔟.b e ⊔ h_step_20252.b e).map (aux_sym_8762 (aux_sym_283 s) e)) ≤ 𝔟.aux_sym_332 + h_step_20252.aux_sym_332 - (𝔟.aux_decl_208 h_step_20252).aux_sym_332 :=
  (aux_le_lem_1338 𝔟 h_step_20252 (aux_ne_zero_lem_515 s) e).trans (sub_le_sub_left (aux_le_lem_9253 𝔟 h_step_20252 (aux_ne_zero_lem_515 s)) _)

theorem AuxNs586.aux_decl_208 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) : (𝔟.aux_decl_208 h_step_20252).AuxNs586 :=
  (aux_le_lem_8059 (C := 𝔟.aux_sym_92 + h_step_20252.aux_sym_92) fun e => by
    have := AuxNs1519.le_of_eventually_lem_5 (.of_forall fun s => aux_le_lem_7334 𝔟 h_step_20252 s e)
    rw [aux_lem_23507] at this
    linarith [h.aux_le_lem_6012 e, h'.aux_le_lem_6012 e]).1

theorem aux_lem_20550 {a : AuxStruct302 M} (h : a.AuxNs387) (ρ C : ℝ) (aux_sym_398 : ∀ s e, aux_sym_3844.aux_sym_6360 (M := M) ((a e).map (aux_sym_8762 (aux_sym_283 s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ aux_sym_3844.aux_sym_6360 (a e)) :
    (gen a h).AuxNs586 ∧ (gen a h).aux_sym_332 = ρ ∧ (gen a h).aux_sym_92 ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => aux_sym_3844.aux_sym_6360 (M := M) (⨆ e, (a e).map (aux_sym_8762 (aux_sym_283 s) e))) cofinite (𝓝 ρ) := by
  have low : ∀ e : ℕ, e * ρ - C ≤ aux_sym_3844.aux_sym_6360 ((gen a h).b e) := fun e => (hlg e).trans (aux_sym_3844.aux_le_lem_1915 (AuxNs1519.aux_le_lem_10704 a e))
  have hrk : (gen a h).aux_sym_332 = ρ := aux_eq_lem_3482 low (AuxNs1519.aux_le_lem_3877 h aux_sym_398)
  have aux_sym_4448 := aux_le_lem_8059 (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨aux_sym_4448.1, hrk, aux_sym_4448.2, AuxNs1519.aux_le_lem_10704 a, AuxNs1519.tendsto_nhds_lem_228 h aux_sym_398 hlg⟩

private theorem aux_eq_lem_8476 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    (𝔟.aux_decl_351 h_step_20252).AuxNs586 ∧ (𝔟.aux_decl_351 h_step_20252).aux_sym_332 = 𝔟.aux_sym_332 + h_step_20252.aux_sym_332 - (𝔟.aux_decl_208 h_step_20252).aux_sym_332 :=
  (aux_lem_20550 (𝔟.sat.mul.aux_decl_213 h_step_20252.sat.mul) _ (𝔟.aux_sym_92 + h_step_20252.aux_sym_92) (aux_le_lem_7334 𝔟 h_step_20252) fun e => by
    rw [aux_lem_23507]
    linarith [h.aux_le_lem_6012 e, h'.aux_le_lem_6012 e, (𝔟.aux_decl_208 h_step_20252).aux_sym_5371 e]).imp_right And.left

theorem AuxNs586.aux_decl_351 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) : (𝔟.aux_decl_351 h_step_20252).AuxNs586 := (aux_eq_lem_8476 h h').1
theorem aux_eq_lem_5290 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) : (𝔟.aux_decl_351 h_step_20252).aux_sym_332 + (𝔟.aux_decl_208 h_step_20252).aux_sym_332 = 𝔟.aux_sym_332 + h_step_20252.aux_sym_332 :=
  eq_sub_iff_add_eq.1 (aux_eq_lem_8476 h h').2
theorem aux_le_lem_2772 : 𝔟 ≤ 𝔟.aux_decl_351 h_step_20252 :=
  aux_iff_lem_16.2 fun e => le_sup_left.trans (AuxNs1519.aux_le_lem_10704 (fun e => 𝔟.b e ⊔ h_step_20252.b e) e)
theorem aux_le_lem_9201 : h_step_20252 ≤ 𝔟.aux_decl_351 h_step_20252 :=
  aux_iff_lem_16.2 fun e => le_sup_right.trans (AuxNs1519.aux_le_lem_10704 (fun e => 𝔟.b e ⊔ h_step_20252.b e) e)

theorem drop (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) (T : Finset (OnePoint K)) :
    (𝔟.aux_decl_351 h_step_20252).aux_sym_92 + (𝔟.aux_decl_208 h_step_20252).aux_sym_92 + ∑ s ∈ T, (aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_283 s) ⊓ h_step_20252.aux_sym_347 (aux_sym_283 s)) - (𝔟.aux_decl_208 h_step_20252).aux_sym_332)
      ≤ 𝔟.aux_sym_92 + h_step_20252.aux_sym_92 := by
  obtain ⟨q, hq, aux_sym_9907⟩ := AuxNs1519.aux_sym_1986 (M := M) T
  refine le_of_tendsto' (((h.aux_decl_351 h').tendsto_nhds_lem_8.add
    ((h.aux_decl_208 h').tendsto_nhds_lem_8.comp (tendsto_add_atTop_nat T.card))).add_const _) fun e => ?_
  have h₁ := aux_sym_9907 e _ rfl (𝔟.b (e + T.card) ⊔ h_step_20252.b (e + T.card))
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) => aux_le_lem_1338 𝔟 h_step_20252 (aux_ne_zero_lem_515 s) (e + T.card)
  have h₃ : aux_sym_3844.aux_sym_6360 (M := M) ((𝔟.b (e + T.card) ⊔ h_step_20252.b (e + T.card)).aux_sym_254 (polyMatrixCoeffDef_3 q e (e + T.card))) ≤
      aux_sym_3844.aux_sym_6360 ((𝔟.aux_decl_351 h_step_20252).b e) := aux_sym_3844.aux_le_lem_1915 (AuxNs1519.le_of_poly_lem_102 (a := fun e => 𝔟.b e ⊔ h_step_20252.b e) hq rfl)
  have h₄ := h.aux_le_lem_6012 (e + T.card)
  have h₅ := h'.aux_le_lem_6012 (e + T.card)
  rw [aux_lem_23507] at h₁
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply, (aux_eq_lem_8476 h h').2,
    Nat.cast_add] at *
  linarith

theorem tendsto_nhds_lem_5 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    Tendsto (fun s : OnePoint K => aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_283 s) ⊓ h_step_20252.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 (𝔟.aux_decl_208 h_step_20252).aux_sym_332) := by
  have := AuxNs1519.tendsto_nhds_of_finset_lem (c := 𝔟.aux_sym_92 + h_step_20252.aux_sym_92) (fun s => sub_nonneg.2 (aux_le_lem_9253 𝔟 h_step_20252 (aux_ne_zero_lem_515 s)))
    fun T => by linarith [drop h h' T, (𝔟.aux_decl_351 h_step_20252).aux_le_lem_6648, (𝔟.aux_decl_208 h_step_20252).aux_le_lem_6648]
  simpa using this.add_const (𝔟.aux_decl_208 h_step_20252).aux_sym_332
end

theorem tendsto_nhds_le_lem_25 [Infinite K] {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N) (h : 𝔟.AuxNs586) :
    (𝔟.aux_sym_10573 d).AuxNs586 ∧ (𝔟.aux_sym_10573 d).aux_sym_332 = 𝔟.aux_sym_332 ∧ (𝔟.aux_sym_10573 d).aux_sym_92 ≤ 𝔟.aux_sym_92 ∧
      Tendsto (fun s => AuxStruct315.aux_decl_247 ((𝔟.aux_sym_10573 d).aux_sym_347 (aux_sym_283 s)) (d.aux_sym_8744 Unit (𝔟.aux_sym_347 (aux_sym_283 s)))) cofinite (𝓝 0) := by
  have aux_sym_398 : ∀ s e, (d.aux_sym_8744 (Fin e) (𝔟.b e)).map (aux_sym_8762 (aux_sym_283 s) e) ≤ d.aux_sym_8744 Unit (𝔟.aux_sym_347 (aux_sym_283 s)) := fun s e =>
    (d.map_le _ _).trans ((d.aux_sym_8744 Unit).monotone (𝔟.aux_le_lem_10702 _ e))
  have hgr : ∀ s, aux_sym_3844.aux_sym_6360 (d.aux_sym_8744 Unit (𝔟.aux_sym_347 (aux_sym_283 s))) = 𝔟.aux_sym_332 := fun s => by rw [d.aux_sym_6370, 𝔟.aux_sym_5305 (aux_ne_zero_lem_515 s)]
  obtain ⟨fin, hrk, aux_sym_4448, le, lim⟩ := aux_lem_20550 (𝔟.sat.mul.aux_sym_10573 d) 𝔟.aux_sym_332 𝔟.aux_sym_92
    (fun s e => (aux_sym_3844.aux_le_lem_1915 (aux_sym_398 s e)).trans_eq (hgr s)) fun e => by rw [d.aux_sym_6370]; linarith [h.aux_le_lem_6012 e]
  refine ⟨fin, hrk, aux_sym_4448, squeeze_zero (fun s => AuxStruct315.aux_le_lem_7355 _ _) (fun s => ?_)
    (by simpa using (lim.const_sub 𝔟.aux_sym_332).const_mul 2)⟩
  have h₁ := aux_sym_3844.aux_eq_lem_14465 ((𝔟.aux_sym_10573 d).aux_sym_347 (aux_sym_283 s)) (d.aux_sym_8744 Unit (𝔟.aux_sym_347 (aux_sym_283 s)))
  have h₂ : aux_sym_3844.aux_sym_6360 (M := N) (⨆ e, (d.aux_sym_8744 (Fin e) (𝔟.b e)).map (aux_sym_8762 (aux_sym_283 s) e)) ≤
      aux_sym_3844.aux_sym_6360 (M := N) ((𝔟.aux_sym_10573 d).aux_sym_347 (aux_sym_283 s) ⊓ d.aux_sym_8744 Unit (𝔟.aux_sym_347 (aux_sym_283 s))) :=
    aux_sym_3844.aux_le_lem_1915 (le_inf (iSup_mono fun e => AuxStruct26.Sub.aux_lem_91 _ (le e)) (iSup_le (aux_sym_398 s)))
  rw [hgr, aux_sym_5305 _ (aux_ne_zero_lem_515 s), show (𝔟.aux_sym_10573 d).aux_sym_332 = 𝔟.aux_sym_332 from hrk] at h₁
  simp only [AuxStruct315.aux_decl_247, aux_sym_3844.aux_eq_lem_4150]
  linarith
end AuxNs4727
end aux_sym_10033
end aux_sym_4249
