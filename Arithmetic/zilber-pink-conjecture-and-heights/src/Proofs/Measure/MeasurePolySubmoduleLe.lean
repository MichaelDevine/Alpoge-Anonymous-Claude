module
public import Proofs.Measure.MeasurePolyMatrix11
import Proofs.Polynomial.PolyMatrixSubmoduleLe2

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
private theorem aux_sym_2322 {ι : Type} [Fintype ι] {A B : M.Sub ι} (h : A ≤ B) : aux_sym_3844.aux_sym_6360 A ≤ aux_sym_3844.aux_sym_6360 B :=
  aux_sym_3844.aux_sym_4351.monotone h
private theorem aux_le_lem_10702 (p : K × K) (e : ℕ) : (𝔟.b e).map (aux_sym_8762 p e) ≤ 𝔟.aux_sym_347 p :=
  le_iSup (fun e => (𝔟.b e).map (aux_sym_8762 p e)) e
theorem aux_sym_9627 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (M := M) ((𝔟.b (e + 1)).map (aux_sym_8762 p (e + 1))) = aux_sym_3844.aux_sym_6360 (𝔟.b (e + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b e) := by
  have h := AuxNs1519.aux_eq_lem_10335 (M := M) hp (𝔟.b (e + 1))
  rw [𝔟.sat _ _ e (AuxNs1519.aux_ne_zero_lem_252 hp)] at h
  linarith
theorem aux_lem_9123 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (aux_sym_8762 p e) :=
  AuxNs1519.aux_lem_9123 𝔟.sat.mul hp
private theorem aux_sym_4022 : ((1 : K), (0 : K)) ≠ 0 := by simp

private theorem aux_lem_30095 : Monotone fun e => aux_sym_3844.aux_sym_6360 (𝔟.b (e + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b e) := fun i j hij => by
  simp only [← 𝔟.aux_sym_9627 aux_sym_4022]
  exact aux_sym_2322 (𝔟.aux_lem_9123 aux_sym_4022 (by omega : i + 1 ≤ j + 1))
private theorem aux_lem_17980 : BddAbove (Set.range fun e => aux_sym_3844.aux_sym_6360 (𝔟.b (e + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b e)) :=
  ⟨aux_sym_3844.aux_sym_6360 (⊤ : M.Sub Unit),
      by rintro _ ⟨e, rfl⟩; exact (𝔟.aux_sym_9627 aux_sym_4022 e).ge.trans (aux_sym_2322 le_top)⟩
theorem tendsto_nhds_lem_251 : Tendsto (fun e => aux_sym_3844.aux_sym_6360 (𝔟.b (e + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b e)) atTop (𝓝 𝔟.aux_sym_332) :=
  tendsto_atTop_ciSup 𝔟.aux_lem_30095 𝔟.aux_lem_17980
private theorem aux_le_lem_10071 (e : ℕ) : aux_sym_3844.aux_sym_6360 (𝔟.b (e + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b e) ≤ 𝔟.aux_sym_332 := le_ciSup 𝔟.aux_lem_17980 e
theorem aux_sym_5305 {p : K × K} (hp : p ≠ 0) : aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_347 p) = 𝔟.aux_sym_332 :=
  tendsto_nhds_unique (((aux_sym_7861.tendsto_nhds_lem_146 (𝔟.aux_lem_9123 hp)).comp
      (tendsto_add_atTop_nat 1)).congr
    fun e => 𝔟.aux_sym_9627 hp e) 𝔟.tendsto_nhds_lem_251
private theorem aux_le_lem_1759 (p : K × K) (c : K) : 𝔟.aux_sym_347 (c • p) ≤ 𝔟.aux_sym_347 p := iSup_mono fun e => by
  rw [AuxNs1519.aux_eq_lem_6647]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [aux_eq_lem_12521]
  exact Submodule.smul_mem _ _ (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩)
theorem aux_eq_lem_6979 (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.aux_sym_347 (c • p) = 𝔟.aux_sym_347 p :=
  le_antisymm (𝔟.aux_le_lem_1759 p c)
      (by simpa [smul_smul, inv_mul_cancel₀ hc] using 𝔟.aux_le_lem_1759 (c • p) c⁻¹)
theorem aux_le_lem_53 {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟 ≤ h_step_20252) (p : K × K) : 𝔟.aux_sym_347 p ≤ h_step_20252.aux_sym_347 p :=
  iSup_mono fun e => AuxStruct26.Sub.aux_lem_91 _ (aux_iff_lem_16.1 h e)
theorem aux_mono_lem_150 : Monotone fun e : ℕ => e * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by have := 𝔟.aux_le_lem_10071 e; push_cast; linarith
private theorem aux_sym_5371 (e : ℕ) : aux_sym_3844.aux_sym_6360 (𝔟.b e) ≤ e * 𝔟.aux_sym_332 := by
  have h := 𝔟.aux_mono_lem_150 (Nat.zero_le e)
  have h0 := AuxNs1519.aux_eq_zero_lem_495 (𝔟.b 0)
  simp only [Nat.cast_zero, zero_mul, zero_sub] at h
  linarith
theorem aux_le_lem_6648 : 0 ≤ 𝔟.aux_sym_92 := Real.iSup_nonneg fun e => by linarith [𝔟.aux_sym_5371 e]
theorem AuxNs586.tendsto_nhds_lem_8 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) :
    Tendsto (fun e : ℕ => e * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b e)) atTop (𝓝 𝔟.aux_sym_92) := tendsto_atTop_ciSup 𝔟.aux_mono_lem_150 h
private theorem AuxNs586.aux_le_lem_6012 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (e : ℕ) : e * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b e) ≤ 𝔟.aux_sym_92 :=
  le_ciSup h e
private theorem aux_le_lem_8059 {𝔟 : AuxNs4727 M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b e) ≤ C) :
    𝔟.AuxNs586 ∧ 𝔟.aux_sym_92 ≤ C := ⟨⟨C, by rintro _ ⟨e, rfl⟩; exact h e⟩, ciSup_le h⟩
theorem aux_eq_lem_3140 (S : M.Sub Unit) (p : K × K) : (const S).aux_sym_347 p = S := by
  refine le_antisymm (iSup_le fun e y hy => ?_) (le_iSup_of_le 1 fun y hy => ?_)
  · obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
    rw [show aux_sym_47 M.W (aux_sym_8762 p e) x = ∑ i, aux_sym_8762 p e () i • fun _ : Unit => x i from
      funext fun k => by simp [aux_sym_9294, Finset.sum_apply, aux_sym_8762]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((aux_iff_lem_857 _ x).1 hx i)
  · refine AuxStruct26.Sub.aux_sym_206.2 ⟨fun _ => y (), (aux_iff_lem_857 _ _).2 fun _ => hy, funext fun k => ?_⟩
    simp [aux_sym_9294, aux_sym_8762]
private theorem aux_eq_lem_1067 (S : M.Sub Unit) (e : ℕ) : aux_sym_3844.aux_sym_6360 ((const S).b e) = e * aux_sym_3844.aux_sym_6360 S := by
  simp [const, sum_eq_lem_866]
theorem aux_eq_lem_12304 (S : M.Sub Unit) : (const S).aux_sym_332 = aux_sym_3844.aux_sym_6360 S := by
  simp only [aux_sym_332, aux_eq_lem_1067]
  push_cast
  ring_nf
  exact ciSup_const
theorem aux_eq_zero_lem_212 (S : M.Sub Unit) : (const S).AuxNs586 ∧ (const S).aux_sym_92 = 0 := by
  have h : ∀ e : ℕ, e * (const S).aux_sym_332 - aux_sym_3844.aux_sym_6360 ((const S).b e) = 0 := fun e =>
      by rw [aux_eq_lem_12304, aux_eq_lem_1067]; ring
  refine ⟨⟨0, by rintro _ ⟨e, rfl⟩; exact (h e).le⟩, ?_⟩
  simp only [aux_sym_92, h, ciSup_const]
theorem aux_eq_lem_15885 (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := aux_eq_lem_13467
theorem aux_eq_lem_1469 (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := aux_eq_lem_12432
private theorem aux_le_lem_9694 {x C : ℝ} (h : ∀ k : ℕ, k * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := exists_nat_gt (C / x)
  have := h k
  rw [div_lt_iff₀ (not_le.1 hx)] at hk
  linarith

private theorem aux_eq_lem_3482 {𝔟 : AuxNs4727 M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ aux_sym_3844.aux_sym_6360 (𝔟.b e))
    (high : ∀ e : ℕ, aux_sym_3844.aux_sym_6360 (𝔟.b e) ≤ e * ρ) : 𝔟.aux_sym_332 = ρ := by
  refine le_antisymm (ciSup_le fun n => ?_) ?_
  · have sum : ∀ k : ℕ, k * (aux_sym_3844.aux_sym_6360 (𝔟.b (n + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b n)) ≤ aux_sym_3844.aux_sym_6360 (𝔟.b (n + k)) -
        aux_sym_3844.aux_sym_6360 (𝔟.b n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := 𝔟.aux_lem_30095 (Nat.le_add_right n k)
        rw [← add_assoc]
        push_cast
        simp only at this
        linarith
    refine sub_nonpos.1 (aux_le_lem_9694 (C := C) fun k => ?_)
    have := sum k
    have := low n
    have := high (n + k)
    push_cast at *
    linarith
  · refine sub_nonpos.1 (aux_le_lem_9694 (C := C) fun k => ?_)
    have := low k
    have := 𝔟.aux_sym_5371 k
    linarith

section
variable [Infinite K] {𝔟 h_step_20252}
set_option linter.unusedSectionVars false
theorem aux_le_lem_9253 (𝔟 h_step_20252 : AuxNs4727 M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.aux_decl_208 h_step_20252).aux_sym_332 ≤ aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 p ⊓ h_step_20252.aux_sym_347 p) := by
  rw [← aux_sym_5305 _ hp]
  exact aux_sym_2322 (le_inf (aux_le_lem_53 (aux_iff_lem_16.2 fun _ => inf_le_left) p)
      (aux_le_lem_53 (aux_iff_lem_16.2 fun _ => inf_le_right) p))
private theorem aux_lem_23507 (𝔟 h_step_20252 : AuxNs4727 M) (e : ℕ) : aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b e ⊔ h_step_20252.b e) =
    aux_sym_3844.aux_sym_6360 (𝔟.b e) + aux_sym_3844.aux_sym_6360 (h_step_20252.b e) - aux_sym_3844.aux_sym_6360 ((𝔟.aux_decl_208 h_step_20252).b e) := by
  have := aux_sym_3844.aux_eq_lem_14465 (𝔟.b e) (h_step_20252.b e)
  change _ = _ - aux_sym_3844.aux_sym_6360 (𝔟.b e ⊓ h_step_20252.b e)
  linarith

private theorem aux_le_lem_1338 (𝔟 h_step_20252 : AuxNs4727 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (M := M) ((𝔟.b e ⊔ h_step_20252.b e).map (aux_sym_8762 p e)) ≤ 𝔟.aux_sym_332 + h_step_20252.aux_sym_332 - aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 p ⊓ h_step_20252.aux_sym_347 p) := by
  have := aux_sym_3844.aux_eq_lem_14465 (𝔟.aux_sym_347 p) (h_step_20252.aux_sym_347 p)
  have := aux_sym_2322 (M := M) (sup_le_sup (𝔟.aux_le_lem_10702 p e) (h_step_20252.aux_le_lem_10702 p e))
  rw [AuxStruct26.Sub.of_matrix_lem_4]
  rw [aux_sym_5305 _ hp, aux_sym_5305 _ hp] at *
  linarith
private theorem aux_le_lem_7334 (𝔟 h_step_20252 : AuxNs4727 M) (s : OnePoint K) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (M := M) ((𝔟.b e ⊔ h_step_20252.b e).map (aux_sym_8762 (aux_sym_283 s) e)) ≤ 𝔟.aux_sym_332 + h_step_20252.aux_sym_332 - (𝔟.aux_decl_208 h_step_20252).aux_sym_332 :=
  (aux_le_lem_1338 𝔟 h_step_20252 (aux_ne_zero_lem_515 s) e).trans (by linarith [aux_le_lem_9253 𝔟 h_step_20252 (aux_ne_zero_lem_515 s)])
theorem AuxNs586.aux_decl_208 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) : (𝔟.aux_decl_208 h_step_20252).AuxNs586 := by
  refine ⟨𝔟.aux_sym_92 + h_step_20252.aux_sym_92, ?_⟩
  rintro _ ⟨e, rfl⟩
  have := AuxNs1519.le_of_eventually_lem_5 (Eventually.of_forall fun s => aux_le_lem_7334 𝔟
      h_step_20252 s e)
  have := aux_lem_23507 𝔟 h_step_20252 e
  have := h.aux_le_lem_6012 e
  have := h'.aux_le_lem_6012 e
  dsimp only
  linarith

theorem aux_lem_20550 {a : AuxStruct302 M} (h : a.AuxNs387) (ρ C : ℝ) (aux_sym_398 : ∀ s e, aux_sym_3844.aux_sym_6360 (M := M) ((a e).map (aux_sym_8762 (aux_sym_283 s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ aux_sym_3844.aux_sym_6360 (a e)) :
    (gen a h).AuxNs586 ∧ (gen a h).aux_sym_332 = ρ ∧ (gen a h).aux_sym_92 ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => aux_sym_3844.aux_sym_6360 (M := M) (⨆ e, (a e).map (aux_sym_8762 (aux_sym_283 s) e))) cofinite (𝓝 ρ) := by
  have hle : ∀ e, a e ≤ (gen a h).b e := AuxNs1519.aux_le_lem_10704 a
  have low : ∀ e : ℕ, e * ρ - C ≤ aux_sym_3844.aux_sym_6360 ((gen a h).b e) := fun e => (hlg e).trans (aux_sym_2322 (hle e))
  have hrk := aux_eq_lem_3482 low (AuxNs1519.aux_le_lem_3877 h aux_sym_398)
  obtain ⟨hf, hd⟩ := aux_le_lem_8059 (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨hf, hrk, hd, hle, AuxNs1519.tendsto_nhds_lem_228 h aux_sym_398 hlg⟩

private theorem aux_eq_lem_8476 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    (𝔟.aux_decl_351 h_step_20252).AuxNs586 ∧ (𝔟.aux_decl_351 h_step_20252).aux_sym_332 = 𝔟.aux_sym_332 + h_step_20252.aux_sym_332 - (𝔟.aux_decl_208 h_step_20252).aux_sym_332 := by
  obtain ⟨hf, hr, -⟩ := aux_lem_20550 (𝔟.sat.mul.aux_decl_213 h_step_20252.sat.mul) _ (𝔟.aux_sym_92 + h_step_20252.aux_sym_92)
      (aux_le_lem_7334 𝔟 h_step_20252) fun e => by
    have := aux_lem_23507 𝔟 h_step_20252 e
    have := h.aux_le_lem_6012 e
    have := h'.aux_le_lem_6012 e
    have := (𝔟.aux_decl_208 h_step_20252).aux_sym_5371 e
    linarith
  exact ⟨hf, hr⟩
theorem AuxNs586.aux_decl_351 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) : (𝔟.aux_decl_351 h_step_20252).AuxNs586 := (aux_eq_lem_8476 h h').1
theorem aux_eq_lem_5290 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) : (𝔟.aux_decl_351 h_step_20252).aux_sym_332 + (𝔟.aux_decl_208 h_step_20252).aux_sym_332 = 𝔟.aux_sym_332 + h_step_20252.aux_sym_332 := by
  linarith [(aux_eq_lem_8476 h h').2]
theorem aux_le_lem_2772 : 𝔟 ≤ 𝔟.aux_decl_351 h_step_20252 :=
  aux_iff_lem_16.2 fun e => le_sup_left.trans (AuxNs1519.aux_le_lem_10704 (fun e => 𝔟.b e ⊔ h_step_20252.b e) e)
theorem aux_le_lem_9201 : h_step_20252 ≤ 𝔟.aux_decl_351 h_step_20252 :=
  aux_iff_lem_16.2 fun e => le_sup_right.trans (AuxNs1519.aux_le_lem_10704 (fun e => 𝔟.b e ⊔ h_step_20252.b e) e)

theorem drop (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) (T : Finset (OnePoint K)) :
    (𝔟.aux_decl_351 h_step_20252).aux_sym_92 + (𝔟.aux_decl_208 h_step_20252).aux_sym_92 + ∑ s ∈ T, (aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_283 s) ⊓ h_step_20252.aux_sym_347 (aux_sym_283 s)) - (𝔟.aux_decl_208 h_step_20252).aux_sym_332)
      ≤ 𝔟.aux_sym_92 + h_step_20252.aux_sym_92 := by
  obtain ⟨q, hq, hL⟩ := AuxNs1519.aux_sym_1986 (M := M) T
  have aux_sym_5952 := aux_eq_lem_8476 h h'
  refine le_of_tendsto' ((aux_sym_5952.1.tendsto_nhds_lem_8.add ((h.aux_decl_208 h').tendsto_nhds_lem_8.comp
      (tendsto_add_atTop_nat T.card))).add_const _)
    fun e => ?_
  have h1 := hL e _ rfl (𝔟.b (e + T.card) ⊔ h_step_20252.b (e + T.card))
  have h2 : aux_sym_3844.aux_sym_6360 ((𝔟.b (e + T.card) ⊔ h_step_20252.b (e + T.card)).aux_sym_254 (polyMatrixCoeffDef_3 q e (e + T.card))) ≤
      aux_sym_3844.aux_sym_6360 ((𝔟.aux_decl_351 h_step_20252).b e) :=
    aux_sym_2322 (AuxNs1519.le_of_poly_lem_102 (a := fun e => 𝔟.b e ⊔ h_step_20252.b e) (e := e)
            (e' := e + T.card) hq rfl)
  have h3 := Finset.sum_le_sum fun s (_ : s ∈ T) => aux_le_lem_1338 𝔟 h_step_20252 (aux_ne_zero_lem_515 s) (e + T.card)
  have := aux_lem_23507 𝔟 h_step_20252 (e + T.card)
  have := h.aux_le_lem_6012 (e + T.card)
  have := h'.aux_le_lem_6012 (e + T.card)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply] at h3 ⊢
  rw [aux_sym_5952.2]
  push_cast at *
  linarith
theorem tendsto_nhds_lem_5 (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    Tendsto (fun s : OnePoint K => aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_283 s) ⊓ h_step_20252.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 (𝔟.aux_decl_208 h_step_20252).aux_sym_332) := by
  have := AuxNs1519.tendsto_nhds_of_finset_lem (c := 𝔟.aux_sym_92 + h_step_20252.aux_sym_92)
      (fun s => sub_nonneg.2 (aux_le_lem_9253 𝔟 h_step_20252 (aux_ne_zero_lem_515 s)))
    fun T => by linarith [drop h h' T, (𝔟.aux_decl_351 h_step_20252).aux_le_lem_6648, (𝔟.aux_decl_208 h_step_20252).aux_le_lem_6648]
  simpa using this.add_const (𝔟.aux_decl_208 h_step_20252).aux_sym_332
end

theorem tendsto_nhds_le_lem_25 [Infinite K] {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N) (h : 𝔟.AuxNs586) :
    (𝔟.aux_sym_10573 d).AuxNs586 ∧ (𝔟.aux_sym_10573 d).aux_sym_332 = 𝔟.aux_sym_332 ∧ (𝔟.aux_sym_10573 d).aux_sym_92 ≤ 𝔟.aux_sym_92 ∧
      Tendsto (fun s => AuxStruct315.aux_decl_247 ((𝔟.aux_sym_10573 d).aux_sym_347 (aux_sym_283 s)) (d.aux_sym_8744 Unit (𝔟.aux_sym_347 (aux_sym_283 s)))) cofinite (𝓝 0) := by
  have aux_sym_963 : ∀ s e, ((d.aux_sym_8744 (Fin e) (𝔟.b e)).map (aux_sym_8762 (aux_sym_283 s) e)) ≤ d.aux_sym_8744 Unit (𝔟.aux_sym_347 (aux_sym_283 s)) :=
    fun s e => (d.map_le _ _).trans ((d.aux_sym_8744 Unit).mono (𝔟.aux_le_lem_10702 _ e))
  obtain ⟨hf, hr, hd, hle, ht⟩ := aux_lem_20550 (𝔟.sat.mul.aux_sym_10573 d) 𝔟.aux_sym_332 𝔟.aux_sym_92
    (fun s e => (aux_sym_2322 (aux_sym_963 s e)).trans_eq (by rw [d.aux_sym_6370, aux_sym_5305 _ (aux_ne_zero_lem_515 s)]))
    fun e => by have := h.aux_le_lem_6012 e; have := d.aux_sym_6370 (Fin e) (𝔟.b e); linarith
  refine ⟨hf, hr, hd, squeeze_zero (fun s => AuxStruct315.aux_le_lem_7355 _ _) (fun s => ?_)
    (by simpa using (ht.const_sub 𝔟.aux_sym_332).const_mul 2)⟩
  have := aux_sym_3844.aux_eq_lem_14465 ((𝔟.aux_sym_10573 d).aux_sym_347 (aux_sym_283 s)) (d.aux_sym_8744 Unit (𝔟.aux_sym_347 (aux_sym_283 s)))
  have : aux_sym_3844.aux_sym_6360 (⨆ e, (d.aux_sym_8744 (Fin e) (𝔟.b e)).map (aux_sym_8762 (aux_sym_283 s) e)) ≤
      aux_sym_3844.aux_sym_6360 ((𝔟.aux_sym_10573 d).aux_sym_347 (aux_sym_283 s) ⊓ d.aux_sym_8744 Unit (𝔟.aux_sym_347 (aux_sym_283 s))) :=
    aux_sym_2322 (le_inf (iSup_mono fun e => AuxStruct26.Sub.aux_lem_91 _ (hle e)) (iSup_le (aux_sym_963 s)))
  have hr' : (𝔟.aux_sym_10573 d).aux_sym_332 = 𝔟.aux_sym_332 := hr
  have := (𝔟.aux_sym_10573 d).aux_sym_5305 (aux_ne_zero_lem_515 s)
  have := d.aux_sym_6370 Unit (𝔟.aux_sym_347 (aux_sym_283 s))
  simp only [AuxStruct315.aux_decl_247, aux_sym_3844.aux_eq_lem_4150]
  rw [𝔟.aux_sym_5305 (aux_ne_zero_lem_515 s)] at *
  linarith
end AuxNs4727
end aux_sym_10033
end aux_sym_4249
