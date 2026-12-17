module

public import Proofs.Measure.MeasureIntegrableIntegralLe19
public import Proofs.Measure.MeasureIntegrableIntegralEq4

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem AuxNs4555.aux_eq_lem_13262 {L : Type*} [aux_sym_7861 L] {x : aux_sym_6440 L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  have fin : ((val '' Set.range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  obtain ⟨l, hl, aux_sym_3679⟩ := (nhdsLT_basis a).eventually_iff.1
    ((x.tendsto_nhds_lem_297 a).eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  refine ⟨a - l, sub_pos.2 hl, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with rfl | lt
  · rfl
  have e : val (x.step s) = val (x.step a) := by
    by_contra ne
    exact aux_sym_3679 ⟨by simpa using hs.1, lt⟩ ⟨Set.mem_image_of_mem _ (Set.mem_range_self s), ne⟩
  exact (AuxStruct315.aux_eq_lem_1841 (x.anti lt.le) e.le).symm

private theorem aux_le_lem_7574 {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  have lim : Tendsto (fun δ : ℝ => b + C * δ) (𝓝[>] 0) (𝓝 (b + C * 0)) :=
    ((tendsto_id.const_mul C).const_add b).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono h)

namespace AuxStruct209

def auxDef_244 (y : M.F) (hy : (Set.range y.step).Finite) : AuxStruct209 M where
  step a := AuxNs4727.const (y.step a)
  fin := (hy.image AuxNs4727.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (AuxNs4727.aux_eq_zero_lem_212 _).1
  anti _ _ h _ := aux_le_lem_1151 fun _ => y.anti h
  left a := (AuxNs4555.aux_eq_lem_13262 hy a).imp fun _ h => ⟨h.1, fun s hs => congrArg _ (h.2 s hs)⟩
  low := (aux_sym_6440.aux_lem_14077 hy).low.imp fun _ => congrArg _
  high := (aux_sym_6440.aux_lem_14077 hy).high.imp fun _ => congrArg _

theorem aux_eq_lem_5908 (y : M.F) (hy) (p : K × K) : (auxDef_244 y hy).aux_sym_347 p = y :=
  aux_sym_6440.ext (funext fun _ => AuxNs4727.aux_eq_lem_3140 _ p)

theorem eq_of_matrix_det_lem_32 (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (auxDef_244 y hy).aux_sym_3864 g hg q = auxDef_11050 fun _ => y :=
  aux_sym_6440.ext (funext fun _ => AuxNs4727.aux_eq_lem_8431 _ hg q)

variable (c : AuxStruct209 M)

theorem aux_eq_lem_11738 {p : K × K} (hp : p ≠ 0) : aux_sym_2804 (c.aux_sym_347 p) = √(c.auxDef_11120 c) := by
  rw [← one_mul (c.auxDef_11120 c), (aux_lem_31762 hp).aux_eq_lem_5173 (x := c.aux_sym_347 p) fun _ => rfl, Real.sqrt_sq (aux_sym_6881 _)]

theorem dist_le_lem_235 (z z' : M.F) (s : OnePoint K) :
    aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 s)) - aux_sym_6129 z' (c.aux_sym_347 (aux_sym_283 s)) ≤ √(c.auxDef_11120 c) * dist z z' := by
  rw [aux_sym_876 z, aux_sym_876 z', ← c.aux_eq_lem_11738 (aux_ne_zero_lem_515 s)]
  exact dist_le_lem_5 _ z z'

variable [Infinite K]

theorem tendsto_nhds_lem_132 (y : M.F) (hy) : Tendsto (fun s : OnePoint K => aux_sym_6129 y (c.aux_sym_347 (aux_sym_283 s))) cofinite
    (𝓝 ((auxDef_244 y hy).auxDef_11120 c)) := by
  simpa only [aux_eq_lem_5908] using (auxDef_244 y hy).tendsto_nhds_lem_119 c

theorem tendsto_nhds_exists_lem_12 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 r) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  obtain ⟨y, hy, -, aux_sym_3679⟩ := z.aux_lt_lem_152 (ε := ε / 4 / (√(c.auxDef_11120 c) + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at aux_sym_3679
  refine ⟨Metric.ball ((auxDef_244 y hy).auxDef_11120 c) (ε / 2), ?_, fun u hu v aux_sym_6589 =>
    (dist_triangle_right u v _).trans_lt ((add_lt_add hu aux_sym_6589).trans_eq (add_halves ε))⟩
  rw [mem_map]
  filter_upwards [Metric.tendsto_nhds.1 (c.tendsto_nhds_lem_132 y hy) (ε / 4) (by positivity)] with s hs
  have h₁ := c.dist_le_lem_235 z y s
  have h₂ := c.dist_le_lem_235 y z s
  rw [dist_comm] at h₂
  rw [Real.dist_eq, abs_lt] at hs
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [dist_nonneg (x := z) (y := y)]

theorem le_of_matrix_det_lem_5 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ aux_sym_6129 (c.aux_sym_3864 g hg q) (auxDef_11050 fun _ => z) := by
  refine aux_le_lem_7574 (C := q * √(c.auxDef_11120 c) + aux_sym_2804 (c.aux_sym_3864 g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, hy, -, aux_sym_3679⟩ := z.aux_lt_lem_152 hδ
  have h₁ : r - (auxDef_244 y hy).auxDef_11120 c ≤ √(c.auxDef_11120 c) * δ :=
    le_of_tendsto' (hr.sub (c.tendsto_nhds_lem_132 y hy)) fun s =>
      (c.dist_le_lem_235 z y s).trans (mul_le_mul_of_nonneg_left aux_sym_3679.le (Real.sqrt_nonneg _))
  have h₂ := (of_matrix_det_lem_14 hg q).aux_le_lem_7919 (c := auxDef_244 y hy) (c' := c) (x := (auxDef_244 y hy).aux_sym_3864 g hg q)
    (y := c.aux_sym_3864 g hg q) (fun _ => rfl) fun _ => rfl
  rw [eq_of_matrix_det_lem_32, aux_sym_876] at h₂
  have sum : dist (auxDef_11050 fun _ : Fin q => y) (auxDef_11050 fun _ => z) ≤ √q * δ := by
    rw [← Real.sqrt_sq dist_nonneg, dist_sum_eq_lem_7, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg, dist_comm]
    exact mul_le_mul_of_nonneg_left aux_sym_3679.le (Real.sqrt_nonneg _)
  have h₃ := (dist_le_lem_5 (c.aux_sym_3864 g hg q) _ _).trans (mul_le_mul_of_nonneg_left sum (aux_sym_6881 _))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  linarith

end AuxStruct209
end aux_sym_10033
end aux_sym_4249
