module
public import Proofs.Measure.MeasureIntegrableIntegralLe69
public import Proofs.Measure.MeasureIntegrableIntegralEq46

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
  obtain ⟨b, hb, hba⟩ := aux_sym_6440.aux_lt_lem_44 hx a
  refine ⟨a - b, sub_pos.2 hb, fun s hs => le_antisymm ?_ (x.anti hs.2)⟩
  rw [← hba]
  exact x.anti (by linarith [hs.1])

private theorem aux_le_lem_7574 {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (h (ε / (|C| + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self C]

omit [Field K] in
private theorem filter_lem_10 [Infinite K] : (cofinite : Filter (OnePoint K)).NeBot := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ (OnePoint.coe_injective (X := K))
  infer_instance

namespace AuxStruct209

def auxDef_244 (y : M.F) (hy : (Set.range y.step).Finite) : AuxStruct209 M where
  step a := AuxNs4727.const (y.step a)
  fin := (hy.image AuxNs4727.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (AuxNs4727.aux_eq_zero_lem_212 _).1
  anti _ _ h _ := aux_le_lem_1151 fun _ => y.anti h
  left a := (AuxNs4555.aux_eq_lem_13262 hy a).imp fun _ h => h.imp_right fun h s hs => by rw [h s hs]
  low := (aux_sym_6440.nnreal_exists_lem_5 hy).elim fun R hR => ⟨-(R : ℝ), by rw [hR.low _ le_rfl]⟩
  high := (aux_sym_6440.nnreal_exists_lem_5 hy).elim fun R hR => ⟨(R : ℝ) + 1, by rw [hR.high _ (by linarith)]⟩

theorem aux_eq_lem_5908 (y : M.F) (hy) (p : K × K) : (auxDef_244 y hy).aux_sym_347 p = y :=
  aux_sym_6440.ext <| funext fun a => (AuxNs639.aux_sym_1662 _ a).trans (AuxNs4727.aux_eq_lem_3140 _ _)

theorem eq_of_matrix_det_lem_32 (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (auxDef_244 y hy).aux_sym_3864 g hg q = auxDef_11050 fun _ => y :=
  aux_sym_6440.ext <| funext fun a =>
    (AuxNs639.aux_sym_1662 _ a).trans ((AuxNs4727.aux_eq_lem_8431 _ hg q).trans (AuxNs639.aux_sym_1662 (aux_lem_11643 _) a).symm)

variable (c : AuxStruct209 M)

theorem aux_eq_lem_11738 {p : K × K} (hp : p ≠ 0) : aux_sym_2804 (c.aux_sym_347 p) = √(c.auxDef_11120 c) := by
  have h := (aux_lem_31762 (M := M) hp).aux_eq_lem_5173 (c := c) (x := c.aux_sym_347 p) fun a => by
    rw [AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662]
  rw [← one_mul (c.auxDef_11120 c), h, Real.sqrt_sq (aux_sym_6881 _)]

theorem dist_le_lem_235 (z z' : M.F) (s : OnePoint K) :
    aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 s)) - aux_sym_6129 z' (c.aux_sym_347 (aux_sym_283 s)) ≤ √(c.auxDef_11120 c) * dist z z' := by
  rw [aux_sym_876 z, aux_sym_876 z', ← c.aux_eq_lem_11738 (aux_ne_zero_lem_515 s)]
  exact dist_le_lem_5 _ _ _

variable [Infinite K]

theorem tendsto_nhds_lem_132 (y : M.F) (hy) : Tendsto (fun s : OnePoint K => aux_sym_6129 y (c.aux_sym_347 (aux_sym_283 s))) cofinite
    (𝓝 ((auxDef_244 y hy).auxDef_11120 c)) :=
  (AuxStruct209.tendsto_nhds_lem_119 (auxDef_244 y hy) c).congr fun s => by rw [aux_eq_lem_5908]

theorem tendsto_nhds_exists_lem_12 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 r) := by
  have := filter_lem_10 (K := K)
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  have hC : 0 < √(c.auxDef_11120 c) + 1 := by positivity
  obtain ⟨y, -, hy, -, d⟩ := aux_sym_6440.dist_lt_lem z (div_pos (div_pos hε four_pos) hC)
  rw [lt_div_iff₀ hC] at d
  have close : ∀ s, |aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 s)) - aux_sym_6129 y (c.aux_sym_347 (aux_sym_283 s))| < ε / 4 := fun s =>
    (abs_sub_le_iff.2 ⟨c.dist_le_lem_235 z y s, dist_comm z y ▸ c.dist_le_lem_235 y z s⟩).trans_lt
      (by nlinarith [dist_nonneg (x := z) (y := y), Real.sqrt_nonneg (c.auxDef_11120 c)])
  refine ⟨_, image_mem_map ((c.tendsto_nhds_lem_132 y hy).eventually
    (Metric.ball_mem_nhds _ (div_pos hε four_pos))), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hs hs'
  have h₁ := close s
  have h₂ := close s'
  show |aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 s)) - aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 s'))| < ε
  rw [abs_lt] at h₁ h₂ hs hs' ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hs.1, hs.2, hs'.1, hs'.2]

theorem le_of_matrix_det_lem_5 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ aux_sym_6129 (c.aux_sym_3864 g hg q) (auxDef_11050 fun _ => z) := by
  have := filter_lem_10 (K := K)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hC : 0 ≤ (q : ℝ) * √(c.auxDef_11120 c) + aux_sym_2804 (c.aux_sym_3864 g hg q) * √q :=
    add_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (mul_nonneg (aux_sym_6881 _) (Real.sqrt_nonneg _))
  refine aux_le_lem_7574 (C := (q : ℝ) * √(c.auxDef_11120 c) + aux_sym_2804 (c.aux_sym_3864 g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, -, hy, -, d⟩ := aux_sym_6440.dist_lt_lem z hδ
  have e₀ := (of_matrix_det_lem_14 hg q).aux_le_lem_7919 (c := auxDef_244 y hy) (c' := c)
    (x := auxDef_11050 fun _ : Fin q => y) (y := c.aux_sym_3864 g hg q) (fun a => by rw [← eq_of_matrix_det_lem_32 y hy hg q, AuxStruct209.aux_sym_3864, AuxNs639.aux_sym_1662])
    (fun a => by rw [AuxStruct209.aux_sym_3864, AuxNs639.aux_sym_1662])
  rw [aux_sym_876] at e₀
  have e₁ := mul_le_mul_of_nonneg_left
    (le_of_tendsto' (hr.sub (c.tendsto_nhds_lem_132 y hy)) fun s => c.dist_le_lem_235 z y s) hq
  have aux_sym_4684 : dist (auxDef_11050 fun _ : Fin q => y) (auxDef_11050 fun _ => z) = √q * dist z y := by
    rw [← Real.sqrt_sq dist_nonneg, dist_sum_eq_lem_7, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul hq, Real.sqrt_sq dist_nonneg, dist_comm]
  have e₂ := dist_le_lem_5 (c.aux_sym_3864 g hg q) (auxDef_11050 fun _ : Fin q => y) (auxDef_11050 fun _ => z)
  rw [aux_sym_4684] at e₂
  have e₃ := mul_le_mul_of_nonneg_left d.le hC
  nlinarith

end AuxStruct209
end aux_sym_10033
end aux_sym_4249
