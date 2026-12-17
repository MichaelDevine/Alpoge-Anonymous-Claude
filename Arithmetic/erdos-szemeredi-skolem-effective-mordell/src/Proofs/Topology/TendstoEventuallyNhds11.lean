module

public import Proofs.Measure.MeasureFilterExp
public import Proofs.Measure.MeasurableMeasureSubgroup

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

theorem aux_sym_360.AuxNs149.tendsto_nhds_lem_22 {R : AuxNs6363} {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.tendsto_filter_lem_8.1

theorem aux_sym_360.AuxNs149.eventually_filter_lt_lem {R : AuxNs6363} {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

theorem tendsto_filter_lem_11 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.aux_sym_9372).mono_left R.hU

theorem eventually_filter_le_lem_83 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendsto_filter_lem_11.eventually_ge_atTop 1).and (R.tendsto_filter_lem_9.eventually_ge_atTop 1)

theorem tendsto_nhds_of_log_lem_2 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.tendsto_nhds_lem_22.mul hf).congr' ?_
  filter_upwards [h.eventually_filter_lt_lem, S.eventually_filter_le_lem_83] with i hu ⟨h₁, h₂⟩
  field_simp

theorem tendsto_nhds_lem_170 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.tendsto_nhds_lem_22 hd.ne').congr' ?_
  filter_upwards [h.eventually_filter_lt_lem, S.eventually_filter_le_lem_83] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem aux_sym_96.tendsto_nhds_lem_240 {x : S.X} {y} (h : S.aux_sym_96 y x.1) :
    Tendsto (fun i => aux_sym_10020.aux_sym_2804 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (aux_sym_2804 x)) := (aux_sym_96.tendsto_nhds_lem_254 h).1

theorem aux_sym_96.tendsto_nhds_lem_155 {x z : S.X} {y y'} (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := aux_sym_96.tendsto_nhds_lem_268 h h'

theorem eq_of_nnreal_lem_100 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.aux_decl_379 a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.aux_sym_96 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, aux_sym_10033.AuxNs2652 (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.eq_of_nnreal_lem_419 (a := c) (x := x) (AuxNs1071.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this

theorem mem_of_nnreal_lem_7 (a : ℝ≥0) (x : S.X) : S.aux_decl_133 a x ∈ S.aux_decl_379 (2 * a) := S.mem_of_nnreal_lem_6 a x.1 x.2

namespace AuxNs3926.AuxNs263
variable {v : S.AuxNs3926} (h : v.AuxNs263)
include h

theorem aux_eq_zero_lem_461 (p : v.B) : v.aux_sym_5047 0 p = 0 := by
  simpa [AuxNs4291.zero_smul'] using h.aux_sym_1544 0 0 p

theorem dist_le_lem_307 (x y : S.X) (p q : v.B) :
    v.aux_sym_5047 x p - v.aux_sym_5047 y q ≤ dist x y * dist p (v.ν 0) + aux_sym_2804 y * dist p q := by
  have h₁ := h.aux_sym_2541 x y p (v.ν 0)
  have h₂ := h.aux_sym_2541 y 0 p q
  rw [h.aux_sym_5405, h.aux_sym_5405] at h₁
  rw [h.aux_eq_zero_lem_461, h.aux_eq_zero_lem_461] at h₂
  rw [aux_sym_2804]
  linarith

theorem tendsto_nhds_of_filter_lem_9 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.aux_sym_5047 (x a) (p a)) l (𝓝 (v.aux_sym_5047 x₀ p₀)) := by
  have aux_sym_3501 := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (aux_sym_3501.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (aux_sym_2804 x₀))
  have low := (aux_sym_3501.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.aux_sym_5047 x₀ p₀))
    (by simpa using up.const_add (v.aux_sym_5047 x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.dist_le_lem_307 x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), aux_sym_2804] at this
    linarith
  · linarith [h.dist_le_lem_307 (x a) x₀ (p a) p₀]

theorem continuous_lem_66 : Continuous v.ν :=
  (LipschitzWith.mk_one h.dist_fld_9).continuous

theorem tendsto_nhds_of_nnreal_lem (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.aux_sym_5047 (S.aux_decl_133 a y) (v.ν (ξ • S.aux_decl_133 a z))) atTop (𝓝 (v.aux_sym_5047 y (v.ν (ξ • z)))) :=
  h.tendsto_nhds_of_filter_lem_9 (S.aux_sym_5583 y) ((h.continuous_lem_66.tendsto _).comp
    ((AuxNs4291.continuous_nnreal_lem.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.aux_sym_5583 z))))
end AuxNs3926.AuxNs263
end AuxStruct10

end aux_sym_4249.AuxNs1028
