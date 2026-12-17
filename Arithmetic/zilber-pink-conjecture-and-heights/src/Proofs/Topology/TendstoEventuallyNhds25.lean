module
public import Proofs.Measure.MeasureFilterExp10
public import Proofs.Measure.MeasurableMeasureSubgroup3

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

theorem aux_sym_360.AuxNs149.tendsto_nhds_lem_22 {R : AuxNs6363} {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) :=
  (AuxNs6363.AuxNs408.tendsto_filter_lem_8 h.2.1).1

theorem aux_sym_360.AuxNs149.eventually_filter_lt_lem {R : AuxNs6363} {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

theorem tendsto_filter_lem_11 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.aux_sym_9372.mono_left R.hU)

theorem eventually_filter_le_lem_83 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendsto_filter_lem_11.eventually_ge_atTop 1).and (R.tendsto_filter_lem_9.eventually_ge_atTop 1)

theorem tendsto_nhds_of_log_lem_2 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine ((aux_sym_360.AuxNs149.tendsto_nhds_lem_22 h).mul hf).congr' ?_
  filter_upwards [aux_sym_360.AuxNs149.eventually_filter_lt_lem h, S.eventually_filter_le_lem_83] with i hu ⟨hl, aux_sym_5952⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendsto_nhds_lem_170 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div (aux_sym_360.AuxNs149.tendsto_nhds_lem_22 h) hd.ne').congr' ?_
  filter_upwards [aux_sym_360.AuxNs149.eventually_filter_lt_lem h, S.eventually_filter_le_lem_83] with i hu ⟨hl, aux_sym_5952⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem aux_sym_96.tendsto_nhds_lem_240 {x : S.X} {y} (h : S.aux_sym_96 y x.1) :
    Tendsto (fun i => aux_sym_10020.aux_sym_2804 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (aux_sym_2804 x)) :=
  (AuxStruct10.aux_sym_96.tendsto_nhds_lem_254 h).1

theorem aux_sym_96.tendsto_nhds_lem_155 {x z : S.X} {y y'} (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) :=
  AuxStruct10.aux_sym_96.tendsto_nhds_lem_268 h h'

theorem eq_of_nnreal_lem_100 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.aux_decl_379 a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.aux_sym_96 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, aux_sym_10033.AuxNs2652 (y i) (c * S.lam i) := by
  obtain ⟨y, hy, hD, hl⟩ := S.eq_of_nnreal_lem_419 hx
  refine ⟨y, hy, hD, fun i => ?_⟩
  have hle : ⌈(a : ℝ) * S.lam i⌉₊ ≤ c * S.lam i := Nat.ceil_le.2 (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _))
  obtain ⟨h₁, h₂, h₃⟩ := hl i
  refine ⟨h₁, top_le_iff.1 (h₂.ge.trans ((y i).anti ?_)),
    le_bot_iff.1 (((y i).anti ?_).trans h₃.le)⟩
  · exact neg_le_neg (by exact_mod_cast hle)
  · exact_mod_cast Nat.add_le_add_right hle 1

theorem mem_of_nnreal_lem_7 (a : ℝ≥0) (x : S.X) : S.aux_decl_133 a x ∈ S.aux_decl_379 (2 * a) :=
  S.mem_of_nnreal_lem_6 a x.1 x.2

namespace AuxNs3926.AuxNs263
variable {v : S.AuxNs3926} (h : v.AuxNs263)
include h

theorem aux_eq_zero_lem_461 (p : v.B) : v.aux_sym_5047 0 p = 0 := by
  have h₀ := h.aux_sym_1544 0 0 p
  rwa [AuxNs4291.zero_smul', NNReal.coe_zero, zero_mul] at h₀

theorem dist_le_lem_307 (x y : S.X) (p q : v.B) :
    v.aux_sym_5047 x p - v.aux_sym_5047 y q ≤ dist x y * dist p (v.ν 0) + aux_sym_2804 y * dist p q := by
  have h₁ := h.aux_sym_2541 x y p (v.ν 0)
  have h₂ := h.aux_sym_2541 y 0 p q
  rw [h.aux_sym_5405, h.aux_sym_5405] at h₁
  rw [aux_eq_zero_lem_461 h, aux_eq_zero_lem_461 h] at h₂
  linarith

theorem tendsto_nhds_of_filter_lem_9 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.aux_sym_5047 (x a) (p a)) l (𝓝 (v.aux_sym_5047 x₀ p₀)) := by
  have hlo : Tendsto (fun a => v.aux_sym_5047 x₀ p₀ -
      (dist x₀ (x a) * dist p₀ (v.ν 0) + aux_sym_2804 (x a) * dist p₀ (p a))) l (𝓝 (v.aux_sym_5047 x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.aux_sym_5047 x₀ p₀)).sub
      ((((tendsto_const_nhds (x := x₀)).dist hx).mul tendsto_const_nhds).add
        ((hx.dist (tendsto_const_nhds (x := (0 : S.X)))).mul ((tendsto_const_nhds (x := p₀)).dist hp)))
  have aux_sym_10764 : Tendsto (fun a => v.aux_sym_5047 x₀ p₀ +
      (dist (x a) x₀ * dist (p a) (v.ν 0) + aux_sym_2804 x₀ * dist (p a) p₀)) l (𝓝 (v.aux_sym_5047 x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.aux_sym_5047 x₀ p₀)).add
      (((hx.dist (tendsto_const_nhds (x := x₀))).mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add
        (tendsto_const_nhds.mul (hp.dist (tendsto_const_nhds (x := p₀)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo aux_sym_10764 (fun a => ?_) (fun a => ?_)
  · have := dist_le_lem_307 h x₀ (x a) p₀ (p a)
    dsimp only
    linarith
  · have := dist_le_lem_307 h (x a) x₀ (p a) p₀
    dsimp only
    linarith

theorem continuous_lem_66 : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact h.dist_fld_9 x y).continuous

theorem tendsto_nhds_of_nnreal_lem (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.aux_sym_5047 (S.aux_decl_133 a y) (v.ν (ξ • S.aux_decl_133 a z))) atTop (𝓝 (v.aux_sym_5047 y (v.ν (ξ • z)))) := by
  have hs : Continuous fun w : S.X => ξ • w :=
    (LipschitzWith.of_dist_le_mul fun a b => (AuxNs4291.dist_eq_of_nnreal_lem ξ a b).le).continuous
  exact tendsto_nhds_of_filter_lem_9 h (S.aux_sym_5583 y)
    (((continuous_lem_66 h).comp hs).tendsto z |>.comp (S.aux_sym_5583 z))
end AuxNs3926.AuxNs263
end AuxStruct10

end aux_sym_4249.AuxNs1028
