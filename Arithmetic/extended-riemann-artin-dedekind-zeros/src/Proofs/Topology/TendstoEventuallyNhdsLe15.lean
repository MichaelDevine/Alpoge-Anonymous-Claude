module

public import Proofs.Topology.FilterNormLogLe
public import Proofs.Topology.TendstoEventuallyNhdsNonempty3
public import Proofs.Measure.MeasurableMeasureIntegrable135

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5271

section aux_sym_8607
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : aux_sym_340 A} (n : ℕ) {h : ℝ}

theorem log_le_lem_215 (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (auxDef_1273 (1 + h) c n).aux_sym_9299 F - (1 + h + 7 * c.aux_sym_6549) * Real.log (n + 1) -
      n * (aux_sym_352 (1 + h) (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F ≤
    (aux_sym_352 1 ((prodDef_48 c n 1 h).up (-(prodDef_48 c n 1 h).aux_sym_5421 F)) (aux_sym_340.aux_decl_189 A)).aux_sym_9299 F := by
  have h1 := log_card_le_lem_59 F c n zero_le_one hh hc le_rfl
  have h2 := log_card_le_lem_15 F c n zero_le_one hh hc
  rw [aux_eq_lem_15747, auxDef_1273]
  linarith

theorem log_le_lem_486 (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (aux_sym_352 1 ((prodDef_48 c n 1 h).up (-(prodDef_48 c n 1 h).aux_sym_5421 F)) (c.aux_sym_226 (h / (1 + h)))).aux_sym_9299 F ≤
      (n + h / (1 + h)) * (aux_sym_352 (1 + h) (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F +
      (aux_sym_352 (1 + h) (aux_sym_340.aux_decl_189 A) (c.aux_sym_226 0)).aux_sym_9299 F / (1 + h) - (auxDef_1273 (1 + h) c n).aux_sym_9299 F +
      (1 + 7 * (1 + h / (1 + h)) * c.aux_sym_6549) * Real.log (n + 1) := by
  have hp : ∃ ω, (aux_sym_340.aux_decl_189 A).T ω ≠ 0 :=
    ⟨Classical.arbitrary A, fun e => by
      have := congrFun e fun _ => Classical.arbitrary A
      simp [aux_sym_340.aux_decl_189] at this
      exact one_ne_zero this⟩
  have h1 := log_card_le_lem_59 F c n zero_le_one hh hc le_rfl
  have h2 := aux_le_lem_5487 F 1 (aux_ne_zero_lem_782 c n (δ := 1) (h := h) hc hp 1) hp
    (aux_ne_zero_lem_782 c n hc hp 0)
  have h3 := log_card_le_lem_75 F c n one_pos hh hc le_rfl
  have e : 1 / (1 + h) = 1 - h / (1 + h) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_self (by positivity)]
  have e2 := div_eq_mul_one_div ((aux_sym_352 (1 + h) (aux_sym_340.aux_decl_189 A) (c.aux_sym_226 0)).aux_sym_9299 F) (1 + h)
  rw [e] at h3 e2
  rw [aux_eq_zero_lem_290 F zero_le_one] at h2
  rw [aux_eq_lem_15747, auxDef_1273]
  linarith
end aux_sym_8607

def aux_sym_1684 (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def aux_sym_373 (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (aux_sym_1684 σ b Ξ) / Ξ⌋₊

theorem tendsto_filter_lem_14 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (aux_sym_1684 σ b) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  refine (h.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-b)
    (h.atTop_mul_const (by positivity : 0 < σ ^ 2 / 2)))).congr fun Ξ => ?_
  simp only [aux_sym_1684]; ring

theorem tendsto_nhds_lem_224 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((aux_sym_373 σ b Ξ : ℝ) + 1) / Real.exp (aux_sym_1684 σ b Ξ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun Ξ : ℕ => 1 / (Ξ : ℝ) + 1 / Real.exp (aux_sym_1684 σ b Ξ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add
      (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp (tendsto_filter_lem_14 hσ b)))
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h0
  have hq := Real.exp_pos (aux_sym_1684 σ b Ξ)
  rw [add_div]
  refine add_le_add ((div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ Real.exp (aux_sym_1684 σ b Ξ) / Ξ)) hq.le).trans_eq ?_) le_rfl
  rw [div_right_comm, div_self hq.ne']

theorem log_le_lem_822 (σ b : ℝ) {Ξ : ℕ} (h_step_53136 : 0 < Ξ) :
    aux_sym_1684 σ b Ξ - Real.log Ξ ≤ Real.log (aux_sym_373 σ b Ξ + 1) := by
  have h_step_13106 : (0 : ℝ) < Ξ := Nat.cast_pos.2 h_step_53136
  rw [← Real.log_exp (aux_sym_1684 σ b Ξ), ← Real.log_div (Real.exp_pos _).ne' h_step_13106.ne']
  exact Real.log_le_log (div_pos (Real.exp_pos _) h_step_13106) (Nat.lt_floor_add_one _).le

variable {F : Flat} {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} {b ε : ℝ}

abbrev finsetDef_321 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) (ε : ℝ) (Ξ j : ℕ) : aux_sym_340 (aux_sym_8238 I j) :=
  (aux_sym_10296 I j x).aux_sym_226 ((1 + ε) * Ξ)

theorem aux_eq_lem_5085 (Ξ j : ℕ) :
    aux_decl_769 F I x b ε Ξ j = (prodDef_48 (finsetDef_321 I x ε Ξ j) (aux_sym_373 (aux_sym_9948 I x) b Ξ) 1 ε).up
      (-(prodDef_48 (finsetDef_321 I x ε Ξ j) (aux_sym_373 (aux_sym_9948 I x) b Ξ) 1 ε).aux_sym_5421 F) := by
  rw [aux_decl_769, finsetDef_321, mul_comm (1 + ε)]; rfl

theorem tendsto_nhds_lem_33 (hε : 0 ≤ ε) (Ξ : ℕ) :
    Tendsto (fun j => (finsetDef_321 I x ε Ξ j).aux_sym_6549) aux_sym_265 (𝓝 0) :=
  (tendsto_nhds_of_finset_lem_4 I x (mul_nonneg (by linarith) (Nat.cast_nonneg Ξ))).mono_left
    Nat.hyperfilter_le_atTop

variable (hF : F.AuxNs5223) (hx : x.AuxNs392) (hσ : 0 < aux_sym_9948 I x) (aux_sym_6589 : TendstoNhdsExpStruct F I x) (hε : 0 < ε)
include hF hx hσ aux_sym_6589 hε

theorem eventually_filter_le_lem_114 {ϑ : ℝ} (h0 : 0 < ϑ) (aux_sym_4395 : ϑ < 1 - auxDef_1027 (aux_sym_9948 I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ),
      (1 + ε) * (Real.log (aux_sym_373 (aux_sym_9948 I x) b Ξ + 1) +
        aux_sym_373 (aux_sym_9948 I x) b Ξ * (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2) + Real.log ϑ) ≤
        (auxDef_1273 (1 + ε) (finsetDef_321 I x ε Ξ j) (aux_sym_373 (aux_sym_9948 I x) b Ξ)).aux_sym_9299 F := by
  have hl : 0 < 1 + ε := by linarith
  have hd := tendsto_nhds_lem_224 hσ b
  filter_upwards [((tendsto_nhds_lem_217 _ b).sub hd).eventually_const_lt (by rwa [sub_zero]),
    hd.eventually_le_const one_pos] with Ξ h1 h2
  simp only [aux_sym_1684] at h1 h2
  set ν := aux_sym_373 (aux_sym_9948 I x) b Ξ
  set P := Real.exp (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2)
  have hQ : Real.exp (-(Ξ * b)) * P = Real.exp (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2 - Ξ * b) := by
    rw [← Real.exp_add]; ring_nf
  have h_step_17208 := Real.exp_pos (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2 - Ξ * b)
  have h_step_12390 : (0 : ℝ) ≤ (ν + 1) / Real.exp (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2 - Ξ * b) := by positivity
  obtain ⟨N, hN, hex⟩ := aux_lem_4453 F aux_sym_265 (eventually_filter_nonempty_of_finset_lem I) hl (tendsto_nhds_lem_33 hε.le Ξ)
    (tendsto_nhds_lem_292 hF hx aux_sym_6589 hl (Nat.cast_nonneg Ξ))
    (tendsto_nhds_lem_158 hF hx aux_sym_6589 hl (Nat.cast_nonneg Ξ) (-(Ξ * b))) ν
  have hle := aux_le_lem_2227 (by linarith) (Real.exp_pos _) (Real.exp_pos _)
    (by rw [hQ]; rwa [div_le_one h_step_17208] at h2) hex
  rw [hQ] at hle
  have hpos : 0 < ((ν : ℝ) + 1) * P ^ ν := by positivity
  filter_upwards [hN.eventually_const_lt ((mul_lt_mul_of_pos_left h1 hpos).trans_le hle)] with j hj
  have h_step_41881 := (mul_pos hpos h0).trans hj
  have hT : (auxDef_1273 (1 + ε) (finsetDef_321 I x ε Ξ j) ν).T ≠ 0 := by
    intro e
    simp [aux_sym_10314.ex, e] at h_step_41881
  rw [aux_eq_lem_10596 F hT] at hj
  have := (Real.log_lt_iff_lt_exp (mul_pos hpos h0)).2 hj
  rw [Real.log_mul hpos.ne' h0.ne', Real.log_mul (Nat.cast_add_one_ne_zero ν)
    (pow_ne_zero _ (Real.exp_pos _).ne'), Real.log_pow, Real.log_exp] at this
  exact ((lt_div_iff₀' hl).1 this).le

theorem eventually_filter_le_of_log_lem {ϑ m : ℝ} (h0 : 0 < ϑ) (aux_sym_4395 : ϑ < 1 - auxDef_1027 (aux_sym_9948 I x) b)
    (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ),
      m ≤ (aux_sym_352 1 (aux_decl_769 F I x b ε Ξ j) (aux_sym_340.aux_decl_189 _)).aux_sym_9299 F := by
  filter_upwards [eventually_filter_le_lem_114 hF hx hσ aux_sym_6589 hε h0 aux_sym_4395] with Ξ h_step_53136
  set ν := aux_sym_373 (aux_sym_9948 I x) b Ξ
  have hr := tendsto_nhds_lem_245 hF hx aux_sym_6589 (by linarith : 0 < 1 + ε) (Nat.cast_nonneg Ξ)
  have hg := ((tendsto_const_nhds (x := (1 + ε) * Real.log ϑ)).sub
    (((tendsto_nhds_lem_33 (I := I) (x := x) hε.le Ξ).const_mul 7).mul_const (Real.log (ν + 1)))).add
    (((tendsto_const_nhds (x := (1 + ε) * (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2))).sub hr).const_mul (ν : ℝ))
  simp only [mul_zero, zero_mul, sub_zero, sub_self, add_zero] at hg
  filter_upwards [hg.eventually_const_lt hm, h_step_53136, eventually_filter_nonempty_of_finset_lem I] with j h1 h2 h3
  have := log_le_lem_215 F ν (c := finsetDef_321 I x ε Ξ j) hε.le (aux_ne_zero_lem_467 x)
  rw [← aux_eq_lem_5085 Ξ j] at this
  linarith

theorem eventually_filter_le_lem_57 : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ),
    (aux_sym_352 1 (aux_decl_769 F I x b ε Ξ j) ((aux_sym_10296 I j x).aux_sym_226 (ε * Ξ))).aux_sym_9299 F ≤
      ε * Ξ * b + ε * Real.log Ξ + C := by
  have ht := aux_lt_lem_428 hσ b
  obtain ⟨ϑ, h0, aux_sym_4395⟩ : ∃ ϑ, 0 < ϑ ∧ ϑ < 1 - auxDef_1027 (aux_sym_9948 I x) b :=
    ⟨(1 - auxDef_1027 (aux_sym_9948 I x) b) / 2, by linarith, by linarith⟩
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [eventually_filter_le_lem_114 hF hx hσ aux_sym_6589 hε h0 aux_sym_4395, eventually_gt_atTop 0] with Ξ h_step_53136 h_step_55859
  have aux_sym_5417 := log_le_lem_822 (aux_sym_9948 I x) b h_step_55859
  rw [aux_sym_1684] at aux_sym_5417
  have hε' := mul_le_mul_of_nonneg_left aux_sym_5417 hε.le
  set ν := aux_sym_373 (aux_sym_9948 I x) b Ξ
  have hl : 0 < 1 + ε := by linarith
  have h := (((tendsto_nhds_lem_245 hF hx aux_sym_6589 hl (Nat.cast_nonneg Ξ)).const_mul (ν + ε / (1 + ε))).add
    ((tendsto_nhds_lem_245 hF hx aux_sym_6589 hl le_rfl).div_const (1 + ε))).add
    (((tendsto_nhds_lem_33 (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).mul_const
      (Real.log (ν + 1)))
  simp at h
  have hK : ε / (1 + ε) * (1 + ε) * (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2) =
      ε * (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2) := by
    rw [div_mul_cancel₀ ε hl.ne']
  filter_upwards [h.eventually_lt_const (u := ε * Ξ * b + ε * Real.log Ξ +
    (1 - (1 + ε) * Real.log ϑ) + (1 + ε) * (Real.log (ν + 1) + ν * (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2) +
    Real.log ϑ) - Real.log (ν + 1)) (by linarith), h_step_53136, eventually_filter_nonempty_of_finset_lem I] with j h1 h2 h3
  have hk := log_le_lem_486 F ν (c := finsetDef_321 I x ε Ξ j) hε.le (aux_ne_zero_lem_467 x)
  have e : (finsetDef_321 I x ε Ξ j).aux_sym_226 (ε / (1 + ε)) = (aux_sym_10296 I j x).aux_sym_226 (ε * Ξ) := by
    rw [aux_eq_lem_7332]; congr 1; field_simp
  rw [← aux_eq_lem_5085 Ξ j, e, aux_eq_lem_7332, zero_mul] at hk
  linarith

end aux_sym_4249.AuxNs65.AuxNs5271
