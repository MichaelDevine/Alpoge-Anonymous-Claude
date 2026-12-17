module

public import Proofs.Topology.FilterDistLogLe2
public import Proofs.Topology.TendstoEventuallyNhdsNonempty2
public import Proofs.Measure.MeasurableMeasureIntegrable38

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
  have h2 := log_card_le_lem_15 F c n zero_le_one hh hc
  have h3 := log_card_le_lem_59 F c n zero_le_one hh hc le_rfl
  rw [aux_eq_lem_15747, auxDef_1273]
  linarith

theorem log_le_lem_486 (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (aux_sym_352 1 ((prodDef_48 c n 1 h).up (-(prodDef_48 c n 1 h).aux_sym_5421 F)) (c.aux_sym_226 (h / (1 + h)))).aux_sym_9299 F ≤
      (n + h / (1 + h)) * (aux_sym_352 (1 + h) (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F +
      (aux_sym_352 (1 + h) (aux_sym_340.aux_decl_189 A) (c.aux_sym_226 0)).aux_sym_9299 F / (1 + h) - (auxDef_1273 (1 + h) c n).aux_sym_9299 F +
      (1 + 7 * (1 + h / (1 + h)) * c.aux_sym_6549) * Real.log (n + 1) := by
  have h1 := aux_le_lem_5487 F 1 (aux_ne_zero_lem_782 c n hc aux_ne_zero_lem_1013 1 (δ := 1) (h := h)) aux_ne_zero_lem_1013
    (aux_ne_zero_lem_782 c n hc aux_ne_zero_lem_1013 0)
  have h3 := log_card_le_lem_59 F c n zero_le_one hh hc le_rfl
  have h4 := log_card_le_lem_75 F c n one_pos hh hc le_rfl
  rw [aux_eq_zero_lem_290 F zero_le_one] at h1
  rw [aux_eq_lem_15747, auxDef_1273]
  have hl : 1 + h ≠ 0 := by positivity
  set P := (aux_sym_352 (1 + h) (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F
  set P₀ := (aux_sym_352 (1 + h) (aux_sym_340.aux_decl_189 A) (c.aux_sym_226 0)).aux_sym_9299 F
  set Λ := Real.log (Fintype.card A)
  set ν := Real.log (n + 1)
  have collect : h / (1 + h) * ((n + 1) * (P + (1 + h) * Λ) + 7 * c.aux_sym_6549 * ν) +
      1 / (1 + h) * (n * (P + (1 + h) * Λ) + (P₀ + (1 + h) * Λ)) =
      (n + h / (1 + h)) * P + P₀ / (1 + h) + (1 + h) * (n + 1) * Λ + 7 * (h / (1 + h)) * c.aux_sym_6549 * ν := by
    field_simp
    ring
  linarith
end aux_sym_8607

def aux_sym_1684 (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def aux_sym_373 (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (aux_sym_1684 σ b Ξ) / Ξ⌋₊

theorem tendsto_filter_lem_14 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (aux_sym_1684 σ b) atTop atTop := by
  have h1 : Tendsto (fun Ξ : ℕ => (Ξ : ℝ) * (σ ^ 2 / 2) + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h1).congr fun Ξ => ?_
  rw [aux_sym_1684]
  ring

theorem tendsto_nhds_lem_224 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((aux_sym_373 σ b Ξ : ℝ) + 1) / Real.exp (aux_sym_1684 σ b Ξ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_atTop.comp (tendsto_filter_lem_14 hσ b)).inv_tendsto_atTop
  have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h2
  have h3 : (aux_sym_373 σ b Ξ : ℝ) ≤ Real.exp (aux_sym_1684 σ b Ξ) / Ξ := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  simp only [Pi.inv_apply, Function.comp]
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', inv_mul_eq_div]
  linarith

theorem log_le_lem_822 (σ b : ℝ) {Ξ : ℕ} (h_step_53136 : 0 < Ξ) : aux_sym_1684 σ b Ξ - Real.log Ξ ≤ Real.log (aux_sym_373 σ b Ξ + 1) := by
  have h := Real.log_le_log (by positivity) (Nat.lt_floor_add_one (Real.exp (aux_sym_1684 σ b Ξ) / Ξ)).le
  rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h

variable {F : Flat} {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} {b ε : ℝ}

abbrev finsetDef_321 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) (ε : ℝ) (Ξ j : ℕ) : aux_sym_340 (aux_sym_8238 I j) :=
  (aux_sym_10296 I j x).aux_sym_226 ((1 + ε) * Ξ)

theorem aux_eq_lem_5085 (Ξ j : ℕ) : aux_decl_769 F I x b ε Ξ j = (prodDef_48 (finsetDef_321 I x ε Ξ j) (aux_sym_373 (aux_sym_9948 I x) b Ξ) 1 ε).up
    (-(prodDef_48 (finsetDef_321 I x ε Ξ j) (aux_sym_373 (aux_sym_9948 I x) b Ξ) 1 ε).aux_sym_5421 F) := by
  rw [finsetDef_321, mul_comm]
  rfl

theorem tendsto_nhds_lem_33 (hε : 0 ≤ ε) (Ξ : ℕ) : Tendsto (fun j => (finsetDef_321 I x ε Ξ j).aux_sym_6549) aux_sym_265 (𝓝 0) :=
  (tendsto_nhds_of_finset_lem_4 I x (by positivity)).mono_left Nat.hyperfilter_le_atTop

variable (hF : F.AuxNs5223) (hx : x.AuxNs392) (hσ : 0 < aux_sym_9948 I x) (aux_sym_6589 : TendstoNhdsExpStruct F I x) (hε : 0 < ε)
include hF hx hσ aux_sym_6589 hε

theorem eventually_filter_le_lem_114 {ϑ : ℝ} (h0 : 0 < ϑ) (aux_sym_4395 : ϑ < 1 - auxDef_1027 (aux_sym_9948 I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ),
      (1 + ε) * (Real.log (aux_sym_373 (aux_sym_9948 I x) b Ξ + 1) + aux_sym_373 (aux_sym_9948 I x) b Ξ * (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2) + Real.log ϑ) ≤
        (auxDef_1273 (1 + ε) (finsetDef_321 I x ε Ξ j) (aux_sym_373 (aux_sym_9948 I x) b Ξ)).aux_sym_9299 F := by
  have hl : 0 < 1 + ε := by positivity
  have aux_sym_2075 := tendsto_nhds_lem_224 hσ b
  have hlim := (tendsto_nhds_lem_217 (aux_sym_9948 I x) b).sub aux_sym_2075
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt aux_sym_4395, aux_sym_2075.eventually_le_const one_pos] with Ξ h1 h2
  have hT := tendsto_nhds_lem_158 hF hx aux_sym_6589 hl Ξ.cast_nonneg (-(Ξ * b))
  obtain ⟨N, hN, aux_sym_4200⟩ := aux_lem_4453 F aux_sym_265 (eventually_filter_nonempty_of_finset_lem I) hl (tendsto_nhds_lem_33 hε.le Ξ)
    (tendsto_nhds_lem_292 hF hx aux_sym_6589 hl Ξ.cast_nonneg) hT (aux_sym_373 (aux_sym_9948 I x) b Ξ)
  have hQ : Real.exp (-(Ξ * b)) * Real.exp (Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2) = Real.exp (aux_sym_1684 (aux_sym_9948 I x) b Ξ) := by
    rw [← Real.exp_add, aux_sym_1684, neg_add_eq_sub]
  have aux_sym_8976 := aux_le_lem_2227 (ge_of_tendsto' hT fun _ => aux_sym_10314.aux_le_lem_863 F _ _) (Real.exp_pos _) (Real.exp_pos _)
    (by rwa [hQ, ← div_le_one (Real.exp_pos _)]) aux_sym_4200
  rw [hQ] at aux_sym_8976
  have hlt := (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le aux_sym_8976
  filter_upwards [hN.eventually_const_lt hlt] with j hj
  have aux_sym_8036 : (auxDef_1273 (1 + ε) (finsetDef_321 I x ε Ξ j) (aux_sym_373 (aux_sym_9948 I x) b Ξ)).T ≠ 0 := fun h => by
    simp only [aux_sym_10314.ex, h, ite_true] at hj
    exact hj.not_ge (by positivity)
  rw [aux_eq_lem_10596 F aux_sym_8036] at hj
  have aux_sym_5417 := (Real.log_le_iff_le_exp (by positivity)).2 hj.le
  rwa [Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, le_div_iff₀' hl] at aux_sym_5417

theorem eventually_filter_le_of_log_lem {ϑ m : ℝ} (h0 : 0 < ϑ) (aux_sym_4395 : ϑ < 1 - auxDef_1027 (aux_sym_9948 I x) b) (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ), m ≤ (aux_sym_352 1 (aux_decl_769 F I x b ε Ξ j) (aux_sym_340.aux_decl_189 _)).aux_sym_9299 F := by
  filter_upwards [eventually_filter_le_lem_114 hF hx hσ aux_sym_6589 hε h0 aux_sym_4395] with Ξ h_step_53136
  set n := aux_sym_373 (aux_sym_9948 I x) b Ξ
  have hP := tendsto_nhds_lem_245 hF hx aux_sym_6589 (s := 1 + ε) (by positivity) Ξ.cast_nonneg
  set K := Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2
  have hlim := (((((tendsto_nhds_lem_33 (I := I) (x := x) hε.le Ξ).const_mul 7).const_add (1 + ε)).mul_const
    (Real.log (n + 1))).const_sub ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).sub (hP.const_mul (n : ℝ))
  filter_upwards [h_step_53136, eventually_filter_nonempty_of_finset_lem I, hlim.eventually_const_lt (u := m) (by linarith)] with j h1 h2 h3
  have h4 := log_le_lem_215 F n hε.le (c := finsetDef_321 I x ε Ξ j) (aux_ne_zero_lem_467 x)
  rw [aux_eq_lem_5085]
  linarith

theorem eventually_filter_le_lem_57 : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ),
    (aux_sym_352 1 (aux_decl_769 F I x b ε Ξ j) ((aux_sym_10296 I j x).aux_sym_226 (ε * Ξ))).aux_sym_9299 F ≤ ε * Ξ * b + ε * Real.log Ξ + C := by
  have hl : 0 < 1 + ε := by positivity
  obtain ⟨ϑ, h0, aux_sym_4395⟩ := exists_between (sub_pos.2 (aux_lt_lem_428 hσ b))
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [eventually_filter_le_lem_114 hF hx hσ aux_sym_6589 hε h0 aux_sym_4395, eventually_gt_atTop 0] with Ξ h_step_53136 hpos
  have hν := mul_le_mul_of_nonneg_left (log_le_lem_822 (aux_sym_9948 I x) b hpos) hε.le
  rw [aux_sym_1684] at hν
  set n := aux_sym_373 (aux_sym_9948 I x) b Ξ
  have hP := tendsto_nhds_lem_245 hF hx aux_sym_6589 hl Ξ.cast_nonneg
  set K := Ξ ^ 2 * aux_sym_9948 I x ^ 2 / 2
  have hP₀ := tendsto_nhds_lem_245 hF hx aux_sym_6589 hl le_rfl
  have hlim := (((hP.const_mul (n + ε / (1 + ε))).add (hP₀.div_const (1 + ε))).sub_const
    ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).add
    ((((tendsto_nhds_lem_33 (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).const_add 1).mul_const
      (Real.log (n + 1)))
  have hK : (n + ε / (1 + ε)) * ((1 + ε) * K) = (1 + ε) * (n * K) + ε * K := by field_simp
  filter_upwards [h_step_53136, eventually_filter_nonempty_of_finset_lem I, hlim.eventually_lt_const
    (u := ε * Ξ * b + ε * Real.log Ξ + (1 - (1 + ε) * Real.log ϑ)) (by rw [hK]; simp; linarith)] with j h1 h2 h3
  have h4 := log_le_lem_486 F n hε.le (c := finsetDef_321 I x ε Ξ j) (aux_ne_zero_lem_467 x)
  have h_step_27993 : ε / (1 + ε) * ((1 + ε) * Ξ) = ε * Ξ := by field_simp
  rw [aux_eq_lem_7332, aux_eq_lem_7332, h_step_27993, zero_mul] at h4
  rw [mul_zero] at h3
  rw [aux_eq_lem_5085]
  linarith

end aux_sym_4249.AuxNs65.AuxNs5271
