module

public import Proofs.Topology.FilterDistLogLe2
public import Proofs.Matrix.MatrixTendstoEventually6
import Proofs.Topology.TendstoEventuallyNhdsLe9

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs5271

variable {F : Flat} {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} {b ε δ : ℝ}

private theorem aux_eq_zero_lem_785 (hF : F.AuxNs5223) (hδ : 0 ≤ δ) (Ξ j : ℕ) : ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ).aux_sym_5421 F = 0 := by
  rw [aux_eq_lem_4347 F hF hδ, aux_eq_lem_5085, aux_eq_lem_13804, add_neg_cancel, mul_zero]

private theorem aux_ne_zero_lem_1103 {Ξ j : ℕ} [Nonempty (aux_sym_8238 I j)] {u : aux_sym_340 (aux_sym_8238 I j)} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (aux_sym_352 s ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) u).T ≠ 0 := by
  have h := aux_ne_zero_lem_782 (finsetDef_321 I x ε Ξ j) (aux_sym_373 (aux_sym_9948 I x) b Ξ) (δ := 1) (h := ε) (aux_ne_zero_lem_467 x) hu s
  rw [aux_eq_lem_5085]
  exact h

private theorem aux_le_lem_8807 (hF : F.AuxNs5223) (hδ : 0 ≤ δ) {Ξ j : ℕ} [Nonempty (aux_sym_8238 I j)] (s a : ℝ) :
    (aux_sym_352 s ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) ((aux_sym_10296 I j x).aux_sym_226 a)).aux_sym_9299 F ≤
      (aux_sym_352 s (aux_sym_340.aux_decl_189 _) ((aux_sym_10296 I j x).aux_sym_226 a)).aux_sym_9299 F := by
  have h := aux_le_lem_5487 F s (τ := (aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) (u := (aux_sym_10296 I j x).aux_sym_226 a)
    (aux_ne_zero_lem_1103 (aux_ne_zero_lem_467 x) s) (aux_ne_zero_lem_467 x) (aux_ne_zero_lem_1103 aux_ne_zero_lem_1013 0)
  rwa [aux_eq_zero_lem_785 hF hδ, add_zero] at h

theorem aux_eq_zero_lem_296 (hF : F.AuxNs5223) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ).aux_sym_5421 F = 0 := aux_eq_zero_lem_785 hF hδ Ξ j

theorem eventually_filter_le_lem_75 (hε : 0 ≤ ε) (Ξ : ℕ) : ∀ᶠ j in atTop, (aux_decl_769 F I x b ε Ξ j).aux_sym_6549 ≤ 2 + ε := by
  filter_upwards [(tendsto_nhds_of_finset_lem_4 I x (a := (1 + ε) * Ξ) (by positivity)).eventually_le_const one_pos,
    eventually_ge_atTop #I] with j h1 h2
  have := aux_sym_8238.aux_nonempty_lem h2
  have h3 := aux_le_lem_9057 (finsetDef_321 I x ε Ξ j) (aux_sym_373 (aux_sym_9948 I x) b Ξ) zero_le_one hε
  rw [aux_eq_lem_5085]
  exact h3.trans (by linarith)

private theorem aux_le_lem_5436 (hF : F.AuxNs5223) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ} [Nonempty (aux_sym_8238 I j)] :
    (aux_sym_352 1 (aux_decl_769 F I x b ε Ξ j) (aux_sym_340.aux_decl_189 _)).aux_sym_9299 F ≤
      (aux_sym_352 1 ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) (aux_sym_340.aux_decl_189 _)).aux_sym_9299 F := by
  have conv := aux_le_lem_9230 F (aux_ne_zero_lem_1103 (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (aux_ne_zero_lem_1013 (A := aux_sym_8238 I j)) 0) 0 1 δ δ ⟨hδ.1.le, hδ.2⟩
  have sc := aux_eq_lem_7997 F hF 1 hδ.1.le (aux_decl_769 F I x b ε Ξ j) (aux_sym_340.aux_decl_189 _)
  have h0 : (aux_sym_352 0 ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) (aux_sym_340.aux_decl_189 _)).aux_sym_9299 F = 0 := aux_eq_zero_lem_785 hF hδ.1.le Ξ j
  simp only [aux_eq_lem_10924, mul_zero, zero_add] at conv sc
  rw [sc, h0, mul_zero, zero_add] at conv
  exact le_of_mul_le_mul_left conv hδ.1

theorem eventually_filter_le_lem_71 (hF : F.AuxNs5223) (hx : AuxNs2717 I x) (hσ : 0 < aux_sym_9948 I x) (aux_sym_6589 : TendstoNhdsExpStruct F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ} (hp : p < (1 - auxDef_1027 (aux_sym_9948 I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ), p ≤ (aux_sym_352 1 ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) (aux_sym_340.aux_decl_189 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun _ => .of_forall fun _ => hp0.trans (aux_sym_10314.aux_le_lem_863 F _ _)
  have hl : 0 < 1 + ε := by positivity
  have hΦ := sub_pos.2 (aux_lt_lem_428 hσ b)
  have aux_sym_5417 : Real.log p / (1 + ε) < Real.log (1 - auxDef_1027 (aux_sym_9948 I x) b) := by
    rw [div_lt_iff₀' hl, ← Real.log_rpow hΦ]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, aux_sym_799, aux_sym_4050⟩ := exists_between aux_sym_5417
  have hm : Real.log p < (1 + ε) * Real.log (Real.exp t) := by rwa [Real.log_exp, ← div_lt_iff₀' hl]
  filter_upwards [eventually_filter_le_of_log_lem hF hx.1.1 hσ aux_sym_6589 hε (Real.exp_pos t) ((Real.lt_log_iff_exp_lt hΦ).1 aux_sym_4050) hm] with Ξ h_step_53136
  filter_upwards [h_step_53136, eventually_filter_nonempty_of_finset_lem I] with j h1 h2
  rw [aux_eq_lem_10596 F (aux_ne_zero_lem_1103 aux_ne_zero_lem_1013 1), div_one, ← Real.log_le_iff_le_exp hp0]
  exact h1.trans (aux_le_lem_5436 hF hδ)

private theorem eventually_filter_le_lem_105 (hF : F.AuxNs5223) (hx : x.AuxNs392) (hσ : 0 < aux_sym_9948 I x) (aux_sym_6589 : TendstoNhdsExpStruct F I x) (hε : 0 < ε)
    (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) : ∀ᶠ Ξ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ),
      (aux_sym_352 δ ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) ((aux_sym_10296 I j x).aux_sym_226 y)).aux_sym_9299 F ≤ m := by
  obtain ⟨C, hC⟩ := eventually_filter_le_lem_57 (b := b) hF hx hσ aux_sym_6589 hε
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have aux_sym_5417 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h_step_44231 := (((aux_sym_5417.add (hinv.const_mul (C / ε))).const_add b).const_mul y).eventually_lt_const
    (u := m) (by simpa using hm)
  have h_step_34892 := (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)).eventually_ge_atTop y
  filter_upwards [hC, h_step_44231, h_step_34892, eventually_gt_atTop 0] with Ξ h1 h2 h3 h4
  have hpos : 0 < δ * ε * Ξ := by positivity
  set θ := y / (δ * ε * Ξ) with hθ
  have h_step_37396 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hpos).2 h3⟩
  have hlim := ((tendsto_nhds_lem_245 hF hx aux_sym_6589 hδ le_rfl).const_mul (1 - θ)).add_const
    (θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)))
  have aux_sym_1515 : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) = y * (b + (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) := by
    rw [hθ]
    field_simp
    ring
  filter_upwards [h1, eventually_filter_nonempty_of_finset_lem I, hlim.eventually_lt_const (u := m) (by simpa [aux_sym_1515] using h2)]
    with j h5 aux_sym_10106 h7
  have conv := aux_le_lem_9230 F (aux_ne_zero_lem_1103 (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (aux_ne_zero_lem_467 (I := I) (j := j) x) 0) δ δ (δ * 0) (δ * (ε * Ξ)) h_step_37396
  have hs : (1 - θ) * δ + θ * δ = δ := by ring
  have ha : (1 - θ) * (δ * 0) + θ * (δ * (ε * Ξ)) = y := by
    rw [hθ]
    field_simp
    ring
  have sc := aux_eq_lem_7997 F hF 1 hδ.le (aux_decl_769 F I x b ε Ξ j) ((aux_sym_10296 I j x).aux_sym_226 (ε * Ξ))
  rw [mul_one, aux_eq_lem_7332] at sc
  rw [hs, ha, sc] at conv
  have low := mul_le_mul_of_nonneg_left
    (aux_le_lem_8807 (I := I) (x := x) (b := b) (ε := ε) (Ξ := Ξ) (j := j) hF hδ.le δ (δ * 0)) (sub_nonneg.2 h_step_37396.2)
  have high := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hδ.le) h_step_37396.1
  linarith

theorem eventually_filter_le_of_exp_lem (hF : F.AuxNs5223) (hx : AuxNs2717 I x) (hσ : 0 < aux_sym_9948 I x) (aux_sym_6589 : TendstoNhdsExpStruct F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ} (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ),
      (aux_sym_352 1 ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) (aux_sym_10296 I j (aux_decl_870 x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, aux_sym_3668⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * aux_sym_9948 I x ^ 2 / 2 / δ + 1 with hK
  have hcont : Tendsto (fun θ : ℝ => (1 - θ) * m + θ * K) (𝓝[>] 0) (𝓝 ((1 - 0) * m + 0 * K)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, h_step_3914, hθ⟩ := ((hcont.eventually_lt_const (u := Real.log p) (by simpa using aux_sym_3668)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ with hS
  have h_step_21803 : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le h_step_21803
  have h_step_54295 := tendsto_nhds_lem_245 hF hx.1.1 aux_sym_6589 hS0 (div_nonneg hy0 hS0.le)
  rw [mul_div_cancel₀ _ hS0.ne'] at h_step_54295
  have hlt : S * ((y / S) ^ 2 * aux_sym_9948 I x ^ 2 / 2) < K := by
    have h1 : S * ((y / S) ^ 2 * aux_sym_9948 I x ^ 2 / 2) = y ^ 2 * aux_sym_9948 I x ^ 2 / 2 / S := by field_simp
    have h2 := div_le_div_of_nonneg_left (a := y ^ 2 * aux_sym_9948 I x ^ 2 / 2) (by positivity) hδ.1 h_step_21803
    linarith
  filter_upwards [eventually_filter_le_lem_105 hF hx.1.1 hσ aux_sym_6589 hε hδ.1 hy0 hm1] with Ξ h_step_53136
  filter_upwards [h_step_53136, eventually_filter_nonempty_of_finset_lem I, h_step_54295.eventually_lt_const hlt] with j h1 h2 h3
  have conv := aux_le_lem_9230 F (aux_ne_zero_lem_1103 (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (aux_ne_zero_lem_467 (I := I) (j := j) x) 0) δ S y y ⟨hθ.1.le, hθ.2⟩
  have hs : (1 - θ) * δ + θ * S = 1 := by
    rw [hS, mul_add, mul_div_cancel₀ _ hθ.1.ne']
    ring
  have ha : (1 - θ) * y + θ * y = y := by ring
  rw [hs, ha] at conv
  have aux_sym_3679 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ.2)
  have aux_sym_3399 := mul_le_mul_of_nonneg_left ((aux_le_lem_8807 (b := b) (ε := ε) (Ξ := Ξ) hF hδ.1.le S y).trans h3.le) hθ.1.le
  refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_9262 (aux_sym_340.aux_sym_7606.aux_sym_169 _) (aux_lem_27322 hx.1.1 hy0).1) one_pos).trans ?_
  rw [aux_eq_lem_10596 F (aux_ne_zero_lem_1103 (by exact aux_ne_zero_lem_467 x) 1), div_one, ← Real.le_log_iff_exp_le hp0]
  linarith

end aux_sym_4249.AuxNs65
