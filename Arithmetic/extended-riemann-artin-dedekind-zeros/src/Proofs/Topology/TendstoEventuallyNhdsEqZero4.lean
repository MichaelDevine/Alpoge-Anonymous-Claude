module

public import Proofs.Topology.FilterNormLogLe
public import Proofs.Matrix.MatrixTendstoEventually14
import Proofs.Topology.TendstoEventuallyNhdsLe15

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs5271

variable {F : Flat} {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} {b ε δ : ℝ}

private theorem aux_eq_zero_lem_785 (hF : F.AuxNs5223) (hδ : 0 ≤ δ) (Ξ j : ℕ) :
    ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ).aux_sym_5421 F = 0 := by
  rw [aux_eq_lem_4347 F hF hδ, aux_eq_lem_5085, aux_eq_lem_13804]; ring

private theorem aux_ne_zero_lem_1103 (F : Flat) (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) (b ε δ : ℝ)
    (Ξ j : ℕ) [Nonempty (aux_sym_8238 I j)] {u : aux_sym_340 (aux_sym_8238 I j)} (hu : ∃ ω, u.T ω ≠ 0)
    (s : ℝ) :
    (aux_sym_352 s ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) u).T ≠ 0 :=
  aux_ne_zero_lem_782 ((aux_sym_10296 I j x).aux_sym_226 (Ξ * (1 + ε))) _ (δ := 1) (h := ε) (aux_ne_zero_lem_467 x) hu s

private theorem aux_le_lem_8807 (hF : F.AuxNs5223) (hδ : 0 ≤ δ) (b ε : ℝ) (Ξ : ℕ) {j : ℕ}
    [Nonempty (aux_sym_8238 I j)] (s a : ℝ) :
    (aux_sym_352 s ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) ((aux_sym_10296 I j x).aux_sym_226 a)).aux_sym_9299 F ≤
      (aux_sym_352 s (aux_sym_340.aux_decl_189 _) ((aux_sym_10296 I j x).aux_sym_226 a)).aux_sym_9299 F := by
  have hu : ∃ ω, ((aux_sym_10296 I j x).aux_sym_226 a).T ω ≠ 0 := aux_ne_zero_lem_467 x
  have h := aux_le_lem_5487 F s (aux_ne_zero_lem_1103 F I x b ε δ Ξ j hu s) hu
    (aux_ne_zero_lem_1103 F I x b ε δ Ξ j aux_ne_zero_lem_1013 0)
  rwa [aux_eq_zero_lem_785 hF hδ, add_zero] at h

theorem aux_eq_zero_lem_296 (hF : F.AuxNs5223) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ).aux_sym_5421 F = 0 := aux_eq_zero_lem_785 hF hδ Ξ j

theorem eventually_filter_le_lem_75 (hε : 0 ≤ ε) (Ξ : ℕ) :
    ∀ᶠ j in atTop, (aux_decl_769 F I x b ε Ξ j).aux_sym_6549 ≤ 2 + ε := by
  filter_upwards [(tendsto_nhds_of_finset_lem_4 I x (a := Ξ * (1 + ε)) (by positivity)).eventually_lt_const
    one_pos, eventually_ge_atTop #I] with j hj hI
  have := aux_sym_8238.aux_nonempty_lem hI
  exact (aux_le_lem_9057 _ _ zero_le_one hε).trans (by linarith)

private theorem aux_le_lem_5436 (hF : F.AuxNs5223) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ}
    [Nonempty (aux_sym_8238 I j)] :
    (aux_sym_352 1 (aux_decl_769 F I x b ε Ξ j) (aux_sym_340.aux_decl_189 _)).aux_sym_9299 F ≤
      (aux_sym_352 1 ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) (aux_sym_340.aux_decl_189 _)).aux_sym_9299 F := by
  have hc := aux_le_lem_9230 F (aux_ne_zero_lem_1103 F I x b ε δ Ξ j aux_ne_zero_lem_1013 0) 0 1 1 1
    ⟨hδ.1.le, hδ.2⟩
  have hs := aux_eq_lem_7997 F hF 1 hδ.1.le (aux_decl_769 F I x b ε Ξ j) (aux_sym_340.aux_decl_189 _)
  have h0 := aux_eq_zero_lem_785 (F := F) (I := I) (x := x) (b := b) (ε := ε) hF hδ.1.le Ξ j
  simp only [aux_sym_340.aux_sym_5421, aux_eq_lem_10924, mul_one, mul_zero, zero_add, sub_mul, one_mul,
    sub_add_cancel] at hc hs h0
  nlinarith [hδ.1]

theorem eventually_filter_le_lem_71 (hF : F.AuxNs5223) (hx : AuxNs2717 I x) (hσ : 0 < aux_sym_9948 I x) (aux_sym_6589 : TendstoNhdsExpStruct F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ}
    (hp : p < (1 - auxDef_1027 (aux_sym_9948 I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ),
      p ≤ (aux_sym_352 1 ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) (aux_sym_340.aux_decl_189 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun Ξ => .of_forall fun j => hp0.trans (aux_sym_10314.aux_le_lem_863 _ _ _)
  have hq : 0 < 1 - auxDef_1027 (aux_sym_9948 I x) b := sub_pos.2 (aux_lt_lem_428 hσ b)
  have hl : Real.log p / (1 + ε) < Real.log (1 - auxDef_1027 (aux_sym_9948 I x) b) := by
    rw [div_lt_iff₀ (by linarith), mul_comm, ← Real.log_rpow hq]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, aux_sym_799, aux_sym_4050⟩ := exists_between hl
  rw [div_lt_iff₀ (by linarith)] at aux_sym_799
  filter_upwards [eventually_filter_le_of_log_lem hF hx.1.1 hσ aux_sym_6589 hε (Real.exp_pos t)
    ((Real.lt_log_iff_exp_lt hq).1 aux_sym_4050) (m := Real.log p) (by rw [Real.log_exp]; linarith)]
    with Ξ h_step_53136
  filter_upwards [h_step_53136, eventually_filter_nonempty_of_finset_lem I] with j hj aux_sym_8036
  rw [aux_eq_lem_10596 F (aux_ne_zero_lem_1103 F I x b ε δ Ξ j aux_ne_zero_lem_1013 1), div_one, ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hj.trans (aux_le_lem_5436 hF hδ))

private theorem eventually_filter_le_lem_105 (hF : F.AuxNs5223) (hx : x.AuxNs392) (hσ : 0 < aux_sym_9948 I x) (aux_sym_6589 : TendstoNhdsExpStruct F I x)
    (hε : 0 < ε) (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ),
      (aux_sym_352 δ ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) ((aux_sym_10296 I j x).aux_sym_226 y)).aux_sym_9299 F ≤ m := by
  obtain ⟨C, hC⟩ := eventually_filter_le_lem_57 (b := b) hF hx hσ aux_sym_6589 hε
  set η := (m - y * b) / 2 with hη
  have h_step_25833 : 0 < η := by linarith
  have hg :
      Tendsto (fun Ξ : ℕ => y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) atTop (𝓝 0) :=
    by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h1.add (tendsto_inv_atTop_nhds_zero_nat.const_mul (C / ε))).const_mul y
  have aux_sym_8976 := (tendsto_nhds_lem_245 (I := I) hF hx aux_sym_6589 hδ le_rfl).eventually
    (gt_mem_nhds (show δ * ((0 : ℝ) ^ 2 * aux_sym_9948 I x ^ 2 / 2) < η by simpa using h_step_25833))
  filter_upwards [hC, hg.eventually_lt_const h_step_25833, eventually_ge_atTop ⌈y / (δ * ε)⌉₊,
    eventually_gt_atTop 0] with Ξ h_step_53136 h_step_46875 h_step_10480 h_step_55859
  filter_upwards [h_step_53136, aux_sym_8976, eventually_filter_nonempty_of_finset_lem I] with j hj hl aux_sym_8036
  have hD : 0 < δ * (ε * Ξ) := by positivity
  set θ := y / (δ * (ε * Ξ))
  have h_step_37396 : θ ≤ 1 := by
    rw [div_le_one hD, ← mul_assoc]
    exact (div_le_iff₀' (by positivity)).1 (Nat.ceil_le.1 h_step_10480)
  have h_step_54337 : 0 ≤ θ := by positivity
  have hc := aux_le_lem_9230 F (aux_ne_zero_lem_1103 F I x b ε δ Ξ j (aux_ne_zero_lem_467 x) 0) δ δ 0
    (δ * (ε * Ξ)) ⟨h_step_54337, h_step_37396⟩
  rw [show (1 - θ) * δ + θ * δ = δ by ring, show (1 - θ) * 0 + θ * (δ * (ε * Ξ)) = y by
    rw [mul_zero, zero_add]; exact div_mul_cancel₀ y hD.ne'] at hc
  have hs := aux_eq_lem_7997 F hF 1 hδ.le (aux_decl_769 F I x b ε Ξ j) ((aux_sym_10296 I j x).aux_sym_226 (ε * Ξ))
  rw [mul_one, aux_eq_lem_7332] at hs
  have h0 : _ ≤ η := (aux_le_lem_8807 hF hδ.le b ε Ξ δ 0).trans (by simpa using hl.le)
  have hk : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) =
      y * b + y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹) := by
    simp only [θ]; field_simp; ring
  rw [hs] at hc
  have h2 := mul_nonneg h_step_54337 h_step_25833.le
  calc _ ≤ _ := hc
    _ ≤ (1 - θ) * η + θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 h_step_37396))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hδ.le) h_step_54337)
    _ ≤ m := by rw [hk]; linarith

theorem eventually_filter_le_of_exp_lem (hF : F.AuxNs5223) (hx : AuxNs2717 I x) (hσ : 0 < aux_sym_9948 I x) (aux_sym_6589 : TendstoNhdsExpStruct F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ}
    (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ),
      (aux_sym_352 1 ((aux_decl_769 F I x b ε Ξ j).aux_sym_226 δ) (aux_sym_10296 I j (aux_decl_870 x y))).ex F 1 ≤ p := by
  have hp0 : 0 < p := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, aux_sym_3668⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * aux_sym_9948 I x ^ 2 / (2 * δ) + 1
  have h0 : (1 - (0 : ℝ)) * m + 0 * K < Real.log p := by simpa using aux_sym_3668
  have hf : Continuous fun θ : ℝ => (1 - θ) * m + θ * K := by fun_prop
  obtain ⟨θ, h_step_8129, hθ⟩ := (hf.tendsto 0 |>.eventually (gt_mem_nhds h0) |>.filter_mono
    nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ
  have hS : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 : 0 < S := hδ.1.trans_le hS
  have hSK : S * ((y / S) ^ 2 * aux_sym_9948 I x ^ 2 / 2) < K := by
    rw [show S * ((y / S) ^ 2 * aux_sym_9948 I x ^ 2 / 2) = y ^ 2 * aux_sym_9948 I x ^ 2 / (2 * S) by
      field_simp]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith [hδ.1]) (by linarith)).trans_lt
      (lt_add_one _)
  filter_upwards [eventually_filter_le_lem_105 hF hx.1.1 hσ aux_sym_6589 hε hδ.1 hy0 hm1] with Ξ h_step_53136
  filter_upwards [h_step_53136, (tendsto_nhds_lem_245 hF hx.1.1 aux_sym_6589 hS0 (div_nonneg hy0 hS0.le)).eventually
    (gt_mem_nhds hSK), eventually_filter_nonempty_of_finset_lem I] with j hj hK aux_sym_8036
  rw [show S * (y / S) = y by field_simp] at hK
  have hc := aux_le_lem_9230 F (aux_ne_zero_lem_1103 F I x b ε δ Ξ j (aux_ne_zero_lem_467 x) 0) δ S y y
    ⟨hθ.1.le, hθ.2⟩
  have h_step_33878 : θ * ((1 - δ) / θ) = 1 - δ := mul_div_cancel₀ _ hθ.1.ne'
  rw [show (1 - θ) * δ + θ * S = 1 by simp only [S]; linear_combination h_step_33878,
    show (1 - θ) * y + θ * y = y by ring] at hc
  have hr : _ ≤ K := (aux_le_lem_8807 hF hδ.1.le b ε Ξ S y).trans hK.le
  refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_9262 (aux_sym_340.aux_sym_7606.aux_sym_169 _) (aux_lem_27322 hx.1.1 hy0).1) one_pos).trans ?_
  rw [aux_eq_lem_10596 F (aux_ne_zero_lem_1103 F I x b ε δ Ξ j (u := (aux_sym_10296 I j x).aux_sym_226 y) (aux_ne_zero_lem_467 x) 1), div_one,
    ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hc.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hj (sub_nonneg.2 hθ.2))
    (mul_le_mul_of_nonneg_left hr hθ.1.le)).trans h_step_8129.le))

end aux_sym_4249.AuxNs65
