module

public import Proofs.Measure.MeasureFilterExp5
import Proofs.Measure.MeasureFilterLog11
import Proofs.Measure.MeasureFilterNnrealLe11
import Proofs.Measure.MeasureDistExpLe2
import Proofs.Measure.MeasureDistLogLe9
import Proofs.Measure.MeasureFilterDistLe24
import Proofs.Measure.MeasureSubgroupZmodEq
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureFilterDistEq10
import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs1257

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

section AuxNs4519

theorem log_card_le_lem_48 {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {L : ℝ}
    (hL : ∀ i, Real.log (Q i) ≤ L) :
    Real.log (Fintype.card (aux_sym_2880 (κ := κ) Q)) ≤ (κ * (m + 1) : ℕ) * L := by
  have hpos : ∀ α : AuxStruct196 κ m, (Q α.2 : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α.2)
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod fun α _ => hpos α]
  calc ∑ α : AuxStruct196 κ m, Real.log (Q α.2) ≤ ∑ _α : AuxStruct196 κ m, L := Finset.sum_le_sum fun α _ => hL α.2
    _ = (κ * (m + 1) : ℕ) * L := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]

theorem aux_le_lem_2518 (sc : AuxStruct286) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 270 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 3 := by
  have h_step_5649 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_step_5649
  clear hT
  set u := sc.T ^ ((1 : ℝ) / 27) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_6167 : u ^ 27 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc 3 = u⁻¹ := by
    unfold aux_sym_7357.aux_decl_302
    rw [hu, ← Real.rpow_neg aux_sym_4786.le]
    norm_num
  have hu2 : 2 ≤ u := by
    by_contra h
    push_neg at h
    have h1 : u ^ 27 < 2 ^ 27 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    have h2 : (2 : ℝ) ^ 27 < 10 ^ 9 := by norm_num
    linarith
  have h_step_27729 : (2 : ℝ) ^ 26 ≤ u ^ 26 := pow_le_pow_left₀ (by norm_num) hu2 26
  have hk : u⁻¹ * u ^ 27 = u ^ 26 := by
    field_simp
  rw [h_step_1806, ← h_step_6167, div_le_iff₀ (by positivity), hk]
  linarith

theorem aux_lem_18172 {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (hQ : AuxNs3837 K Q) :
    AuxNs3837 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hQ i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem log_le_lem_688 {T θ : ℝ} (hT : 100 ≤ T) (h_step_54337 : 0 ≤ θ) (h_step_24697 : θ ≤ 5 * T) :
    0 < 1 / T ^ 2 ∧ 1 / T ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / T ^ 2 ≤ 1 / T ∧ θ * (1 / T ^ 2) ≤ 5 / T ∧
      θ * (20 * T * (1 + Real.log (T / (1 / T ^ 2)))) ≤ 400 * T ^ 3 ∧
      0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ∧ θ * (2000 * (T + 1)) ≤ 20000 * T ^ 2 := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_10464 : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have aux_sym_7858 : T / (1 / T ^ 2) = T ^ 3 := by field_simp
  have h_step_8625 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos aux_sym_4786).trans (by linarith)
  have h_step_31917 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hRs : 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ≤ 80 * T ^ 2 := by
    rw [aux_sym_7858, Real.log_pow]
    push_cast
    nlinarith
  have h_step_22905 : 0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) := by
    rw [aux_sym_7858, Real.log_pow]
    push_cast
    positivity
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) aux_sym_10464,
    one_div_le_one_div_of_le aux_sym_4786 (by nlinarith), ?_, ?_, h_step_22905, ?_⟩
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) aux_sym_4786]
    nlinarith
  · have := mul_le_mul h_step_24697 hRs h_step_22905 (by linarith)
    nlinarith
  · have := mul_le_mul h_step_24697 (show 2000 * (T + 1) ≤ 4000 * T by linarith) (by positivity) (by linarith)
    nlinarith

theorem log_sqrt_le_lem_23 {T G h_step_26274 h_step_3882 : ℝ} (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (h_step_37002 : h_step_26274 ≤ 400 * T ^ 3) (h_step_7646 : 0 ≤ h_step_26274)
    (h_step_44740 : h_step_3882 ≤ 20000 * T ^ 2) :
    100 ≤ G ^ 30 ∧ 1 / G ^ 30 ≤ 1 / T ^ 2 ∧ G ^ 10 ≤ G ^ 30 ∧ h_step_26274 ≤ G ^ 30 ∧ h_step_3882 ≤ G ^ 30 ∧
      G ^ 10 + h_step_26274 + 1 / T ^ 2 ≤ G ^ 30 ∧
      G ^ 10 + h_step_3882 + 10 ^ 4 * (G ^ 10 + h_step_26274 + 1) * Real.log (G ^ 30) ≤ G ^ 30 ∧
      0 < ⌈G ^ 26⌉₊ ∧ (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 ∧
      2 * (G ^ 10 + h_step_26274 + 1 / T ^ 2) / Real.sqrt (⌈G ^ 26⌉₊ : ℝ) ≤ 4 / T ∧
      2 * (G ^ 10 + h_step_26274 + 1 / T ^ 2) / Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) ≤ 4 / T := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_41509 : (0 : ℝ) < G := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have h_step_298 : (100 : ℝ) ≤ G := by linarith
  have aux_sym_9278 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 3
  have h_step_51508 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 2
  have aux_sym_7114 : (10 : ℝ) ^ 6 ≤ G ^ 3 :=
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) h_step_298 3
  have aux_sym_7803 : (10 : ℝ) ^ 4 ≤ G ^ 2 :=
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ G ^ 2 := pow_le_pow_left₀ (by norm_num) h_step_298 2
  have h_step_46964 : 10 ^ 6 * G ^ 3 ≤ G ^ 10 :=
    calc 10 ^ 6 * G ^ 3 ≤ G ^ 7 * G ^ 3 :=
          mul_le_mul_of_nonneg_right (aux_sym_7114.trans (pow_le_pow_right₀ aux_sym_4939 (by norm_num))) (by positivity)
      _ = G ^ 10 := by ring
  have h_step_23432 : G ^ 10 ≤ G ^ 30 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_44116 : G ^ 15 ≤ G ^ 30 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have hδ : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h_step_16104 : G ^ 10 + h_step_26274 + 1 / T ^ 2 ≤ 2 * G ^ 10 := by nlinarith
  have h_step_6614 : 2 * G ^ 10 ≤ G ^ 30 :=
    calc 2 * G ^ 10 ≤ G ^ 20 * G ^ 10 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_298 20))
            (by positivity)
      _ = G ^ 30 := by ring
  have h_step_7217 : h_step_3882 ≤ G ^ 10 := by
    have : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    nlinarith
  have h_step_39578 : Real.log (G ^ 30) ≤ 30 * G := by
    rw [Real.log_pow]; push_cast
    nlinarith [Real.log_le_sub_one_of_pos h_step_41509]
  have h_step_3328 : 0 ≤ Real.log (G ^ 30) := Real.log_nonneg (one_le_pow₀ aux_sym_4939)
  have h_step_53770 : G ^ 10 + h_step_3882 + 10 ^ 4 * (G ^ 10 + h_step_26274 + 1) * Real.log (G ^ 30) ≤ G ^ 30 := by
    have h1 : G ^ 10 + h_step_26274 + 1 ≤ 2 * G ^ 10 := by nlinarith
    have h2 : 10 ^ 4 * (G ^ 10 + h_step_26274 + 1) * Real.log (G ^ 30) ≤ 10 ^ 4 * (2 * G ^ 10) * (30 * G) :=
      mul_le_mul (by linarith) h_step_39578 h_step_3328 (by positivity)
    have h3 : 10 ^ 4 * (2 * G ^ 10) * (30 * G) ≤ G ^ 14 :=
      calc 10 ^ 4 * (2 * G ^ 10) * (30 * G) = 6 * 10 ^ 5 * (G * G ^ 10) := by ring
        _ ≤ G ^ 3 * (G * G ^ 10) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 14 := by ring
    have h5 : 2 * G ^ 10 ≤ G ^ 14 :=
      calc 2 * G ^ 10 ≤ G ^ 4 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_298 4))
              (by positivity)
        _ = G ^ 14 := by ring
    have aux_sym_10106 : 2 * G ^ 14 ≤ G ^ 15 :=
      calc 2 * G ^ 14 ≤ G * G ^ 14 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 15 := by ring
    linarith
  have h_step_37076 : G ^ 26 ≤ (⌈G ^ 26⌉₊ : ℝ) := Nat.le_ceil _
  have aux_sym_6804 : 0 < ⌈G ^ 26⌉₊ := by
    have : (0 : ℝ) < ⌈G ^ 26⌉₊ := lt_of_lt_of_le (by positivity) h_step_37076
    exact_mod_cast this
  have h_step_44574 : (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ G ^ 26 by positivity)
    have h2 : G ^ 26 + 1 ≤ G ^ 30 :=
      calc G ^ 26 + 1 ≤ G ^ 26 + G ^ 26 := by linarith [one_le_pow₀ (n := 26) aux_sym_4939]
        _ = 2 * G ^ 26 := by ring
        _ ≤ G ^ 4 * G ^ 26 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_298 4))
            (by positivity)
        _ = G ^ 30 := by ring
    linarith
  have h_step_1829 : (G ^ 12) ^ 2 ≤ (⌈G ^ 26⌉₊ : ℝ) * (1 / 32) := by
    have e : G ^ 26 * (1 / 32) = G ^ 2 / 32 * (G ^ 12) ^ 2 := by ring
    have h1 : (G ^ 12) ^ 2 ≤ G ^ 26 * (1 / 32) := by
      rw [e]
      have : (1 : ℝ) ≤ G ^ 2 / 32 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith [pow_pos h_step_41509 12]
    nlinarith
  have h_step_49918 : G ^ 12 ≤ Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) := by
    rw [← Real.sqrt_sq (pow_pos h_step_41509 12).le]; exact Real.sqrt_le_sqrt h_step_1829
  have h_step_50534 : G ^ 12 ≤ Real.sqrt (⌈G ^ 26⌉₊ : ℝ) :=
    h_step_49918.trans (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) ⌈G ^ 26⌉₊]))
  have hq : ∀ q : ℝ, G ^ 12 ≤ q → 2 * (G ^ 10 + h_step_26274 + 1 / T ^ 2) / q ≤ 4 / T := by
    intro q hq
    have aux_sym_2439 : 0 < q := lt_of_lt_of_le (by positivity) hq
    rw [div_le_div_iff₀ aux_sym_2439 aux_sym_4786]
    have h1 : T * G ^ 10 ≤ G ^ 12 :=
      calc T * G ^ 10 ≤ G ^ 2 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = G ^ 12 := by ring
    have h2 : 2 * (G ^ 10 + h_step_26274 + 1 / T ^ 2) * T ≤ 4 * G ^ 12 := by nlinarith
    nlinarith
  exact ⟨by nlinarith, one_div_le_one_div_of_le (by positivity) (h_step_51508.trans (pow_le_pow_right₀ aux_sym_4939 (by norm_num))),
    h_step_23432, by nlinarith, by linarith, h_step_16104.trans h_step_6614, h_step_53770, aux_sym_6804, h_step_44574, hq _ h_step_50534, hq _ h_step_49918⟩

end AuxNs4519

section h_step_8563

variable {K : Type} [Field K] {W : AuxStruct53 K} (c : Core W)

theorem dist_le_of_nnreal_lem_23 {Γ : Type} {X : aux_sym_1797 → Γ} {aux_sym_8534 : aux_sym_788} (hB : aux_sym_8534.Is X) (θ : ℝ≥0) {q : aux_sym_1917 aux_sym_247} (hq : q.AuxNs392)
    (hneg : aux_sym_8534.aux_sym_191 c.W' = c.W'.F q) {a μ μ' ρ σ : W.M.F} (ha : aux_sym_34 X a) {δ₁ e δ δ₂ : ℝ}
    (h1 : dist μ (ρ ⊞₂ θ • σ) ≤ δ₁) (h2 : dist ρ a ≤ e) (h3 : dist σ (W.F q) ≤ δ)
    (h4 : ∀ z : c.W'.M.F, dist μ' (c.aux_decl_62 (aux_decl_921 X z)) ≤ dist μ (c.aux_decl_62 z) + δ₂)
    (y : c.W'.M.F) (hy : AuxNs3134 y) :
    dist μ' (c.aux_decl_62 (aux_sym_23 c.W' θ y)) ≤ 3 * dist a (c.aux_decl_62 y) + (δ₁ + e + θ * δ + δ₂) := by
  have hloc : Loc X := hB.aux_decl_367
  set y' := aux_decl_921 X y with hy'
  have h_step_43676 : aux_sym_34 X y' := AuxNs4126.aux_lem_12094 X y
  have h_step_25995 : c.aux_decl_62 y' = aux_decl_921 X (c.aux_decl_62 y) := aux_sym_9833.aux_eq_lem_14360 c hloc y
  have hda : dist a (c.aux_decl_62 y') ≤ dist a (c.aux_decl_62 y) := by
    have hl := (AuxNs355.aux_lem_19695 ((aux_lem_5172 X).1.aux_sym_571 (aux_lem_5172 X).2)).dist_le_mul a (c.aux_decl_62 y)
    have hpa : aux_decl_921 X a = a := AuxNs4126.aux_eq_lem_10327 ha
    rw [h_step_25995]
    calc dist a (aux_decl_921 X (c.aux_decl_62 y)) = dist (aux_decl_921 X a) (aux_decl_921 X (c.aux_decl_62 y)) := by rw [hpa]
      _ ≤ dist a (c.aux_decl_62 y) := by simpa [aux_decl_921] using hl
  have h_step_17688 : dist y' y ≤ 2 * dist a (c.aux_decl_62 y) := by
    rw [← c.aux_lem_6748.dist_eq]
    have := dist_triangle (c.aux_decl_62 y') a (c.aux_decl_62 y)
    rw [dist_comm (c.aux_decl_62 y') a] at this
    linarith
  have h_step_50155 : aux_sym_23 c.W' θ y' = aux_decl_921 X (y' ⊞₂ θ • c.W'.F q) := by
    rw [aux_eq_lem_11924 hB h_step_43676 θ, hneg]
  have hz : c.aux_decl_62 (y' ⊞₂ θ • c.W'.F q) = c.aux_decl_62 y' ⊞₂ θ • W.F q := by
    rw [c.aux_eq_lem_1073, c.eq_of_nnreal_lem_250]
    congr 2
    exact c.F q hq
  have hμ : dist μ (c.aux_decl_62 (y' ⊞₂ θ • c.W'.F q)) ≤ δ₁ + (e + dist a (c.aux_decl_62 y) + θ * δ) := by
    rw [hz]
    have hb := aux_sym_10020.dist_lem_19 ρ (θ • σ) (c.aux_decl_62 y') (θ • W.F q)
    rw [aux_sym_10020.dist_eq_of_nnreal_lem] at hb
    have hρ := dist_triangle ρ a (c.aux_decl_62 y')
    have hθ := mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg θ)
    linarith [dist_triangle μ (ρ ⊞₂ θ • σ) (c.aux_decl_62 y' ⊞₂ θ • W.F q)]
  have aux_sym_5024 := h4 (y' ⊞₂ θ • c.W'.F q)
  rw [← h_step_50155] at aux_sym_5024
  have hlip : dist (aux_sym_23 c.W' θ y') (aux_sym_23 c.W' θ y) ≤ dist y' y := dist_le_of_nnreal_lem_42 (aux_sym_34.aux_lem_32935 h_step_43676 hloc) hy θ
  rw [← c.aux_lem_6748.dist_eq] at hlip
  have aux_sym_6653 : 0 ≤ dist a (c.aux_decl_62 y) := dist_nonneg
  linarith [dist_triangle μ' (c.aux_decl_62 (aux_sym_23 c.W' θ y')) (c.aux_decl_62 (aux_sym_23 c.W' θ y))]

end h_step_8563

section AuxNs1686

set_option maxHeartbeats 800000 in
theorem dist_le_of_log_nnreal_lem_2 (w : aux_sym_9833.AuxNs1686) (ω : AuxNs26) {Γ : Type} [Fintype Γ] {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X)
    {x : w.A.M.F} (hx : aux_sym_34 X x) {T G : ℝ} (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (hΛ : G ^ 4200 ≤ ω.Λ)
    (hcard : Real.log (Fintype.card Γ) ≤ T ^ 2) {r₀ : w.A.M.F} (hr₀ : IsRat w.d r₀ (G ^ 10) (G ^ 10))
    (h_step_6647 : dist r₀ x ≤ 100 / T) (θ : ℝ≥0) (h_step_24697 : (θ : ℝ) ≤ 5 * T) :
    ω.AuxNs6603 (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, AuxNs3134 y →
      dist (w.A.auxDef_6224 P (aux_sym_23 w.A.toAuxStruct53 θ x)) ((w.core P).aux_decl_62 (aux_sym_23 (w.core P).W' θ y)) ≤
        3 * dist (w.A.auxDef_6224 P x) ((w.core P).aux_decl_62 y) + 270 / T := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_41509 : (0 : ℝ) < G := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have h_step_54337 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hind : aux_sym_1256.Indep X (fun _ : aux_sym_1797 => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [aux_sym_1069.aux_eq_lem_2827 (A := fun ω => (fun _ : aux_sym_1797 => ()) ω = z) (fun _ => Subsingleton.elim _ _),
      mul_one]
    exact aux_sym_1069.aux_eq_lem_4678 (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨aux_sym_8534, h_step_23733, -⟩ := AuxNs2909.aux_lem_17258 hX hind
  have h_step_13645 : ((aux_sym_1917.aux_sym_8411 ⊤ aux_sym_8534.I).move aux_sym_8534.g.1).AuxNs392 := (of_finset_lem_193 aux_sym_8534.I).move aux_sym_8534.g.2
  have h_step_31263 : ∀ {K' : Type} [Field K'] (W : AuxStruct53 K'),
      aux_sym_8534.aux_sym_191 W = W.F ((aux_sym_1917.aux_sym_8411 ⊤ aux_sym_8534.I).move aux_sym_8534.g.1) := by
    intro K' _ W
    rw [aux_sym_788.aux_sym_191, finsetDef_215]
    exact aux_eq_lem_8788 aux_sym_8534.g (of_finset_lem_193 aux_sym_8534.I)
  have h_step_26491 : aux_sym_23 w.A.toAuxStruct53 θ x =
      aux_decl_921 X (x ⊞₂ θ • w.A.toAuxStruct53.F ((aux_sym_1917.aux_sym_8411 ⊤ aux_sym_8534.I).move aux_sym_8534.g.1)) := by
    rw [aux_eq_lem_11924 h_step_23733 hx θ, h_step_31263]
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) ≤ T := by
    have h2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) ^ 2 ≤ T ^ 2 := by
      rw [aux_eq_lem_12804 hX.1, AuxNs2909.H hX]; exact hcard
    nlinarith [aux_sym_6881 (aux_sym_9505 w.A.toAuxStruct53 X)]
  have hnN : aux_sym_2804 (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) = aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) := by
    have ho : aux_sym_8534.top w.A.toAuxStruct53 ⊞₂ aux_sym_8534.aux_sym_191 w.A.toAuxStruct53 = 0 := aux_sym_788.aux_sym_2786 (W := w.A.toAuxStruct53) aux_sym_8534
    have e := dist_eq_lem_127 (aux_sym_8534.top w.A.toAuxStruct53) (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53)
    rw [ho] at e
    have e2 := dist_eq_lem_127 (0 : w.A.M.F) (aux_sym_8534.top w.A.toAuxStruct53)
    rw [aux_sym_3680] at e2
    rw [← e, dist_comm, e2, aux_sym_788.Is.top h_step_23733]
  obtain ⟨aux_sym_6035, hδ1, h_step_50908, h_step_45155, h_step_37002, h_step_22905, h_step_44740⟩ := log_le_lem_688 hT h_step_54337 h_step_24697
  obtain ⟨s, hs, aux_sym_4289, hsP⟩ := dist_log_le_lem_31 w.aux_sym_8186 h_step_13645 (σ := T) (by linarith) aux_sym_6035 (by linarith)
    (by rw [← h_step_31263, hnN]; exact h_step_27243)
  have hθs := IsRat.smul w.aux_sym_8186 hs θ
  obtain ⟨h_step_4953, h_step_42263, h_step_23432, h_step_19685, h_step_8416, h_step_51050, h_step_53770, aux_sym_6804, h_step_44574, aux_sym_1386, aux_sym_5010⟩ :=
    log_sqrt_le_lem_23 hT h_step_41943 h_step_37002 (mul_nonneg h_step_54337 h_step_22905) h_step_44740
  have h_step_7955 : (G ^ 30) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ aux_sym_4939 (by norm_num)).trans hΛ
  have h_step_40421 : (G ^ 30) ^ 140 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ aux_sym_4939 (by norm_num)).trans hΛ
  obtain ⟨u, hu, hud, h_step_25400⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω h_step_4953 h_step_42263 (by linarith) h_step_23432 h_step_19685 h_step_23432 h_step_8416 h_step_7955 hr₀ hθs
  obtain ⟨u', hu', h_step_9717, h_step_15966⟩ := w.dist_log_le_lem_14 ω h_step_4953 h_step_42263 (by linarith) h_step_51050 h_step_53770 hX.1 hu
    aux_sym_6804 h_step_44574 (σ := 1 / 32) (by norm_num) (by norm_num) h_step_40421
  refine AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω h_step_25400 h_step_15966) (by linarith) fun P _ hP => ?_
  obtain ⟨⟨hb1, -⟩, h_step_45126⟩ := hP
  intro y hy
  have hw : dist (aux_sym_23 w.A.toAuxStruct53 θ x) u' ≤ 100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := by
    rw [h_step_26491]
    have hl := (AuxNs355.aux_lem_19695 ((aux_lem_5172 X).1.aux_sym_571 (aux_lem_5172 X).2)).dist_le_mul
      (x ⊞₂ θ • w.A.toAuxStruct53.F ((aux_sym_1917.aux_sym_8411 ⊤ aux_sym_8534.I).move aux_sym_8534.g.1)) u
    have hl' : dist (aux_decl_921 X (x ⊞₂ θ • w.A.toAuxStruct53.F ((aux_sym_1917.aux_sym_8411 ⊤ aux_sym_8534.I).move aux_sym_8534.g.1))) (aux_decl_921 X u) ≤
        dist (x ⊞₂ θ • w.A.toAuxStruct53.F ((aux_sym_1917.aux_sym_8411 ⊤ aux_sym_8534.I).move aux_sym_8534.g.1)) u := by simpa [aux_decl_921] using hl
    have hb := aux_sym_10020.dist_lem_19 x (θ • w.A.toAuxStruct53.F ((aux_sym_1917.aux_sym_8411 ⊤ aux_sym_8534.I).move aux_sym_8534.g.1)) r₀ (θ • s)
    rw [aux_sym_10020.dist_eq_of_nnreal_lem] at hb
    have hs' : dist (w.A.toAuxStruct53.F ((aux_sym_1917.aux_sym_8411 ⊤ aux_sym_8534.I).move aux_sym_8534.g.1)) s ≤ (1 / T ^ 2) := by
      rw [dist_comm]; exact aux_sym_4289
    have h_step_40962 := mul_le_mul_of_nonneg_left hs' h_step_54337
    have t1 := dist_triangle (x ⊞₂ θ • w.A.toAuxStruct53.F ((aux_sym_1917.aux_sym_8411 ⊤ aux_sym_8534.I).move aux_sym_8534.g.1)) (r₀ ⊞₂ θ • s) u
    have t2 := dist_triangle (aux_decl_921 X (x ⊞₂ θ • w.A.toAuxStruct53.F ((aux_sym_1917.aux_sym_8411 ⊤ aux_sym_8534.I).move aux_sym_8534.g.1))) (aux_decl_921 X u) u'
    rw [dist_comm r₀ x] at h_step_6647
    rw [dist_comm (r₀ ⊞₂ θ • s) u, dist_comm (aux_decl_921 X u) u'] at *
    linarith
  have h_step_23599 : dist (w.A.auxDef_6224 P (aux_sym_23 w.A.toAuxStruct53 θ x)) (w.A.auxDef_6224 P u') ≤
      100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := (aux_lem_20003 P _ _).trans hw
  have ha : aux_sym_34 X (w.A.auxDef_6224 P x) := by
    intro g hg
    rw [← aux_eq_lem_8263, hx g hg]
  have h1 : dist (w.A.auxDef_6224 P u) (w.A.auxDef_6224 P r₀ ⊞₂ θ • w.A.auxDef_6224 P s) ≤ (1 / T ^ 2) := by
    rw [← aux_sym_279.eq_of_nnreal_lem_449]; exact hb1
  have h2 : dist (w.A.auxDef_6224 P r₀) (w.A.auxDef_6224 P x) ≤ 100 / T := (aux_lem_20003 P r₀ x).trans h_step_6647
  have hc := dist_le_of_nnreal_lem_23 (w.core P) h_step_23733 θ h_step_13645 (h_step_31263 _) ha h1 h2 (hsP P) h_step_45126 y hy
  have hTi : 0 ≤ 1 / T := by positivity
  have h_step_35602 : 100 / T = 100 * (1 / T) := by ring
  have h_step_46204 : 270 / T = 270 * (1 / T) := by ring
  have h_step_37360 : 4 / T = 4 * (1 / T) := by ring
  have h_step_230 : 5 / T = 5 * (1 / T) := by ring
  linarith [dist_triangle (w.A.auxDef_6224 P (aux_sym_23 w.A.toAuxStruct53 θ x)) (w.A.auxDef_6224 P u')
    ((w.core P).aux_decl_62 (aux_sym_23 (w.core P).W' θ y))]

end AuxNs1686

theorem dist_log_le_lem_4 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : AuxStruct286, aux_sym_6649 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], AuxNs3837 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.AuxNs3805 sc' (Q' i) (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q', AuxNs2909 B →
      sc.ω.AuxNs6603 (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, AuxNs3134 y →
        dist (w.A.auxDef_6224 P ((nnrealDef_97 (κ := κ) ϖ R' K).Y B)) ((w.core P).aux_decl_62 (aux_sym_23 (w.core P).W' (5 * m) y)) ≤
          3 * dist (w.A.auxDef_6224 P ((nnrealDef_221 ϖ R' fun v => nnrealDef_22 (κ := κ) K v).Y B)) ((w.core P).aux_decl_62 y) + aux_sym_7357.aux_decl_302 sc 3 := by
  obtain ⟨c₁, hc₁⟩ := aux_sym_10207.Filter.AuxNs4733.log_nnreal_le_lem_28
  refine ⟨0, c₁ + 4300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS R' hR1 h_step_2433 sc' h_step_42058 hω hT hG hn Q' _ hQ h_step_6634 K B hB
  have h_step_13672 : 270 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 3 := aux_le_lem_2518 sc hE.aux_sym_4140.1
  have hΛ : sc.G ^ (c₁ + 4300) ≤ sc.ω.Λ := hE.fld_1990
  have hΘ := hS.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_22233 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.fld_1062).trans hS.r_le
  have h_step_41210 : ∀ k, k ≤ c₁ + 4300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_step_36657 hk).trans hS.fld_748
  obtain ⟨⟨⟨-, -⟩, -, h_step_27655, h_step_49283, -⟩, -, -, -⟩ := id hE
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_13241 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 4300) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := h_step_13241.trans h_step_49283
  have h_step_10424 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) h_step_27655
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ aux_sym_2565).trans hS.fld_750
    exact mul_le_mul_of_nonneg_right this g.fld_2681.le
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.fld_2681.le; positivity)
  have h_step_3930 : sc'.T ≤ ϖ := by
    rw [hT, hS.exp_fld_16]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have h_step_14753 : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.exp_fld_16]
    have h_step_45916 : 0 ≤ g.β := g.fld_2271.le
    nlinarith
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_7507 : Θ ^ 3 ≤ sc.T := h_step_41210 3 (by omega)
  have h_step_25893 : (m : ℝ) ≤ sc.T := by nlinarith [pow_le_pow_right₀ h_step_36657 (show 1 ≤ 3 by omega)]
  have hx := (hc₁ w sc' g (h_step_42058.mono (by omega)) Θ hΘ (by rw [hT]; exact h_step_41210 c₁ (by omega)) κ m hS.fld_1701
    h_step_22233 hS.fld_2473 ϖ R' h_step_3930 h_step_14753 (by rw [hG]; exact hR1) (by rw [hG]; exact h_step_2433) Q'
    (by rw [hT]; exact aux_lem_18172 (pow_le_pow_right₀ h_step_17974 (by omega)) hQ) (by rw [hT]; exact h_step_6634)
    _ K B hB).1
  clear hc₁
  rw [hG, hT] at hx
  obtain ⟨r₀, hr₀, h_step_6647⟩ := hx
  have hfix := (nnrealDef_221 ϖ R' fun v => nnrealDef_22 (κ := κ) K v).fix B hB
  have hcard : Real.log (Fintype.card (aux_sym_2880 (κ := κ) Q')) ≤ sc.T ^ 2 := by
    refine (log_card_le_lem_48 (κ := κ) (L := sc.T) Q' fun i => (h_step_6634 i).trans ?_).trans ?_
    · exact (half_le_self (by positivity)).trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
    · push_cast
      have hκ : (κ : ℝ) ≤ Θ := hS.fld_2473
      have : (κ : ℝ) * (m + 1) ≤ sc.T := by
        have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
        have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 :=
          calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
            _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
            _ = Θ ^ 3 := by ring
        linarith
      nlinarith
  have h_step_46660 : sc.G ^ 4200 ≤ sc.ω.Λ := (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans hΛ
  have h_step_24697 : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ 5 * sc.T := by push_cast; linarith
  have h_step_20283 := dist_le_of_log_nnreal_lem_2 w sc.ω hB hfix h_step_49552 h_step_41943 h_step_46660 hcard hr₀ h_step_6647 (5 * (m : ℝ≥0)) h_step_24697
  refine AuxNs26.AuxNs6603.mono _ h_step_20283 le_rfl fun P _ hP y hy => ?_
  have h := hP y hy
  have hxi : (nnrealDef_97 (κ := κ) ϖ R' K).Y B =
      aux_sym_23 w.A.toAuxStruct53 (5 * (m : ℝ≥0)) ((nnrealDef_221 ϖ R' fun v => nnrealDef_22 (κ := κ) K v).Y B) := rfl
  rw [hxi]
  linarith

end aux_sym_10207.Filter.AuxNs1257
