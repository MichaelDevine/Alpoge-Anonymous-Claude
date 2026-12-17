module

public import Proofs.Measure.MeasureZmodPrimeDefs5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_6479
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {G P Q R Y : AuxNs112 a}

theorem nnreal_lt_lem_12 {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h₀ : 0 ≤ r := by exact_mod_cast x.2.trans h₁.le
  lift r to ℚ≥0 using h₀
  exact ⟨r, by exact_mod_cast h₁, by exact_mod_cast h₂⟩

def AuxNs2805 (P R : AuxNs112 a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : AuxNs112 a) (c : ℝ≥0), Le G (c • R) → AuxNs415 P G → θ * aux_sym_1324 P G ≤ σ * aux_sym_1324 R G

theorem AuxNs2805.mono {θ σ θ' σ' : ℝ≥0} (h : AuxNs2805 P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') : AuxNs2805 P R θ' σ' :=
  fun G c hG hP => calc
    (θ' : ℝ) * aux_sym_1324 P G ≤ θ * aux_sym_1324 P G := mul_le_mul_of_nonneg_right hθ hP.aux_le_lem_2133
    _ ≤ σ * aux_sym_1324 R G := h G c hG hP
    _ ≤ σ' * aux_sym_1324 R G := mul_le_mul_of_nonneg_right hσ (aux_sym_7147 hG).symm.aux_le_lem_2133

def aux_sym_305 (P R : AuxNs112 a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : AuxNs112 a, AuxNs3724 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ AuxNs6722 Y Q ∧ AuxNs415 P Q ∧ AuxNs415 R Q

variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1)
include hM

theorem of_nnreal_lem_164 (hR : R.AuxNs5483) (hP : P.AuxNs5483) (h : AuxNs415 P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : AuxNs2805 P R θ σ := fun G c hG hPG => by
  have h_step_50127 := (aux_sym_7147 hG).symm
  have hr := h_step_50127.aux_le_lem_2133
  have h_step_6912 := nnreal_le_lem_36 hM hR hP h hG
  have h_step_35581 := aux_le_lem_3328 (h.smul (θ * 2) 2) (R.aux_sym_9629.smul 2 (θ * ((p : ℝ≥0) + 1)))
    (h.smul (θ * 2) (θ * ((p : ℝ≥0) + 1))) G
  rw [eq_of_nnreal_lem_93 h_step_50127, ← AuxNs112.eq_of_nnreal_lem_3, ← AuxNs112.eq_of_nnreal_lem_3, eq_of_nnreal_lem_455, AuxNs112.eq_of_nnreal_lem_3, mul_comm θ 2,
    ← AuxNs112.eq_of_nnreal_lem_3, eq_of_nnreal_lem_455, aux_eq_lem_5881 (θ • P), aux_eq_lem_11770 hle (of_nnreal_lem_451 hPG _) h_step_50127,
    eq_of_nnreal_lem_153] at h_step_35581
  push_cast at h_step_35581
  have habs : |(2 : ℝ) - θ * (p + 1)| ≤ 2 * σ - 2 + θ * (p - 1) := by
    have h₁' : (θ : ℝ) ≤ σ := h₁
    have h₂' : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have h₃ := mul_le_mul_of_nonneg_right habs hr
  have h₄ := mul_le_mul_of_nonneg_left h_step_6912 θ.2
  change (θ : ℝ) * _ ≤ (θ : ℝ) * _ at h₄
  linarith

theorem le_of_nnreal_lem_143 {ε θ σ t : ℝ≥0} (h : AuxNs415 P R) (hle : Le (θ • P) R) (hd : AuxNs2805 P R θ σ)
    (hY : AuxNs3724 ((ε * θ) • P) (t • R) Y) (hQ : AuxNs6722 Y Q) (hPQ : AuxNs415 P Q) (aux_sym_6679 : AuxNs415 R Q) :
    θ * (aux_sym_1324 Q P - aux_sym_1324 Y P) ≤ σ * (aux_sym_1324 Q R - aux_sym_1324 Y R) := by
  have h_step_28053 : AuxNs415 Y P := hY.aux_sym_258 (of_nnreal_lem_451 P.aux_sym_9629 _) (of_nnreal_lem_451 h.symm _)
  have h_step_16686 : AuxNs415 Y R := hY.aux_sym_258 (of_nnreal_lem_451 h _) (of_nnreal_lem_451 R.aux_sym_9629 _)
  obtain ⟨⟨G, hG⟩, h_step_53018⟩ := hQ.le hM
  have h_step_15831 : AuxNs415 G P := hG.aux_lem_25335 h_step_28053 hPQ.symm
  have h_step_54421 : AuxNs415 G R := hG.aux_lem_25335 h_step_16686 aux_sym_6679.symm
  have h₁ : Le Y ((ε + t) • R) := aux_lem_398 hY (of_nnreal_lem_29 R ε t) (by simpa only [AuxNs112.eq_of_nnreal_lem_3] using hle.smul ε)
  have h₂ : Le G ((p : ℝ≥0) • Y) := (aux_lem_4979 hG.symm).trans h_step_53018 (of_nnreal_lem_12 hG.1.symm _)
  have h₃ : Le G (((p : ℝ≥0) * (ε + t)) • R) :=
    h₂.trans (by simpa only [AuxNs112.eq_of_nnreal_lem_3] using h₁.smul p) (of_nnreal_lem_12 h_step_54421 _)
  have h₄ := hd G _ h₃ h_step_15831.symm
  rw [hG.aux_sym_1324 h_step_28053 h_step_15831, hG.aux_sym_1324 h_step_16686 h_step_54421, aux_eq_lem_15095 G, aux_eq_lem_15095 G]
  simpa only [add_sub_cancel_left] using h₄

theorem le_of_nnreal_lem_26 {ε θ σ t : ℝ≥0} (hR : R.AuxNs5483) (h : AuxNs415 P R) (hle : Le (θ • P) R) (hd : AuxNs2805 P R θ σ)
    (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : AuxNs3724 ((ε * θ) • P) (t • R) Y) (hQ : AuxNs6722 Y Q) (hPQ : AuxNs415 P Q)
    (aux_sym_6679 : AuxNs415 R Q) : 2 * (p - 1) * aux_sym_2739 (θ • P) (σ • R) R ≤ (p - 1) * (σ * aux_sym_1324 R R - θ * aux_sym_1324 P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * aux_sym_1324 R R - 2 * σ * θ * aux_sym_1324 P R + θ ^ 2 * aux_sym_1324 P P)) := by
  have h_step_28053 : AuxNs415 Y P := hY.aux_sym_258 (of_nnreal_lem_451 P.aux_sym_9629 _) (of_nnreal_lem_451 h.symm _)
  have h_step_16686 : AuxNs415 Y R := hY.aux_sym_258 (of_nnreal_lem_451 h _) (of_nnreal_lem_451 R.aux_sym_9629 _)
  have ht' : (t : ℝ) = 1 - ε * σ := by
    have : (ε : ℝ) * σ + t = 1 := by exact_mod_cast ht
    linarith
  have e : ∀ Z, AuxNs415 P Z → AuxNs415 R Z → aux_sym_1324 Y Z = ε * θ * aux_sym_1324 P Z + (1 - ε * σ) * aux_sym_1324 R Z := fun Z hP hR => by
    rw [hY.aux_sym_1324 (of_nnreal_lem_451 hP _) (of_nnreal_lem_451 hR _), eq_of_nnreal_lem_153, eq_of_nnreal_lem_153, ht', NNReal.coe_mul]
  have hN : aux_sym_2739 Y R R = ε * aux_sym_2739 (θ • P) (σ • R) R := by
    have hsum := of_nnreal_lem_29 R (ε * σ) t
    rw [ht, AuxNs112.nnreal_eq_lem] at hsum
    rw [aux_eq_lem_5922 hY hsum (h.smul _ _), ← AuxNs112.eq_of_nnreal_lem_3, ← AuxNs112.eq_of_nnreal_lem_3, eq_of_nnreal_lem_455]
  have h₁ := le_of_nnreal_lem_143 hM h hle hd hY hQ hPQ aux_sym_6679
  have h₂ := dist_le_lem_144 hR h_step_16686
  have h₃ : R.S ^ 2 ≤ aux_sym_10411 R Q ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_7613 hM R hQ.aux_sym_4357) 2
  rw [hQ.eq, aux_lem_21209 hQ.compat, mul_pow, dist_eq_lem_58 h_step_16686, hN, ← aux_lem_31733] at h₂
  rw [aux_lem_21209 aux_sym_6679, ← aux_lem_31733] at h₃
  rw [e Y h_step_28053.symm h_step_16686.symm, aux_eq_lem_15095 P Y, aux_eq_lem_15095 R Y, e Q hPQ aux_sym_6679] at h₂
  rw [aux_eq_lem_15095 Q, aux_eq_lem_15095 Q] at h₁
  rw [e P P.aux_sym_9629 h.symm, e R h R.aux_sym_9629, aux_eq_lem_15095 R P] at h₁ h₂
  have hk : (0 : ℝ) < (p + 1) * ε := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  have h₄ := mul_le_mul_of_nonneg_left h₁ hk.le
  linarith

theorem nnreal_lem_55 {θ σ : ℚ≥0} (hR : R.AuxNs5483) (h : AuxNs415 P R) (sat : aux_sym_305 P R) (hle : Le ((θ : ℝ≥0) • P) R)
    (hd : AuxNs2805 P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  refine aux_sym_1685 hle (h.smul _ _) (of_nnreal_lem_451 R.aux_sym_9629 _) ?_
  have hp : (0 : ℝ) < p - 1 := by linarith [aux_le_lem_5593 (p := p)]
  rw [aux_eq_lem_5881, eq_of_nnreal_lem_153, eq_of_nnreal_lem_153, le_div_iff₀ two_pos]
  refine le_of_mul_le_mul_left ?_ hp
  set D : ℝ := (2 + (p + 1) / 2) * (((σ : ℝ≥0) : ℝ) ^ 2 * aux_sym_1324 R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * aux_sym_1324 P R +
    ((θ : ℝ≥0) : ℝ) ^ 2 * aux_sym_1324 P P) with hD
  have hlim : Tendsto (fun n : ℕ => (p - 1) * ((σ : ℝ≥0) * aux_sym_1324 R R - (θ : ℝ≥0) * aux_sym_1324 P R) + 1 / ((n : ℝ) + 1) * D)
      atTop (𝓝 ((p - 1) * ((σ : ℝ≥0) * aux_sym_1324 R R - (θ : ℝ≥0) * aux_sym_1324 P R))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const D).const_add _
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈σ⌉₊] with n hn
  have hε : 1 / ((n : ℚ≥0) + 1) * σ ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (Nat.ceil_le.1 hn).trans le_self_add
  obtain ⟨Y, Q, hY, hQ, hPQ, aux_sym_6679⟩ := sat (1 / ((n : ℚ≥0) + 1) * θ) (1 - 1 / ((n : ℚ≥0) + 1) * σ)
  rw [NNRat.cast_mul] at hY
  have h₁ := le_of_nnreal_lem_26 hM hR h hle hd (by positivity) (by exact_mod_cast add_tsub_cancel_of_le hε) hY hQ hPQ aux_sym_6679
  rw [← hD] at h₁
  have h₂ : (((1 / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by simp
  rw [h₂] at h₁
  linarith

theorem aux_lem_25103 (hR : R.AuxNs5483) (hP : P.AuxNs5483) (h : AuxNs415 P R) (sat : aux_sym_305 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (h_step_23956 : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h2 : 2 - p * θ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub_def, max_lt_iff]
    have : (1 : ℝ) < p * θ := by exact_mod_cast hθ
    exact ⟨by push_cast; linarith, by simp⟩
  obtain ⟨σ, hσ, hσ'⟩ := nnreal_lt_lem_12 (max_lt h_step_23956 h2)
  rw [max_lt_iff] at hσ
  have h_step_41279 : (σ : ℝ≥0) ≠ 0 := (pos_of_gt hσ.1).ne'
  obtain ⟨τ, hτ, hτ'⟩ := nnreal_lt_lem_12 (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hσ')
  have hd : AuxNs2805 P R τ σ :=
    (of_nnreal_lem_164 hM hR hP h hle hσ.1.le (tsub_le_iff_right.1 hσ.2.le)).mono hτ'.le le_rfl
  have h₁ := (nnreal_lem_55 hM hR h sat ((aux_lem_6993 P hτ'.le).trans hle (of_nnreal_lem_451 h _)) hd).smul (σ : ℝ≥0)⁻¹
  rw [eq_of_nnreal_lem_6 h_step_41279, AuxNs112.eq_of_nnreal_lem_3] at h₁
  exact ⟨_, (lt_inv_mul_iff₀ (pos_iff_ne_zero.2 h_step_41279)).2 hτ, h₁⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem of_tendsto_nhds_lem_14 (h : AuxNs415 P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R := by
  have hc : ∀ z : M.F, Tendsto (fun n => u n • z) atTop (𝓝 (θ • z)) := fun z =>
    (aux_sym_10020.continuous_lem_7.tendsto (θ, z)).comp (hu.prodMk_nhds tendsto_const_nhds)
  exact Le.of_tendsto_nhds_lem_27 (Y := fun _ => R) hle (fun _ _ => P.aux_sym_9629.smul _ _) (fun _ _ => of_nnreal_lem_451 h _)
    (fun _ _ => R.aux_sym_9629) ⟨hc _, hc _⟩ ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem of_nnreal_lem_281 (hR : R.AuxNs5483) (hP : P.AuxNs5483) (h : AuxNs415 P R) (sat : aux_sym_305 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  have down : ∀ {s t : ℝ≥0}, s ≤ t → Le (t • P) R → Le (s • P) R := fun hst ht =>
    (aux_lem_6993 P hst).trans ht (of_nnreal_lem_451 h _)
  set A : Set ℝ≥0 := {t | t ≤ 1 ∧ Le (t • P) R}
  have aux_sym_7917 : BddAbove A := ⟨1, fun t ht => ht.1⟩
  have hmem : ∀ {t : ℝ≥0}, Le (t • P) R → min t 1 ∈ A := fun ht => ⟨min_le_right _ _, down (min_le_left _ _) ht⟩
  obtain ⟨u, -, hu, h_step_33724⟩ := exists_seq_tendsto_sSup ⟨_, hmem hle⟩ aux_sym_7917
  have hsup : Le (sSup A • P) R := of_tendsto_nhds_lem_14 h hu fun n => (h_step_33724 n).2
  by_cases h1 : 1 ≤ sSup A
  · simpa only [AuxNs112.nnreal_eq_lem] using down h1 hsup
  rw [not_le] at h1
  have h_step_11789 : θ ≤ sSup A := (min_le_iff.1 (le_csSup aux_sym_7917 (hmem hle))).resolve_right h1.not_ge
  obtain ⟨θ', h_step_23956, hle'⟩ := aux_lem_25103 hM hR hP h sat (hθ.trans_le (by gcongr)) h1 hsup
  exact absurd (le_csSup aux_sym_7917 (hmem hle')) (lt_min h_step_23956 h1).not_ge

end aux_sym_4249.aux_sym_1256.aux_sym_6479
