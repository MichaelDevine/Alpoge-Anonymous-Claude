module

public import Proofs.Measure.MeasureZmodPrimeDefs18

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_6479
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {G P Q R Y : AuxNs112 a}
theorem nnreal_lt_lem_12 {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast x.2.trans h₁.le
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    rw [show (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = ((q.toNNRat : ℚ≥0) : ℝ) from
      map_nnratCast NNReal.toRealHom _, ← Rat.cast_nnratCast, Rat.coe_toNNRat q hq]
  refine ⟨q.toNNRat, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe, e] <;> assumption
def AuxNs2805 (P R : AuxNs112 a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : AuxNs112 a) (c : ℝ≥0), Le G (c • R) → AuxNs415 P G → θ * aux_sym_1324 P G ≤ σ * aux_sym_1324 R G
theorem AuxNs2805.mono {θ σ θ' σ' : ℝ≥0} (h : AuxNs2805 P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') :
    AuxNs2805 P R θ' σ' := by
  intro G c hG hPG
  nlinarith [h G c hG hPG, hPG.aux_le_lem_2133, (aux_sym_7147 hG).symm.aux_le_lem_2133,
    NNReal.coe_le_coe.2 hθ, NNReal.coe_le_coe.2 hσ]
def aux_sym_305 (P R : AuxNs112 a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : AuxNs112 a,
    AuxNs3724 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ AuxNs6722 Y Q ∧ AuxNs415 P Q ∧ AuxNs415 R Q
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1)
include hM
theorem of_nnreal_lem_164 (hR : R.AuxNs5483) (hP : P.AuxNs5483) (h : AuxNs415 P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : AuxNs2805 P R θ σ := by
  intro G c hG hPG
  have h_step_50127 := (aux_sym_7147 hG).symm
  have ha := nnreal_le_lem_36 hM hR hP h hG
  have hT := aux_le_lem_3328 (A := (θ * 2) • P) (B := (2 : ℝ≥0) • R) (C := (θ * ((p : ℝ≥0) + 1)) • R)
    (h.smul _ _) (R.aux_sym_9629.smul _ _) (h.smul _ _) G
  have e : aux_sym_2739 (θ • (2 : ℝ≥0) • P) ((2 : ℝ≥0) • R) G = 2 * aux_sym_2739 (θ • P) R G := by
    rw [AuxNs112.eq_of_nnreal_lem_3, mul_comm, ← AuxNs112.eq_of_nnreal_lem_3, eq_of_nnreal_lem_455]; norm_num
  rw [← AuxNs112.eq_of_nnreal_lem_3 θ, ← AuxNs112.eq_of_nnreal_lem_3 θ, eq_of_nnreal_lem_455, e, aux_eq_lem_5881 (θ • P),
    aux_eq_lem_11770 hle (of_nnreal_lem_451 hPG θ) h_step_50127, eq_of_nnreal_lem_153,
    AuxNs112.eq_of_nnreal_lem_3 θ, eq_of_nnreal_lem_93 h_step_50127] at hT
  have h_step_53833 : (θ : ℝ) ≤ σ := h₁
  have h2 : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
  have hmul := mul_le_mul_of_nonneg_left ha θ.2
  push_cast at hT hmul
  rcases le_total (2 : ℝ) (θ * (p + 1)) with hk | hk
  · rw [abs_of_nonpos (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h_step_53833 h_step_50127.aux_le_lem_2133, hPG.aux_le_lem_2133]
  · rw [abs_of_nonneg (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h2 h_step_50127.aux_le_lem_2133, hPG.aux_le_lem_2133]
theorem le_of_nnreal_lem_143 {ε θ σ t : ℝ≥0} (h : AuxNs415 P R) (hle : Le (θ • P) R) (hd : AuxNs2805 P R θ σ)
    (hY : AuxNs3724 ((ε * θ) • P) (t • R) Y) (hQ : AuxNs6722 Y Q) (hPQ : AuxNs415 P Q) (aux_sym_6679 : AuxNs415 R Q) :
    θ * (aux_sym_1324 Q P - aux_sym_1324 Y P) ≤ σ * (aux_sym_1324 Q R - aux_sym_1324 Y R) := by
  have h_step_16686 := aux_lem_398 hY (of_nnreal_lem_29 R ε t) (by rw [← AuxNs112.eq_of_nnreal_lem_3]; exact hle.smul ε)
  have h_step_28053 := hY.aux_sym_258 (of_nnreal_lem_451 P.aux_sym_9629 _) (of_nnreal_lem_451 h.symm _)
  have h_step_17410 := aux_sym_7147 h_step_16686
  obtain ⟨⟨G, hG⟩, h_step_53018⟩ := AuxNs6722.le hM hQ
  have h_step_54421 := hG.aux_lem_25335 h_step_17410 aux_sym_6679.symm
  have h_step_15831 := hG.aux_lem_25335 h_step_28053 hPQ.symm
  have h_step_32086 : Le G (((p : ℝ≥0) * (ε + t)) • R) := by
    rw [← AuxNs112.eq_of_nnreal_lem_3]
    exact ((aux_lem_4979 hG.symm).trans h_step_53018 (of_nnreal_lem_12 hG.1.symm _)).trans (h_step_16686.smul _)
      (of_nnreal_lem_12 (of_nnreal_lem_12 h_step_54421 _) _)
  have hD := hd G _ h_step_32086 h_step_15831.symm
  rw [hG.aux_sym_1324 h_step_28053 h_step_15831, hG.aux_sym_1324 h_step_17410 h_step_54421, aux_eq_lem_15095 G P, aux_eq_lem_15095 G R]
  simpa using hD
theorem le_of_nnreal_lem_26 {ε θ σ t : ℝ≥0} (hR : R.AuxNs5483) (h : AuxNs415 P R) (hle : Le (θ • P) R)
    (hd : AuxNs2805 P R θ σ) (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : AuxNs3724 ((ε * θ) • P) (t • R) Y)
    (hQ : AuxNs6722 Y Q) (hPQ : AuxNs415 P Q) (aux_sym_6679 : AuxNs415 R Q) :
    2 * (p - 1) * aux_sym_2739 (θ • P) (σ • R) R ≤ (p - 1) * (σ * aux_sym_1324 R R - θ * aux_sym_1324 P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * aux_sym_1324 R R - 2 * σ * θ * aux_sym_1324 P R + θ ^ 2 * aux_sym_1324 P P)) := by
  have h_step_19925 := of_nnreal_lem_451 h (ε * θ)
  have h_step_14898 := of_nnreal_lem_451 R.aux_sym_9629 t
  have hPP' := of_nnreal_lem_451 P.aux_sym_9629 (ε * θ)
  have h_step_24522 := of_nnreal_lem_451 h.symm t
  have h_step_16686 := hY.aux_sym_258 h_step_19925 h_step_14898
  have h_step_28053 := hY.aux_sym_258 hPP' h_step_24522
  have iR := hY.aux_sym_1324 h_step_19925 h_step_14898
  have h_step_20903 := hY.aux_sym_1324 hPP' h_step_24522
  have aux_sym_6111 := hY.aux_sym_1324 (of_nnreal_lem_451 hPQ _) (of_nnreal_lem_451 aux_sym_6679 _)
  have iY := hY.aux_sym_1324 (of_nnreal_lem_451 h_step_28053.symm _) (of_nnreal_lem_451 h_step_16686.symm _)
  simp only [eq_of_nnreal_lem_153] at iR h_step_20903 aux_sym_6111 iY
  rw [aux_eq_lem_15095 R P] at h_step_20903
  rw [aux_eq_lem_15095 P Q, aux_eq_lem_15095 R Q] at aux_sym_6111
  rw [aux_eq_lem_15095 P Y, h_step_20903, aux_eq_lem_15095 R Y, iR] at iY
  have hD := le_of_nnreal_lem_143 hM h hle hd hY hQ hPQ aux_sym_6679
  have hb := dist_le_lem_144 hR h_step_16686
  rw [mul_pow, dist_eq_lem_58 h_step_16686, hQ.eq, aux_lem_21209 hQ.compat] at hb
  have hRS : R.S ^ 2 ≤ aux_sym_10411 R Q ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_7613 hM R hQ.aux_sym_4357) 2
  rw [aux_lem_21209 aux_sym_6679, aux_eq_lem_15095 R Q] at hRS
  simp only [← aux_lem_31733] at hb hRS
  have h_step_41954 : AuxNs3724 ((ε * σ) • R) (t • R) R := by
    simpa only [ht, AuxNs112.nnreal_eq_lem] using of_nnreal_lem_29 R (ε * σ) t
  have hN : aux_sym_2739 Y R R = ε * aux_sym_2739 (θ • P) (σ • R) R := by
    rw [aux_eq_lem_5922 hY h_step_41954 (h.smul _ _), ← AuxNs112.eq_of_nnreal_lem_3, ← AuxNs112.eq_of_nnreal_lem_3, eq_of_nnreal_lem_455]
  rw [hN] at hb
  have ht' : (t : ℝ) = 1 - ε * σ := by rw [← NNReal.coe_one, ← ht]; push_cast; ring
  push_cast at iR h_step_20903 aux_sym_6111 iY hD hb
  rw [ht'] at iR h_step_20903 aux_sym_6111 iY
  rw [iR, h_step_20903] at hD
  rw [iR, aux_sym_6111, iY] at hb
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (p + 1) * ε)
  nlinarith [mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (p + 1) * ε), hb, hRS]
theorem nnreal_lem_55 {θ σ : ℚ≥0} (hR : R.AuxNs5483) (h : AuxNs415 P R) (sat : aux_sym_305 P R)
    (hle : Le ((θ : ℝ≥0) • P) R) (hd : AuxNs2805 P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  set C : ℝ := (2 + (p + 1) / 2) * ((σ : ℝ≥0) ^ 2 * aux_sym_1324 R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * aux_sym_1324 P R +
    (θ : ℝ≥0) ^ 2 * aux_sym_1324 P P)
  have key : ∀ ε : ℚ≥0, 0 < ε → ε * σ ≤ 1 → 2 * (p - 1) * aux_sym_2739 ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * aux_sym_1324 R R - (θ : ℝ≥0) * aux_sym_1324 P R) + (ε : ℝ≥0) * C := by
    intro ε hε h_step_50823
    obtain ⟨Y, Q, hY, hQ, hPQ, aux_sym_6679⟩ := sat (ε * θ) (1 - ε * σ)
    rw [NNRat.cast_mul] at hY
    refine le_of_nnreal_lem_26 hM hR h hle hd (by exact_mod_cast hε) ?_ hY hQ hPQ aux_sym_6679
    rw [← NNRat.cast_mul, ← NNRat.cast_add, add_tsub_cancel_of_le h_step_50823, NNRat.cast_one]
  have hp : (1 : ℝ) ≤ p - 1 := by
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).two_le]
  have hlim : 2 * (p - 1) * aux_sym_2739 ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * aux_sym_1324 R R - (θ : ℝ≥0) * aux_sym_1324 P R) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (σ : ℝ) (|C| / δ))
    have h_step_11397 : (σ : ℝ) < n := (le_max_left _ _).trans_lt hn
    have aux_sym_1930 : (0 : ℝ) < n := (σ.cast_nonneg).trans_lt h_step_11397
    have hk := key (1 / n) (one_div_pos.2 (by exact_mod_cast aux_sym_1930)) (by
      rw [one_div, inv_mul_le_iff₀ (by exact_mod_cast aux_sym_1930), mul_one]; exact_mod_cast h_step_11397.le)
    have h_step_9951 : (((1 / n : ℚ≥0) : ℝ≥0) : ℝ) * C ≤ |C| / n := by
      push_cast; rw [one_div_mul_eq_div]; gcongr; exact le_abs_self C
    have h3 : |C| / n < δ := by
      rw [div_lt_iff₀ aux_sym_1930]; linarith [(div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hn)]
    linarith
  refine aux_sym_1685 hle (h.smul _ _) (of_nnreal_lem_451 R.aux_sym_9629 _) ?_
  rw [aux_eq_lem_5881, eq_of_nnreal_lem_153, eq_of_nnreal_lem_153]
  nlinarith
theorem aux_lem_25103 (hR : R.AuxNs5483) (hP : P.AuxNs5483) (h : AuxNs415 P R) (sat : aux_sym_305 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (h_step_23956 : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h2 : 2 - p * θ < 1 := by
    rcases le_total ((p : ℝ≥0) * θ) 2 with h' | h'
    · rw [tsub_lt_iff_right h', show (2 : ℝ≥0) = 1 + 1 by norm_num]; exact add_lt_add_right hθ 1
    · rw [tsub_eq_zero_of_le h']; exact zero_lt_one
  obtain ⟨σ, h_step_13932, h_step_49230⟩ := nnreal_lt_lem_12 (max_lt h_step_23956 h2)
  have h_step_54337 : 0 < θ := pos_of_ne_zero fun h0 => by simp [h0] at hθ
  obtain ⟨τ, hτ₁, hτ₂⟩ := nnreal_lt_lem_12 (mul_lt_of_lt_one_left h_step_54337 h_step_49230 : (σ : ℝ≥0) * θ < θ)
  have h_step_53833 : θ ≤ σ := (le_max_left _ _).trans h_step_13932.le
  have hd := (of_nnreal_lem_164 hM hR hP h hle h_step_53833
    (tsub_le_iff_right.1 ((le_max_right _ _).trans h_step_13932.le))).mono hτ₂.le le_rfl
  have h_step_47946 := nnreal_lem_55 hM hR h sat ((aux_lem_6993 P hτ₂.le).trans hle (of_nnreal_lem_451 h _)) hd
  have h_step_41279 : (σ : ℝ≥0) ≠ 0 := (h_step_54337.trans_le h_step_53833).ne'
  refine ⟨(σ : ℝ≥0)⁻¹ * τ, ?_, ?_⟩
  · rwa [gt_iff_lt, lt_inv_mul_iff₀ (pos_iff_ne_zero.2 h_step_41279)]
  · simpa only [AuxNs112.eq_of_nnreal_lem_3, eq_of_nnreal_lem_6 h_step_41279] using h_step_47946.smul (σ : ℝ≥0)⁻¹
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem of_tendsto_nhds_lem_14 (h : AuxNs415 P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R :=
  Le.of_tendsto_nhds_lem_27 hle (fun _ _ => P.aux_sym_9629.smul _ _) (fun _ _ => of_nnreal_lem_451 h _)
    (fun _ _ => R.aux_sym_9629)
    ⟨(aux_sym_10020.continuous_lem_7.tendsto (θ, P.f 0)).comp (hu.prodMk_nhds tendsto_const_nhds),
      (aux_sym_10020.continuous_lem_7.tendsto (θ, P.h 0)).comp (hu.prodMk_nhds tendsto_const_nhds)⟩
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem of_nnreal_lem_281 (hR : R.AuxNs5483) (hP : P.AuxNs5483) (h : AuxNs415 P R) (sat : aux_sym_305 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  rcases le_or_gt 1 θ with h1 | h1
  · exact (by simpa only [AuxNs112.nnreal_eq_lem] using aux_lem_6993 P h1 : Le P (θ • P)).trans hle h
  set S : Set ℝ≥0 := {x | θ ≤ x ∧ x ≤ 1 ∧ Le (x • P) R}
  have hS : IsClosed S := IsSeqClosed.isClosed fun {u x} hu hx =>
    ⟨ge_of_tendsto' hx fun n => (hu n).1, le_of_tendsto' hx fun n => (hu n).2.1,
      of_tendsto_nhds_lem_14 h hx fun n => (hu n).2.2⟩
  have hbdd : BddAbove S := ⟨1, fun x hx => hx.2.1⟩
  obtain ⟨hT₁, hT₂, hT₃⟩ := hS.csSup_mem ⟨θ, le_rfl, h1.le, hle⟩ hbdd
  rcases hT₂.lt_or_eq with hT | hT
  · obtain ⟨θ', h_step_23956, hle'⟩ := aux_lem_25103 hM hR hP h sat (hθ.trans_le (by gcongr)) hT hT₃
    exact absurd (le_csSup hbdd ⟨le_min (hT₁.trans h_step_23956.le) h1.le, min_le_right _ _,
      (aux_lem_6993 P (min_le_left _ _)).trans hle' (of_nnreal_lem_451 h _)⟩) (lt_min h_step_23956 hT).not_ge
  · simpa only [hT, AuxNs112.nnreal_eq_lem] using hT₃

end aux_sym_4249.aux_sym_1256.aux_sym_6479
