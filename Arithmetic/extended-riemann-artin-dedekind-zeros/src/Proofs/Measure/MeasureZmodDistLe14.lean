module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Metric.DistSqrtNnrealLe
public import Proofs.Measure.MeasurableMeasureZmod22
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Metric.DistNnrealFinset18
public import Proofs.Metric.DistLogNnrealLe15
public import Proofs.Measure.MeasureZmodPrimeLe39

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable (w : aux_sym_9833.AuxNs1686)

theorem aux_le_lem_10045 (P : Nat.Primes) (a b : w.A.M.F) :
    aux_sym_6129 a b ≤ aux_sym_6129 (w.A.auxDef_6224 P a) (w.A.auxDef_6224 P b) := by
  have h1 := dist_lem a b
  have h2 := dist_lem (w.A.auxDef_6224 P a) (w.A.auxDef_6224 P b)
  rw [aux_sym_279.aux_eq_lem_7953, aux_sym_279.aux_eq_lem_7953] at h2
  have h3 := w.dist_le_lem_162 P a b
  have h4 := dist_nonneg (x := w.A.auxDef_6224 P a) (y := w.A.auxDef_6224 P b)
  nlinarith

theorem le_of_zmod_nnreal_lem_30 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ξ η : ℕ → ℝ → ℝ≥0} (hξ : AuxNs5949 n ξ)
    (hη : AuxNs5949 n η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E)
    {Γ : Type} {V : aux_sym_1797 → Γ} (hV : Loc V) :
    aux_sym_6129 (w.aux_decl_194 P n ξ E) (aux_sym_9505 (w.A.res P) V) ≤ aux_sym_6129 (w.aux_decl_194 P n η E) (aux_sym_9505 (w.A.res P) V) := by
  unfold AuxNs1686.aux_decl_194
  rw [dif_pos h7, dif_pos h7, ← (w.core P).aux_eq_lem_12468 hV, ((w.core P).aux_eq_lem_14581 _ _).1,
    ((w.core P).aux_eq_lem_14581 _ _).1]
  exact le_of_zmod_nnreal_lem_34 (w.sys P h7) hξ hη hle hE hV

theorem zmod_exists_of_nnreal_lem {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := aux_lem_4050 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_step_43576 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_step_43370 _
  have aux_sym_903 := J.hat
  have hτ := sc.aux_sym_3445
  rw [div_le_iff₀ hq]
  have h_step_33655 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_step_43576
  push_cast at h_step_43576 ⊢
  nlinarith

theorem le_of_zmod_nnreal_lem_25 {sc : AuxStruct286} {q : ℕ} [NeZero q] {ξ η : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q ξ)
    (J' : w.AuxNs3805 sc q η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {Γ : Type}
    {V : aux_sym_1797 → Γ} (hV : Loc V) (aux_sym_8532 : H V ≤ sc.T) :
    aux_sym_6129 (J.Y X) (aux_sym_9505 w.A.toAuxStruct53 V) ≤ aux_sym_6129 (J'.Y X) (aux_sym_9505 w.A.toAuxStruct53 V) + 1000 * sc.e * sc.T := by
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have he : 0 < sc.e := sc.aux_sym_1729
  have h_step_14050 : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans h_step_14050 (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT h_step_41943
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.fld_1990
  obtain ⟨t, h_step_26333⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← h_step_26333] at hΛ
  have h_step_25335 : t * sc.e = sc.G := by rw [h_step_26333, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [h_step_26333, le_div_iff₀ he]; linarith only [he1, hG]
  have h_step_6257 : sc.G ≤ t := by
    rw [h_step_26333, le_div_iff₀ he]
    have h1 := mul_le_mul_of_nonneg_left he1 (by linarith : (0 : ℝ) ≤ sc.G)
    linarith only [h1, hG]
  have aux_sym_9449 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have aux_sym_393 : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg aux_sym_9449.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have h_step_3028 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_step_13103 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_step_53037 : 1 ≤ √sc.T := by nlinarith only [h_step_3028, h_step_13103, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_step_53037, h_step_13103, h_step_3028]
  set f := aux_sym_9505 w.A.toAuxStruct53 V with h_step_3303
  have h_step_39838 : aux_sym_2804 f ^ 2 = H V := aux_eq_lem_12804 hV
  have aux_sym_9988 : 0 ≤ aux_sym_2804 f := aux_sym_6881 f
  have aux_sym_6672 : aux_sym_2804 f ≤ √sc.T := by nlinarith only [h_step_39838, aux_sym_8532, h_step_3028, aux_sym_9988, h_step_13103]
  have hf : w.aux_sym_49 f (10 * √sc.T ^ 2 / sc.e) (2000 * (√sc.T + 1)) sc.e :=
    aux_lem_15272 w hV h_step_53037 he (by linarith) (by rw [h_step_3028]; exact aux_sym_8532)
  have hx' : w.aux_sym_49 (J'.Y X) sc.G sc.G sc.e := J'.approx X hX
  have h_step_40561 : aux_sym_2804 (J'.Y X) ≤ 2 * √sc.T := J'.aux_sym_9458 w hX
  obtain ⟨δ, h_step_15496⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_step_15496]; positivity
  have hS1 : sc.G + 2 * δ ≤ 12 * t := by rw [h_step_15496]; linarith
  have h_step_23726 : sc.T / sc.e ≤ t := by rw [h_step_26333]; exact div_le_div_of_nonneg_right h_step_41943 he.le
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * δ ≤ 12 * t := by
    have h_step_42554 : 10 * √sc.T ^ 2 / sc.e = 10 * (sc.T / sc.e) := by rw [h_step_3028]; ring
    rw [h_step_42554, h_step_15496]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hm⟩ := w.dist_le_lem_28 hx' hf hδ hS1 hS2
  obtain ⟨K, h_step_19517⟩ : ∃ K, K = sc.e ^ 2 / (8 * (12 * t)) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [h_step_19517]; positivity
  have hSK : 8 * (12 * t) * K = sc.e ^ 2 := by rw [h_step_19517]; field_simp
  have hq : 2 * (12 * t) / δ ≤ 2400 * t ^ 2 := by
    have h1 : 2400 * t ^ 2 * δ = 24 * t * sc.G := by rw [h_step_15496, ← h_step_25335]; ring
    rw [div_le_iff₀ hδ, h1]; nlinarith only [aux_sym_9449, hG]
  have hH : sc.G + 2000 * (√sc.T + 1) + 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have h1 : 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 2000 * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    have h2 : 2000 * (12 * t) * (2400 * t ^ 2) = 57600000 * t ^ 3 := by ring
    linarith only [h1, h2, hsq, h_step_41943, h_step_6257, aux_sym_393, aux_sym_9449, ht]
  have h_step_12115 : 1 ≤ K * t ^ 4 := by
    have h1 : K * t ^ 4 = sc.G ^ 2 * t / 96 := by rw [h_step_19517, ← h_step_25335]; field_simp; ring
    have aux_sym_7803 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by nlinarith only [hG]
    rw [h1, le_div_iff₀ (by norm_num)]; nlinarith only [aux_sym_7803, ht]
  have h_step_29987 := aux_le_lem_10409 ht (by norm_num) hH h_step_12115 hΛ
  have h_step_50292 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (J.names X hX) (J'.names X hX)) (hm sc.ω K hK)
  obtain ⟨P, hP, ⟨h_step_15334, h_step_31989⟩, -, hd⟩ := AuxNs26.AuxNs6603.exists sc.ω h_step_50292 (by linarith)
  rw [hSK] at hd
  obtain ⟨E, hE⟩ := zmod_exists_of_nnreal_lem w J hX hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  set aux_sym_6520 := aux_sym_9505 (w.A.res P) V with h_step_32472
  have hrf : w.A.auxDef_6224 P f = aux_sym_6520 := aux_eq_lem_6944 P hV
  have h_step_43878 : aux_sym_2804 aux_sym_6520 = aux_sym_2804 f := by rw [← hrf, aux_sym_279.aux_eq_lem_7953]
  have hx := h_step_15334 E hE
  have h_step_45099 := h_step_31989 E hE
  have s1 : aux_sym_6129 (J.Y X) f ≤ aux_sym_6129 (w.A.auxDef_6224 P (J.Y X)) aux_sym_6520 := by
    rw [← hrf]; exact aux_le_lem_10045 w P _ _
  have s2 : aux_sym_6129 (w.A.auxDef_6224 P (J.Y X)) aux_sym_6520 ≤ aux_sym_6129 (w.aux_decl_194 P sc.n ξ E) aux_sym_6520 + aux_sym_2804 aux_sym_6520 * sc.e := by
    have h1 := dist_le_lem_5 aux_sym_6520 (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n ξ E)
    rw [aux_sym_876 aux_sym_6520, aux_sym_876 aux_sym_6520] at h1
    have h2 := mul_le_mul_of_nonneg_left hx (aux_sym_6881 aux_sym_6520)
    linarith only [h1, h2]
  have aux_sym_7098 := le_of_zmod_nnreal_lem_30 w P h7 J.aux_sym_3831 J'.aux_sym_3831 hle hE.aux_sym_4795 hV
  have aux_sym_9858 : aux_sym_6129 (w.aux_decl_194 P sc.n η E) aux_sym_6520 ≤ aux_sym_6129 (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 + aux_sym_2804 aux_sym_6520 * sc.e := by
    have h1 := dist_le_lem_5 aux_sym_6520 (w.aux_decl_194 P sc.n η E) (w.A.auxDef_6224 P (J'.Y X))
    rw [aux_sym_876 aux_sym_6520, aux_sym_876 aux_sym_6520, dist_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left h_step_45099 (aux_sym_6881 aux_sym_6520)
    linarith only [h1, h2]
  have h_step_52497 : dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P (J'.Y X)) ≤ sc.e + 2 * δ :=
    (w.dist_le_lem_162 P y _).trans hy
  have h_step_28515 : dist (w.A.auxDef_6224 P z) aux_sym_6520 ≤ sc.e + 2 * δ := by
    rw [← hrf]; exact (w.dist_le_lem_162 P z f).trans hz
  have h_step_12705 : dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) ≤
      dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 + 2 * (sc.e + 2 * δ) := by
    have h1 := dist_triangle4 (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 (w.A.auxDef_6224 P z)
    rw [dist_comm aux_sym_6520] at h1
    linarith
  have hD0 : 0 ≤ dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 + 2 * (sc.e + 2 * δ) + sc.e := by
    have h0 : 0 ≤ dist y z := dist_nonneg
    have h1 : 0 ≤ dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) := dist_nonneg
    have h2 : dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) ^ 2 ≤
        (dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 + 2 * (sc.e + 2 * δ)) ^ 2 := pow_le_pow_left₀ h1 h_step_12705 2
    have hc0 : 0 ≤ dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 + 2 * (sc.e + 2 * δ) := by linarith only [hD0, he, hδ]
    have hc : (dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 + 2 * (sc.e + 2 * δ)) ^ 2 + sc.e ^ 2 ≤
        (dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      nlinarith only [mul_nonneg hc0 he.le]
    have h3 : dist y z ^ 2 ≤ (dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      linarith only [hd, h2, hc]
    nlinarith only [h3, h0, hc0, he]
  have hdx : dist (J'.Y X) f ≤ dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 + 6 * sc.e := by
    have h1 := dist_triangle4 (J'.Y X) y z f
    rw [dist_comm (J'.Y X) y] at h1
    rw [h_step_15496] at hy hz hyz
    linarith only [h1, hy, hz, hyz, he]
  have h_step_16601 : dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 ≤ dist (J'.Y X) f := by
    rw [← hrf]; exact w.dist_le_lem_162 P _ _
  have hdn : dist (J'.Y X) f ≤ 3 * √sc.T := by
    have h1 := dist_triangle (J'.Y X) 0 f
    have h2 : aux_sym_2804 (J'.Y X) = dist (J'.Y X) 0 := rfl
    have h3 : aux_sym_2804 f = dist f 0 := rfl
    rw [dist_comm 0 f] at h1
    linarith only [h1, h2, h3, h_step_40561, aux_sym_6672]
  have hI1 : 2 * aux_sym_6129 (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 =
      aux_sym_2804 (J'.Y X) ^ 2 + aux_sym_2804 f ^ 2 - dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 ^ 2 := by
    have h1 := dist_lem (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520
    rw [aux_sym_279.aux_eq_lem_7953, h_step_43878] at h1
    linarith
  have hI2 : 2 * aux_sym_6129 (J'.Y X) f = aux_sym_2804 (J'.Y X) ^ 2 + aux_sym_2804 f ^ 2 - dist (J'.Y X) f ^ 2 := by
    have h1 := dist_lem (J'.Y X) f
    linarith
  have aux_sym_8200 : (dist (J'.Y X) f - dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520) *
      (dist (J'.Y X) f + dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520) ≤ 6 * sc.e * (6 * √sc.T) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h_step_53252 : (dist (J'.Y X) f - dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520) *
      (dist (J'.Y X) f + dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520) =
        dist (J'.Y X) f ^ 2 - dist (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 ^ 2 := by ring
  have aux_sym_4813 : aux_sym_6129 (w.A.auxDef_6224 P (J'.Y X)) aux_sym_6520 ≤ aux_sym_6129 (J'.Y X) f + 18 * sc.e * √sc.T := by
    linarith only [hI1, hI2, aux_sym_8200, h_step_53252]
  have hfe : aux_sym_2804 aux_sym_6520 * sc.e ≤ √sc.T * sc.e := by rw [h_step_43878]; exact mul_le_mul_of_nonneg_right aux_sym_6672 he.le
  have h_step_39840 : √sc.T * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hsq he.le
  have h_step_21052 : 0 ≤ sc.T * sc.e := mul_nonneg (by linarith) he.le
  linarith only [s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, hfe, h_step_39840, h_step_21052]

end aux_sym_10207.AuxNs204
