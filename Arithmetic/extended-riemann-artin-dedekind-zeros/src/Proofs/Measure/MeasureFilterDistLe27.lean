module

public import Proofs.Measure.MeasureZmodFilter12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs4458

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

set_option maxHeartbeats 800000 in
theorem dist_le_lem_310 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {x x' : w.A.M.F}
    (hx : w.aux_sym_49 x (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T))
    (hx' : w.aux_sym_49 x' (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T)) :
    sc.ω.AuxNs6603 (aux_sym_7357.aux_decl_302 sc 5 / 4) fun P => dist x x' ≤ dist (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x') + 2 * aux_sym_7357.aux_decl_302 sc 3 := by
  classical
  set T := sc.T with h_step_53689
  set G := sc.G with h_step_15761
  set u : ℝ := T ^ (1 / 100 : ℝ) with hu
  set R : ℝ := 2 * u * G with hR
  set B : ℝ := R ^ 9 / 10 ^ 9 with hB
  set aux_sym_7858 := aux_sym_7357.aux_decl_302 sc 3 with h_step_44806
  set aux_sym_6595 := aux_sym_7357.aux_decl_302 sc 5 with h_step_55329
  have h_step_49552 : (100 : ℝ) ≤ T := sc.aux_sym_5686
  have h_step_41943 : T ≤ G := sc.aux_sym_10381
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_9666 : T ≠ 0 := aux_sym_4786.ne'
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_4939 : 1 ≤ G := by linarith
  have hu1 : 1 ≤ u := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_3958 : u ≤ T := by
    calc u ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = T := Real.rpow_one T
  have h_step_12408 : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h_step_41509.le
  have h_step_31068 : R ≤ 2 * G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (h_step_3958.trans h_step_41943) h_step_41509.le
    rw [hR]; nlinarith
  set S : ℝ := R + 1 with hS
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have h_step_50788 : S ≠ 0 := hS0.ne'
  have h_step_49971 : S ≤ 3 * G ^ 2 := by nlinarith
  set δ : ℝ := 1 / T ^ 2 with hδ
  have aux_sym_6035 : 0 < δ := div_pos one_pos (pow_pos aux_sym_4786 2)
  have h_step_50908 : δ ≤ 1 / T := by
    rw [hδ, div_le_div_iff₀ (pow_pos aux_sym_4786 2) aux_sym_4786]; nlinarith
  have hRS : R + 2 * δ ≤ S := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ aux_sym_4786 (by norm_num)]; linarith
    linarith
  set L := Real.log T with hL
  have h_step_35019 : T = Real.exp L := (Real.exp_log aux_sym_4786).symm
  have aux_sym_3885 : 5000 ≤ L := by
    have aux_sym_8951 : (10 : ℝ) ^ 5000 ≤ T := aux_sym_9897.1
    have h_step_42554 : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) aux_sym_8951
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_step_9279 : aux_sym_7858 = Real.exp (L * (-(1 / 27))) := by
    rw [h_step_44806]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [Real.rpow_def_of_pos aux_sym_4786]
    norm_num
    all_goals exact hL.symm
  have h_step_18935 : aux_sym_6595 = Real.exp (L * (-(1 / 243))) := by
    rw [h_step_55329]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [Real.rpow_def_of_pos aux_sym_4786]
    norm_num
    all_goals exact hL.symm
  have h_step_6392 : 0 < aux_sym_7858 := by rw [h_step_9279]; exact Real.exp_pos _
  have h_step_7495 : 1 / T = Real.exp (-L) := by
    rw [Real.exp_neg, ← h_step_35019, one_div]
  have h_step_47530 : 1 / T ≤ aux_sym_7858 := by
    rw [h_step_7495, h_step_9279]; exact Real.exp_le_exp.2 (by linarith)
  have h_step_6343 : 0 < 1 / T := div_pos one_pos aux_sym_4786
  have h_step_30670 : 1 / T ≤ aux_sym_6595 := by
    rw [h_step_7495, h_step_18935]; exact Real.exp_le_exp.2 (by linarith)
  have h_step_17156 : 16 / T ≤ aux_sym_7858 := by
    have hsplit : Real.exp (L * (-(1 / 27))) = Real.exp (-L) * Real.exp (L * (26 / 27)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_step_34892 : (16 : ℝ) ≤ Real.exp (L * (26 / 27)) := by
      linarith [Real.add_one_le_exp (L * (26 / 27))]
    have h' : 16 / T = Real.exp (-L) * 16 := by rw [div_eq_mul_one_div, h_step_7495]; ring
    rw [h', h_step_9279, hsplit]
    exact mul_le_mul_of_nonneg_left h_step_34892 (Real.exp_pos _).le
  set K : ℝ := aux_sym_7858 ^ 2 / (32 * S) with hK
  have hK0 : 0 < K := div_pos (pow_pos h_step_6392 2) (by linarith)
  have h_step_23409 : G * T ≤ G / sc.e := by
    rw [le_div_iff₀ sc.aux_sym_1729]
    have h1 : sc.e * T ≤ 1 := by
      have := sc.aux_sym_2272
      rw [le_div_iff₀ aux_sym_4786] at this
      linarith
    nlinarith
  have h_step_34305 : (G * T) ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ (by positivity) h_step_23409 20).trans sc.fld_1990
  have h_step_24673 : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) h_step_34305
  have h_step_29987 : (B + B + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ aux_sym_6595 / 4 := by
    rw [div_le_iff₀ (mul_pos hK0 h_step_24673)]
    have hB' : B ≤ 512 * G ^ 18 := by
      have h1 : B ≤ R ^ 9 := div_le_self (pow_nonneg h_step_12408 9) (by norm_num)
      have h2 : R ^ 9 ≤ (2 * G ^ 2) ^ 9 := pow_le_pow_left₀ h_step_12408 h_step_31068 9
      calc B ≤ _ := h1.trans h2
        _ = 512 * G ^ 18 := by ring
    have h_step_42263 : 2 * S / δ = 2 * S * T ^ 2 := by rw [hδ]; field_simp
    have aux_sym_10464 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 2
    have hS2 : S ^ 2 ≤ 9 * G ^ 4 :=
      (pow_le_pow_left₀ hS0.le h_step_49971 2).trans (le_of_eq (by ring))
    have aux_sym_9153 : G ^ 6 ≤ G ^ 18 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    have hmid : 2000 * S * (2 * S / δ) ≤ 36000 * G ^ 18 := by
      rw [h_step_42263]
      calc 2000 * S * (2 * S * T ^ 2) = 4000 * S ^ 2 * T ^ 2 := by ring
        _ ≤ 4000 * (9 * G ^ 4) * G ^ 2 := by gcongr
        _ = 36000 * G ^ 6 := by ring
        _ ≤ 36000 * G ^ 18 := by gcongr
    have aux_sym_8976 : 10 ^ 5 * G ^ 18 ≤ aux_sym_6595 / 4 * (K * sc.ω.Λ) := by
      have heq : aux_sym_6595 / 4 * (K * sc.ω.Λ) = aux_sym_6595 * aux_sym_7858 ^ 2 * sc.ω.Λ / (128 * S) := by
        rw [hK]; field_simp; ring
      rw [heq, le_div_iff₀ (by linarith)]
      have h_step_12380 : (384 * 10 ^ 5 : ℝ) ≤ T ^ 17 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_49552 17)
      have h_step_44214 : 0 ≤ G ^ 20 := by positivity
      calc 10 ^ 5 * G ^ 18 * (128 * S) ≤ 10 ^ 5 * G ^ 18 * (128 * (3 * G ^ 2)) := by gcongr
        _ = (384 * 10 ^ 5) * G ^ 20 := by ring
        _ ≤ T ^ 17 * G ^ 20 := mul_le_mul_of_nonneg_right h_step_12380 h_step_44214
        _ = (1 / T) * (1 / T) ^ 2 * (G * T) ^ 20 := by field_simp
        _ ≤ aux_sym_6595 * aux_sym_7858 ^ 2 * sc.ω.Λ := by
          have h1 : (1 / T) * (1 / T) ^ 2 ≤ aux_sym_6595 * aux_sym_7858 ^ 2 :=
            mul_le_mul h_step_30670 (pow_le_pow_left₀ h_step_6343.le h_step_47530 2) (by positivity)
              (h_step_6343.le.trans h_step_30670)
          exact mul_le_mul h1 h_step_34305 (by positivity) (mul_nonneg (h_step_6343.le.trans h_step_30670) (sq_nonneg _))
    have h_step_15732 : 0 ≤ G ^ 18 := by positivity
    linarith
  obtain ⟨y, z, hy, hz, -, -, -, h_step_50292⟩ := w.dist_le_lem_28 hx hx' aux_sym_6035 hRS hRS
  refine (h_step_50292 sc.ω K hK0).mono sc.ω h_step_29987 fun P _ hP => ?_
  obtain ⟨-, hP2⟩ := hP
  have h_step_22424 : 8 * S * K = (aux_sym_7858 / 2) ^ 2 := by rw [hK]; field_simp; ring
  rw [h_step_22424] at hP2
  have aux_sym_6653 : 0 ≤ dist y z := dist_nonneg
  have ha0 : 0 ≤ dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) := dist_nonneg
  have hc0 : 0 ≤ aux_sym_7858 / 2 := by linarith
  have hsq : dist y z ^ 2 ≤ (dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) + aux_sym_7858 / 2) ^ 2 := by
    nlinarith [mul_nonneg ha0 hc0]
  have hyz : dist y z ≤ dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) + aux_sym_7858 / 2 := by
    by_contra hcon
    push_neg at hcon
    have h := mul_self_lt_mul_self (add_nonneg ha0 hc0) hcon
    rw [← sq, ← sq] at h
    linarith
  have hr1 := w.dist_le_lem_162 P y x
  have aux_sym_4352 := w.dist_le_lem_162 P z x'
  have h4 := dist_triangle4 x y z x'
  have h_step_31270 := dist_triangle4 (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x') (w.A.auxDef_6224 P z)
  have c1 : dist x y = dist y x := dist_comm _ _
  have c2 : dist (w.A.auxDef_6224 P x') (w.A.auxDef_6224 P z) = dist (w.A.auxDef_6224 P z) (w.A.auxDef_6224 P x') := dist_comm _ _
  have aux_sym_4725 : 2 / T = 2 * (1 / T) := by ring
  have aux_sym_10143 : 16 / T = 16 * (1 / T) := by ring
  linarith

end aux_sym_10207.aux_sym_86.AuxNs4458
