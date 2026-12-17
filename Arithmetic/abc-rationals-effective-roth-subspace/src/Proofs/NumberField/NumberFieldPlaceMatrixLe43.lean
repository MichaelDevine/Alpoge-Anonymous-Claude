import Proofs.NumberField.NumberFieldPlaceMatrix50
import Proofs.NumberField.NumberFieldPlaceFinrankLe83
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe53
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField aux_sym_5167


private theorem exp_le_lem_150 {a b : ℝ} (h : b ≤ a) : Real.exp a + Real.exp b ≤ Real.exp (a +
    1) := by
  have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem exp_le_lem_89 {a b : ℝ} (h : b ≤ a - 1) :
    Real.exp (a - 1) ≤ Real.exp a - Real.exp b := by
  have h1 : Real.exp b ≤ Real.exp (a - 1) := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (a - 1)]

section AuxNs2209
variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_1575 {x : 𝓞 F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp R) : aux_sym_349.aux_sym_2211 x ≤ R := by
  have hh : house (x : F) ≤ Real.exp R := by
    show ‖canonicalEmbedding F (x : F)‖ ≤ Real.exp R
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  show Real.log (max 1 (house (x : F))) ≤ R
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hR) hh

omit [NumberField F] in
private theorem eq_of_place_lem_25 (v : InfinitePlace F) (a b : 𝓞 F) :
    v ((a * b : 𝓞 F) : F) = v (a : F) * v (b : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]

omit [NumberField F] in
private theorem le_of_place_lem_63 (v : InfinitePlace F) (a b : F) : v a - v b ≤ v (a + b) := by
  have h : v (a + b + -b) ≤ v (a + b) + v (-b) := v.1.add_le _ _
  have hn : v (-b) = v b := v.1.map_neg b
  rw [add_neg_cancel_right, hn] at h
  linarith

private theorem le_of_matrix_lem_28 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ matrixISupDef_3 B :=
  le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) f
    (le_ciSup_of_le (Finite.bddAbove_range _) i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Finite.bddAbove_range _) j)))

omit [NumberField F] in
private theorem det_le_of_place_matrix_lem {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H :
    ℝ}
    (hM : ∀ i j, w (M i j : F) ≤ H) : w (M.det : F) ≤ (N.factorial : ℝ) * H ^ N := by
  have h := Matrix.det_le (abv := w.1) (A := (algebraMap (𝓞 F) F).mapMatrix M) (x := H)
    (fun i j => hM i j)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

omit [NumberField F] in
private theorem matrix_le_of_place_lem {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞
    F)) {H : ℝ}
    (hH : 1 ≤ H) (hM : ∀ i j, w (M i j : F) ≤ H) (i j : Fin N) :
    w (M.adjugate i j : F) ≤ (N.factorial : ℝ) * H ^ N := by
  rw [Matrix.adjugate_apply]
  refine det_le_of_place_matrix_lem w _ (fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using hH
    · simpa using (zero_le_one.trans hH)
  · exact hM k l

omit [NumberField F] in
private theorem exp_le_of_place_matrix_lem {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i : Fin N)
    (v : InfinitePlace F) (x : Fin N → 𝓞 F) {H R : ℝ} (hH : 0 ≤ H) (hB : ∀ j, v (B f i j : F) ≤ H)
    (hx : ∀ j, v (x j : F) ≤ Real.exp R) :
    v (sumDef_149 B f i fun j => (x j : F)) ≤ N * H * Real.exp R := by
  unfold sumDef_149
  calc v (∑ j : Fin N, ((B f i j : 𝓞 F) : F) * (x j : F))
      ≤ ∑ j : Fin N, v (((B f i j : 𝓞 F) : F) * (x j : F)) := v.1.sum_le _ _
    _ ≤ ∑ _j : Fin N, H * Real.exp R := Finset.sum_le_sum fun j _ => by
        rw [map_mul]
        exact mul_le_mul (hB j) (hx j) (apply_nonneg _ _) hH
    _ = N * H * Real.exp R := by simp [mul_assoc]

private theorem exp_log_le_of_place_lem {d N : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) (hM : M.det ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (h_step_36310 : ∀ (v : InfinitePlace F) i j, v (M i j : F) ≤ H) (x : Fin N → 𝓞 F) {R : ℝ}
    (hx : ∀ i, w ((∑ k, M i k * x k : 𝓞 F) : F) ≤ Real.exp R) (j : Fin N) :
    w (x j : F) ≤
      Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log ((N.factorial : ℝ) * H ^ N)) := by
  obtain ⟨P, h_step_45036⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * H ^ N := ⟨_, rfl⟩
  rw [← h_step_45036]
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have hN : 0 < N := Fin.pos j
  have h_step_42370 : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : 1 ≤ P := h_step_45036 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have aux_sym_6395 : ∀ v : InfinitePlace F, v (M.det : F) ≤ Real.exp (Real.log P) := fun v => by
    rw [Real.exp_log hP0, h_step_45036]
    exact det_le_of_place_matrix_lem v M (h_step_36310 v)
  have hlh : aux_sym_349.aux_sym_2211 M.det ≤ Real.log P := aux_le_lem_1575 (Real.log_nonneg hP1) aux_sym_6395
  have aux_sym_8976 := (aux_lem_16338 d F hd M.det).2 hM w
  have h_step_5008 : 0 < w (M.det : F) := by
    rw [InfinitePlace.pos_iff]
    exact_mod_cast hM
  have h_step_9730 : Real.exp (-((d : ℝ) * Real.log P)) ≤ w (M.det : F) := by
    rw [← Real.exp_log h_step_5008, Real.exp_le_exp]
    have h1 : ((d : ℝ) - 1) * aux_sym_349.aux_sym_2211 M.det ≤ ((d : ℝ) - 1) * Real.log P :=
      mul_le_mul_of_nonneg_left hlh (by linarith)
    nlinarith [Real.log_nonneg hP1]
  have aux_sym_8526 : M.det * x j = ∑ i, M.adjugate j i * ∑ k, M i k * x k := by
    have h : M.adjugate.mulVec (M.mulVec x) = M.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have aux_sym_10764 : w (M.det : F) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) := by
    rw [← eq_of_place_lem_25, aux_sym_8526]
    calc w ((∑ i, M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)
        = w (∑ i, ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)) := by
          simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
      _ ≤ ∑ i, w ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin N, P * Real.exp R := Finset.sum_le_sum fun i _ => by
          rw [eq_of_place_lem_25, h_step_45036]
          exact mul_le_mul (matrix_le_of_place_lem w M hH (h_step_36310 w) j i) (hx i) (apply_nonneg _ _)
            (by rw [← h_step_45036]; exact hP0.le)
      _ = (N : ℝ) * (P * Real.exp R) := by simp
  have h1 : Real.exp (-((d : ℝ) * Real.log P)) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) :=
    (mul_le_mul_of_nonneg_right h_step_9730 (apply_nonneg _ _)).trans aux_sym_10764
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  calc w (x j : F) ≤ Real.exp ((d : ℝ) * Real.log P) * ((N : ℝ) * (P * Real.exp R)) := h1
    _ = Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log P) := by
      rw [show ((d : ℝ) + 1) * Real.log P = (d : ℝ) * Real.log P + Real.log P by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log h_step_42370]
      ring

omit [NumberField F] in
private theorem eq_of_place_lem_59 (v : InfinitePlace F) (S θ : 𝓞 F) (k : ℕ) :
    v ((S ^ k * θ : 𝓞 F) : F) = v (S : F) ^ k * v (θ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]

omit [NumberField F] in
private theorem sum_eq_lem_220 {d : ℕ} (s : Fin d → 𝓞 F) : ((∑ ρ, s ρ : 𝓞 F) : F) = ∑ ρ, (s ρ :
    F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]

end AuxNs2209

set_option maxHeartbeats 1000000 in
theorem aux_lem_22359 (hC : numberFieldPlaceFinrankDef_37) : numberFieldPlaceMatrixDef_8 aux_decl_705 := by
  intro N q d t u hN F _ _ hd B hB h_step_14247 y _hy c J hc1 aux_sym_514 hL aux_sym_5952
  classical
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have h_step_42370 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_7190 : (0 : ℝ) < N := by linarith
  have h_step_6656 : 1 ≤ matrixISupDef_3 B := le_max_left _ _
  have h_step_8519 : 0 < matrixISupDef_3 B := lt_of_lt_of_le one_pos h_step_6656
  have hdisc : 1 ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h_step_41001 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hdisc
  have h_step_39491 : 0 ≤ Real.log (matrixISupDef_3 B) := Real.log_nonneg h_step_6656
  have h_step_28323 : matrixLogDef_2 B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixISupDef_3 B) := rfl
  have h_step_23650 : 1 ≤ matrixLogDef_2 B := by linarith
  have h_step_26619 : numberFieldLogDef_27 F d = 16 * ((d : ℝ) + 1) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    simp [numberFieldLogDef_27, aux_sym_1329]
  have aux_sym_2382 : numberFieldLogDef_27 F d ≤ 16 * ((d : ℝ) + 1) ^ 2 * matrixLogDef_2 B := by
    rw [h_step_26619]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_step_5261 : 0 ≤ numberFieldLogDef_27 F d := by rw [h_step_26619]; positivity
  obtain ⟨P, h_step_45036⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * matrixISupDef_3 B ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := h_step_45036 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ h_step_6656)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have h_step_44732 : (N : ℝ) ≤ N * matrixLogDef_2 B := le_mul_of_one_le_right h_step_7190.le h_step_23650
  have h_step_23263 : (d : ℝ) ≤ d * matrixLogDef_2 B := le_mul_of_one_le_right (by linarith) h_step_23650
  have aux_sym_1137 : Real.log N ≤ N * matrixLogDef_2 B := by
    have := Real.log_le_sub_one_of_pos h_step_7190
    linarith
  have h_step_46027 : Real.log (matrixISupDef_3 B) ≤ matrixLogDef_2 B := by linarith
  have pd : Real.log d ≤ d * matrixLogDef_2 B := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  have h_step_660 : Real.log P ≤ ((N : ℝ) ^ 2 + N) * matrixLogDef_2 B := by
    have h_step_39703 : P ≤ ((N : ℝ) * matrixISupDef_3 B) ^ N := by
      rw [h_step_45036, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N) (pow_nonneg
          h_step_8519.le N)
    have h1 : Real.log P ≤ N * (Real.log N + Real.log (matrixISupDef_3 B)) := by
      calc Real.log P ≤ Real.log (((N : ℝ) * matrixISupDef_3 B) ^ N) := Real.log_le_log hP0 h_step_39703
        _ = N * (Real.log N + Real.log (matrixISupDef_3 B)) := by
          rw [Real.log_pow, Real.log_mul h_step_7190.ne' h_step_8519.ne']
    have h2 : Real.log N + Real.log (matrixISupDef_3 B) ≤ N * matrixLogDef_2 B + matrixLogDef_2 B := by linarith
    calc Real.log P ≤ N * (Real.log N + Real.log (matrixISupDef_3 B)) := h1
      _ ≤ N * (N * matrixLogDef_2 B + matrixLogDef_2 B) := mul_le_mul_of_nonneg_left h2 h_step_7190.le
      _ = ((N : ℝ) ^ 2 + N) * matrixLogDef_2 B := by ring
  have h_step_32110 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have h_step_13874 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h_step_47144 : 0 ≤ Real.log d := Real.log_nonneg hdR
  obtain ⟨Y, h_step_47949⟩ : ∃ Y : ℝ, Y = Real.log N + ((d : ℝ) + 1) * Real.log P := ⟨_, rfl⟩
  have h_step_33655 : 0 ≤ Y := by rw [h_step_47949]; positivity
  have aux_sym_9633 : Y ≤ (N + ((d : ℝ) + 1) * ((N : ℝ) ^ 2 + N)) * matrixLogDef_2 B := by
    have := mul_le_mul_of_nonneg_left h_step_660 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [h_step_47949]
    linarith
  obtain ⟨Z, h_step_28647⟩ : ∃ Z : ℝ, Z = (aux_decl_636 N d : ℝ) * matrixLogDef_2 B := ⟨_, rfl⟩
  have hsum : numberFieldLogDef_27 F d + Y + Real.log N + Real.log (matrixISupDef_3 B) + Real.log d + 2 ≤ Z := by
    have hW : (aux_decl_636 N d : ℝ) = 16 * ((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * N ^ 2 + ((d : ℝ) +
        1) * N +
        2 * N + d + 3 := by simp [aux_decl_636]
    rw [h_step_28647, hW]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  set e : ℝ := (aux_sym_9509 N q d t : ℝ) with he
  have he1 : 1 ≤ e := by
    have : 1 ≤ aux_sym_9509 N q d t := by
      unfold aux_sym_9509
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    rw [he]
    exact_mod_cast this
  have h_step_55576 : 8 * ((N : ℝ) + 1) * (e + 1) * Z ≤ J := by
    have hc : (aux_decl_705 N q d t u : ℝ) = 8 * ((N : ℝ) + 1) * (e + 1) * (aux_decl_636 N d : ℝ) := by
      simp [aux_decl_705, he]
    rw [hc] at aux_sym_5952
    rw [h_step_28647]
    linarith
  have h_step_39241 : 0 ≤ (N : ℝ) * e * Z := mul_nonneg (mul_nonneg h_step_7190.le (by linarith)) (by linarith)
  have h_step_6239 : 0 ≤ e * Z := mul_nonneg (by linarith) (by linarith)
  have h_step_25364 : 0 ≤ (N : ℝ) * Z := mul_nonneg h_step_7190.le (by linarith)
  have h_step_3943 : 8 * (N : ℝ) * Z ≤ J := by linarith
  have h_step_32586 : 2 * e * Z ≤ J := by linarith
  have h_step_1776 : Z ≤ J := by linarith
  have h_step_35628 : 0 ≤ J := by linarith
  have hδ : Z ≤ 1 / (2 * e) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have aux_sym_6035 : 0 ≤ 1 / (2 * e) := div_nonneg zero_le_one (by linarith)
  have h_step_11560 : Y ≤ 1 / (8 * (N : ℝ)) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show Y ≤ Z by linarith) (by linarith : (0 : ℝ) ≤ 8 * N)
    linarith

  set l : ℝ := (aux_sym_9521 N q t : ℝ) with hl
  set s : ℝ := (aux_decl_901 N q : ℝ) with hs
  set A : ℝ := (aux_sym_5748 N q d t : ℝ) with hA
  have h_step_25880 : A = 2 * d * N ^ 2 * (l + s) + 1 := by simp [hA, hl, hs, aux_sym_5748]
  have h_step_17229 : 0 ≤ l := Nat.cast_nonneg _
  have h_step_2184 : 4 ≤ s := by
    have : (4 : ℝ) ≤ (aux_decl_901 N q : ℝ) := by
      unfold aux_decl_901; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (aux_sym_949 N q), Nat.cast_nonneg (α := ℝ) (aux_decl_749 N q)]
    linarith
  have hg : ∀ w, sumDef_24 q t (c w) = l * ∑ i, c w i + N * s := fun w => rfl
  have h_step_49971 : ∀ w, ∑ i, c w i ≤ N := fun w => by
    calc ∑ i, c w i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hc1 w i
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h_step_12788 : ∀ w, -(2 * (d : ℝ) * N * N) ≤ ∑ i, c w i := fun w => by
    calc -(2 * (d : ℝ) * N * N) = ∑ _i : Fin N, -(2 * (d : ℝ) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i, c w i := Finset.sum_le_sum fun i _ => aux_sym_514 w i
  have fN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h_step_7501 : (N : ℝ) ^ 2 ≤ d * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdR
  have hN2 : (N : ℝ) ≤ 2 * d * N ^ 2 := by linarith
  have h_step_24959 : 0 ≤ (d : ℝ) * N ^ 2 := by positivity
  have h_step_21409 : (N : ℝ) * (l + s) ≤ 2 * d * N ^ 2 * (l + s) := mul_le_mul_of_nonneg_right hN2 (by
      linarith)
  have h_step_8977 : l * N ≤ l * (2 * d * N ^ 2) := mul_le_mul_of_nonneg_left hN2 h_step_17229
  have h_step_15422 : 4 * ((d : ℝ) * N ^ 2) ≤ (d : ℝ) * N ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left h_step_2184 h_step_24959
    linarith
  have h_step_20557 : 0 ≤ (d : ℝ) * N ^ 2 * l := mul_nonneg h_step_24959 h_step_17229
  have h_step_29023 : (d : ℝ) * N ≤ d * N ^ 2 := mul_le_mul_of_nonneg_left fN (by linarith)
  have h_step_38299 : 0 ≤ (N : ℝ) * s := mul_nonneg h_step_7190.le (by linarith)
  have hA1 : 1 ≤ A := by rw [h_step_25880]; linarith
  have aux_sym_10825 : ∀ w, 1 ≤ A - sumDef_24 q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (h_step_49971 w) h_step_17229
    rw [hg, h_step_25880]
    linarith
  have G2 : ∀ w, 1 ≤ A + sumDef_24 q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (h_step_12788 w) h_step_17229
    rw [hg, h_step_25880]
    linarith
  have aux_sym_8878 : ∀ w v, sumDef_24 q t (c w) - sumDef_24 q t (c v) ≤ 2 * A - 1 := fun w v => by
    have h1 := mul_le_mul_of_nonneg_left (h_step_49971 w) h_step_17229
    have h2 := mul_le_mul_of_nonneg_left (h_step_12788 v) h_step_17229
    rw [hg, hg, h_step_25880]
    linarith
  have aux_sym_2249 : ∀ w i, 2 ≤ 2 * A + c w i := fun w i => by
    have := aux_sym_514 w i
    rw [h_step_25880]
    linarith
  have h_step_38507 : ∀ w, J ≤ (A - sumDef_24 q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (aux_sym_10825 w)) h_step_35628
    linarith
  have h_step_34590 : ∀ w, J ≤ (A + sumDef_24 q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (G2 w)) h_step_35628
    linarith
  have h_step_48817 : ∀ w v, (sumDef_24 q t (c w) - sumDef_24 q t (c v)) * J ≤ (2 * A - 1) * J :=
    fun w v => mul_le_mul_of_nonneg_right (aux_sym_8878 w v) h_step_35628
  have h_step_28462 : ∀ w i, 2 * J ≤ (2 * A + c w i) * J := fun w i => mul_le_mul_of_nonneg_right (aux_sym_2249 w
      i) h_step_35628
  have h_step_37372 : J ≤ A * J := le_mul_of_one_le_left h_step_35628 hA1

  have hcard : Fintype.card (InfinitePlace F) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hd, ← InfinitePlace.sum_mult_eq, ← Finset.card_univ,
        Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨θ, h_step_23956⟩ := hC d F hd (fun w => Real.exp ((A - sumDef_24 q t (c w)) * J))
    (fun w => (Real.exp_pos _).le)
  have hθ : ∀ v : InfinitePlace F, |v (θ : F) - Real.exp ((A - sumDef_24 q t (c v)) * J)| ≤
      Real.exp (numberFieldLogDef_27 F d) := fun v => h_step_23956 v
  have h_step_9407 : ∀ ρ : Fin d, ∃ x : 𝓞 F, ∀ w : InfinitePlace F,
      |w (x : F) - (if num w = ρ then Real.exp (2 * A * J) else 0)| ≤ Real.exp (numberFieldLogDef_27 F d) :=
    fun ρ => hC d F hd _ (fun w => by split_ifs <;> positivity)
  choose h_step_4341 h_step_9407 using h_step_9407
  obtain ⟨ε, h_step_14735⟩ : ∃ ε : Fin d → 𝓞 F, ε = fun ρ => if ρ ∈ Set.range num then h_step_4341 ρ else 0 :=
    ⟨_, rfl⟩
  have h_step_12059 : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0 := fun ρ h => by rw [h_step_14735]; simp only [if_neg h]
  have aux_sym_3785 : ∀ v : InfinitePlace F, |v (ε (num v) : F) - Real.exp (2 * A * J)| ≤ Real.exp (numberFieldLogDef_27 F
      d) := fun v => by
    have h := h_step_9407 (num v) v
    rw [if_pos rfl] at h
    rw [h_step_14735]
    simp only [if_pos (Set.mem_range_self v)]
    exact h
  have hε0 : ∀ ρ (v : InfinitePlace F), num v ≠ ρ → v (ε ρ : F) ≤ Real.exp (numberFieldLogDef_27 F
      d) := fun ρ v h => by
    rw [h_step_14735]
    by_cases hρ : ρ ∈ Set.range num
    · simp only [if_pos hρ]
      have h2 := h_step_9407 ρ v
      rw [if_neg h, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h2
      exact h2
    · simp only [if_neg hρ, RingOfIntegers.coe_eq_algebraMap, map_zero]
      exact (Real.exp_pos _).le
  have h_step_42780 : numberFieldLogDef_27 F d + Real.log d + 2 ≤ 2 * A * J := by linarith
  have h_step_25353 : ∀ v : InfinitePlace F, v (ε (num v) : F) ≤ Real.exp (2 * A * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (aux_sym_3785 v)).1
    exact (by linarith : v (ε (num v) : F) ≤ Real.exp (2 * A * J) + Real.exp (numberFieldLogDef_27 F d)).trans
      (exp_le_lem_150 (by linarith))
  have h_step_18549 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 1) ≤ v (ε (num v) : F) := fun v => by
    have h := (abs_sub_le_iff.mp (aux_sym_3785 v)).2
    exact (exp_le_lem_89 (b := numberFieldLogDef_27 F d) (by linarith)).trans (by linarith)
  have h_step_37072 : ∀ ρ (v : InfinitePlace F), v (ε ρ : F) ≤ Real.exp (2 * A * J + 1) := fun ρ v => by
    by_cases h : num v = ρ
    · rw [← h]; exact h_step_25353 v
    · exact (hε0 ρ v h).trans (Real.exp_le_exp.mpr (by linarith))
  have h_step_52739 : ∀ v : InfinitePlace F, v (θ : F) ≤ Real.exp ((A - sumDef_24 q t (c v)) * J +
      1) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).1
    exact (by
        linarith : v (θ : F) ≤ Real.exp ((A - sumDef_24 q t (c v)) * J) + Real.exp (numberFieldLogDef_27 F d)).trans
      (exp_le_lem_150 (by linarith [h_step_38507 v]))
  have h_step_49648 : ∀ v : InfinitePlace F, Real.exp ((A - sumDef_24 q t (c v)) * J - 1) ≤ v (θ :
      F) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).2
    exact (exp_le_lem_89 (b := numberFieldLogDef_27 F d) (by linarith [h_step_38507 v])).trans (by linarith)
  have h_step_38876 : ∀ (v : InfinitePlace F) f i j, v (B f i j : F) ≤ matrixISupDef_3 B :=
    fun v f i j => (le_of_place_lem_76 _ v).trans (le_of_matrix_lem_28 B f i j)
  have aux_sym_10077 : ∀ f i b, ((∑ k, B f i k * y b k : 𝓞 F) : F) = sumDef_149 B f i (fun j => ((y b j : 𝓞 F)
      : F)) := by
    intro f i b
    simp only [sumDef_149, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
  have hyv : ∀ (v : InfinitePlace F) b j, v (y b j : F) ≤ Real.exp (J + Y) := fun v b j => by
    have h := exp_log_le_of_place_lem hd v (B (h_step_14247 v)) (hB (h_step_14247 v)) h_step_6656 (fun v' => h_step_38876 v' (h_step_14247 v)) (y b)
      (R := J) (fun i => by
        rw [aux_sym_10077]
        have := mul_le_mul_of_nonneg_right (hc1 v i) h_step_35628
        exact (hL v i b).trans (Real.exp_le_exp.mpr (by linarith))) j
    rw [← h_step_45036] at h
    exact h.trans (Real.exp_le_exp.mpr (by rw [h_step_47949]; linarith))
  have h_step_46321 : ∀ v : InfinitePlace F, v ((∑ ρ, ε ρ : 𝓞 F) : F) ≤ Real.exp (2 * A * J + 1 +
      Real.log d) := fun v => by
    rw [sum_eq_lem_220]
    calc v (∑ ρ, (ε ρ : F)) ≤ ∑ ρ, v (ε ρ : F) := v.1.sum_le _ _
      _ ≤ ∑ h_step_34143 : Fin d, Real.exp (2 * A * J + 1) := Finset.sum_le_sum fun ρ _ => h_step_37072 ρ v
      _ = Real.exp (2 * A * J + 1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_add (2 *
            A * J + 1),
          Real.exp_log (by linarith)]
        ring
  have h_step_3413 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 2) ≤ v ((∑ ρ, ε ρ : 𝓞 F) :
      F) := fun v => by
    rw [sum_eq_lem_220, ← Finset.add_sum_erase _ _ (Finset.mem_univ (num v))]
    have h_step_12352 : v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F)) ≤ Real.exp (numberFieldLogDef_27 F d + Real.log
        d) := by
      calc v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
          ≤ ∑ ρ ∈ Finset.univ.erase (num v), v (ε ρ : F) := v.1.sum_le _ _
        _ ≤ ∑ h_step_34143 ∈ Finset.univ.erase (num v), Real.exp (numberFieldLogDef_27 F d) :=
            Finset.sum_le_sum fun ρ hρ => hε0 ρ v (Finset.ne_of_mem_erase hρ).symm
        _ ≤ d * Real.exp (numberFieldLogDef_27 F d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := num v)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ = Real.exp (numberFieldLogDef_27 F d + Real.log d) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have h3 := le_of_place_lem_63 v (ε (num v) : F) (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
    have h4 := exp_le_lem_89 (a := 2 * A * J - 1) (b := numberFieldLogDef_27 F d + Real.log d) (by
        linarith)
    rw [show 2 * A * J - 1 - 1 = 2 * A * J - 2 by ring] at h4
    linarith [h_step_18549 v]

  have h_step_30256 : ∀ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ : 𝓞 F) : F) =
      v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ aux_sym_9509 N q d t * v (θ : F) := fun v => eq_of_place_lem_59 v _ _ _
  have h_step_23176 : ∀ v : InfinitePlace F, 0 < v (((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ : 𝓞 F) :
      F) := fun v => by
    rw [h_step_30256]
    exact mul_pos (pow_pos ((Real.exp_pos _).trans_le (h_step_3413 v)) _)
      ((Real.exp_pos _).trans_le (h_step_49648 v))
  refine ⟨num, ε, θ, ⟨num.injective, h_step_12059, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro b i
    refine aux_le_lem_1575 (mul_nonneg (by positivity) h_step_35628) fun v => (hyv v b i).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    intro ρ
    refine aux_le_lem_1575 (mul_nonneg (by linarith) h_step_35628) fun v => (h_step_37072 ρ v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    refine aux_le_lem_1575 (mul_nonneg (by linarith) h_step_35628) fun v => (h_step_52739 v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [h_step_34590 v])
  ·
    intro w i b
    refine aux_le_lem_1575 (mul_nonneg (by linarith [aux_sym_2249 w i]) h_step_35628) fun v => ?_
    rw [eq_of_place_lem_25, aux_sym_10077]
    by_cases aux_sym_6589 : v = w
    · subst aux_sym_6589
      calc v (ε (num v) : F) * v (sumDef_149 B (h_step_14247 v) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (2 * A * J + 1) * Real.exp (c v i * J) :=
            mul_le_mul (h_step_25353 v) (hL v i b) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have aux_sym_8036 : num v ≠ num w := fun h => aux_sym_6589 (num.injective h)
      calc v (ε (num w) : F) * v (sumDef_149 B (h_step_14247 w) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (numberFieldLogDef_27 F d) * ((N : ℝ) * matrixISupDef_3 B * Real.exp (J + Y)) :=
            mul_le_mul (hε0 _ v aux_sym_8036)
              (exp_le_of_place_matrix_lem B (h_step_14247 w) i v (y b) h_step_8519.le (fun j => h_step_38876 v _ i j) (fun j => hyv v b
                  j))
              (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (numberFieldLogDef_27 F d + Real.log N + Real.log (matrixISupDef_3 B) + (J + Y)) := by
            simp only [Real.exp_add, Real.exp_log h_step_7190, Real.exp_log h_step_8519]; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h_step_28462 w i])
  ·
    intro w
    refine aux_le_lem_1575 (mul_nonneg (by linarith [aux_sym_10825 w]) h_step_35628) fun v => ?_
    rw [eq_of_place_lem_25]
    by_cases aux_sym_6589 : v = w
    · subst aux_sym_6589
      calc v (ε (num v) : F) * v (θ : F)
          ≤ Real.exp (2 * A * J + 1) * Real.exp ((A - sumDef_24 q t (c v)) * J + 1) :=
            mul_le_mul (h_step_25353 v) (h_step_52739 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have aux_sym_8036 : num v ≠ num w := fun h => aux_sym_6589 (num.injective h)
      calc v (ε (num w) : F) * v (θ : F)
          ≤ Real.exp (numberFieldLogDef_27 F d) * Real.exp ((A - sumDef_24 q t (c v)) * J + 1) :=
            mul_le_mul (hε0 _ v aux_sym_8036) (h_step_52739 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [h_step_48817 w v]
  ·
    have hee : 1 / (2 * e) * e = 1 / 2 := by field_simp
    have h_step_13277 : 1 / (2 * e) * e * J = J / 2 := by rw [hee]; ring
    have h_step_40286 : e * (1 + Real.log d) ≤ e * Z := mul_le_mul_of_nonneg_left (by linarith) (by
        linarith)
    refine aux_le_lem_1575 (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by
        linarith))
      h_step_35628) fun v => ?_
    rw [h_step_30256]
    have h_step_14488 : v (θ : F) ≤ Real.exp (2 * A * J) :=
      (h_step_52739 v).trans (Real.exp_le_exp.mpr (by linarith [h_step_34590 v]))
    calc v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ aux_sym_9509 N q d t * v (θ : F)
        ≤ Real.exp (2 * A * J + 1 + Real.log d) ^ aux_sym_9509 N q d t * Real.exp (2 * A * J) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (h_step_46321 v) _) h_step_14488 (apply_nonneg _ _)
            (by positivity)
      _ = Real.exp (e * (2 * A * J + 1 + Real.log d) + 2 * A * J) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  ·
    intro h0
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos := h_step_23176 v
    rw [h0] at hpos
    simp at hpos

  ·
    have hnorm : |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) : ℝ)| =
        ∏ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ : 𝓞 F) : F) ^ v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
    have h_step_9234 : ∀ v : InfinitePlace F, (2 * A * J - 2) * e + ((A - sumDef_24 q t (c v)) * J - 1) ≤
        Real.log (v (((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ : 𝓞 F) : F)) := fun v => by
      have hs0 := (Real.exp_pos _).trans_le (h_step_3413 v)
      have h_step_54337 := (Real.exp_pos _).trans_le (h_step_49648 v)
      rw [h_step_30256, Real.log_mul (pow_pos hs0 _).ne' h_step_54337.ne', Real.log_pow, ← he]
      have h1 : 2 * A * J - 2 ≤ Real.log (v ((∑ ρ, ε ρ : 𝓞 F) : F)) :=
        (Real.le_log_iff_exp_le hs0).mpr (h_step_3413 v)
      have h2 : (A - sumDef_24 q t (c v)) * J - 1 ≤ Real.log (v (θ : F)) :=
        (Real.le_log_iff_exp_le h_step_54337).mpr (h_step_49648 v)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ e)
      linarith
    have h_step_5457 : (∑ v : InfinitePlace F, (v.mult : ℝ)) = d := by
      rw [← hd]
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - sumDef_24 q t (c
        v)) * J - 1))
        = ((2 * A * J - 2) * e + A * J - 1 - N * s * J) * ∑ v : InfinitePlace F, (v.mult : ℝ)
          - l * J * ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * c v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hg]
      ring
    have h_step_42711 : 2 * e + 1 ≤ J := by
      have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ 2 * e)
      linarith
    have h_step_11957 : (d : ℝ) * (2 * e + 1) ≤ d * J := mul_le_mul_of_nonneg_left h_step_42711 (by linarith)
    rw [hnorm, Real.log_prod (fun v _ => (pow_pos (h_step_23176 v) _).ne')]
    simp only [Real.log_pow]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - sumDef_24 q t (c v))
           * J - 1)) := by
          rw [hsplit, h_step_5457]; linarith
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_step_9234 v) (Nat.cast_nonneg _)

theorem aux_lem_3617 : numberFieldPlaceMatrixDef_8 aux_decl_705 :=
  aux_lem_22359 aux_lem_16487

end aux_sym_4781.AuxNs4098
