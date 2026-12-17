module

public import Proofs.Weierstrass.WeierstrassGaloisNumberField36

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve
open scoped NNReal

section Algebra

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] (W : WeierstrassCurve L)

private noncomputable def auxDef_14106 (R : W.toAffine.Point) : L :=
  12 * R.xRep 0 + W.b₂ * R.xRep 1

private noncomputable def auxDef_5520 (R : W.toAffine.Point) : L :=
  R.xRep 1 / auxDef_14106 W R

private def auxDef_5577 (s t u : L) : L :=
  s ^ 2 + 6 * W.c₄ * s * u + 8 * W.c₆ * t * u + 9 * W.c₄ ^ 2 * u ^ 2

private def auxDef_9673 (s t u : L) : L :=
  2 * t * s - 6 * W.c₄ * t * u - 8 * W.c₆ * u ^ 2

private def auxDef_9855 (s t u : L) : L :=
  t ^ 2 - 4 * s * u

private lemma aux_ne_zero_lem_528 (P Q : W.toAffine.Point) : ∃ μ : L, μ ≠ 0 ∧
    μ * (auxDef_14106 W (P + Q) * auxDef_14106 W (P - Q)) =
      auxDef_5577 W (auxDef_14106 W P * auxDef_14106 W Q)
        (auxDef_14106 W P * Q.xRep 1 + P.xRep 1 * auxDef_14106 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * (auxDef_14106 W (P + Q) * (P - Q).xRep 1 + (P + Q).xRep 1 * auxDef_14106 W (P - Q)) =
      auxDef_9673 W (auxDef_14106 W P * auxDef_14106 W Q)
        (auxDef_14106 W P * Q.xRep 1 + P.xRep 1 * auxDef_14106 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * ((P + Q).xRep 1 * (P - Q).xRep 1) =
      auxDef_9855 (auxDef_14106 W P * auxDef_14106 W Q)
        (auxDef_14106 W P * Q.xRep 1 + P.xRep 1 * auxDef_14106 W Q) (P.xRep 1 * Q.xRep 1) := by
  obtain ⟨τ, hτ, h⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Affine.Point.sym2x_eq, addSubMap, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_sub,
    map_pow, MvPolynomial.eval_X, map_mul, MvPolynomial.eval_C, Matrix.cons_val,
    Matrix.cons_val_one, map_add] at h0 h1 h2
  refine ⟨144 * τ, mul_ne_zero (by norm_num) hτ, ?_, ?_, ?_⟩
  · simp only [auxDef_14106, auxDef_5577, c₄, c₆]
    linear_combination 144 * (144 * h0 + 12 * W.b₂ * h1 + W.b₂ ^ 2 * h2) -
      5184 * (P.xRep 1 * Q.xRep 1) ^ 2 * W.b_relation
  · simp only [auxDef_14106, auxDef_9673, c₄, c₆]
    linear_combination 144 * (12 * h1 + 2 * W.b₂ * h2)
  · simp only [auxDef_14106, auxDef_9855]
    linear_combination 144 * h2

end Algebra

section AuxNs5445

variable {L : Type*} [Field L] {W : WeierstrassCurve L} {f : AbsoluteValue L ℝ}

private lemma aux_le_lem_3268 (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a + b) ≤ c :=
  (hf a b).trans (max_le ha hb)

private lemma aux_le_lem_9240 (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a - b) ≤ c := by
  rw [sub_eq_add_neg]
  exact aux_le_lem_3268 hf ha (by rwa [map_neg_eq_map])

private lemma aux_le_lem_1726 (hf : IsNonarchimedean f) (n : ℕ) : f n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact aux_le_lem_3268 hf ih (by simp)

private lemma aux_le_lem_2794 (hf : IsNonarchimedean f) (n : ℕ) [n.AtLeastTwo] :
    f (OfNat.ofNat n : L) ≤ 1 := by
  exact aux_le_lem_1726 hf n

private lemma aux_ne_zero_lem_935 [CharZero L] [DecidableEq L] (hf : IsNonarchimedean f) {ρ e : ℝ}
    (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (aux_sym_10106 : f W.c₆ ≤ ρ ^ 6) (he : ρ ^ 2 * e < 1)
    {R Q : W.toAffine.Point} (hR : auxDef_14106 W R ≠ 0) (hQ : auxDef_14106 W Q ≠ 0)
    (h_step_52087 : f (auxDef_5520 W R) ≤ e) (hQe : f (auxDef_5520 W Q) ≤ e) :
    auxDef_14106 W (R + Q) ≠ 0 ∧ auxDef_14106 W (R - Q) ≠ 0 ∧
      f (auxDef_5520 W (R + Q) + auxDef_5520 W (R - Q) -
        2 * (auxDef_5520 W R + auxDef_5520 W Q)) ≤ ρ ^ 4 * e ^ 3 := by
  obtain ⟨μ, hμ, h0, h1, -⟩ := aux_ne_zero_lem_528 W R Q
  have h_step_33415 : R.xRep 1 = auxDef_5520 W R * auxDef_14106 W R := (div_mul_cancel₀ _ hR).symm
  have hQx : Q.xRep 1 = auxDef_5520 W Q * auxDef_14106 W Q := (div_mul_cancel₀ _ hQ).symm
  rw [h_step_33415, hQx] at h0 h1
  set a := auxDef_14106 W R
  set b := auxDef_14106 W Q
  set h_step_54230 := auxDef_5520 W R
  set h_step_26348 := auxDef_5520 W Q
  set S := h_step_54230 + h_step_26348 with hS
  set T := h_step_54230 * h_step_26348 with hT
  set aux_sym_6713 := 1 + 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 with hg0
  set g1 := 2 * S - 6 * W.c₄ * S * T - 8 * W.c₆ * T ^ 2 with hg1
  have e0 : μ * (auxDef_14106 W (R + Q) * auxDef_14106 W (R - Q)) = (a * b) ^ 2 * aux_sym_6713 := by
    rw [h0]; simp only [auxDef_5577, hg0, hS, hT]; ring
  have e1 : μ * (auxDef_14106 W (R + Q) * (R - Q).xRep 1 + (R + Q).xRep 1 * auxDef_14106 W (R - Q)) =
      (a * b) ^ 2 * g1 := by
    rw [h1]; simp only [auxDef_9673, hg1, hS, hT]; ring
  have he0 : 0 ≤ e := (AbsoluteValue.nonneg _ _).trans h_step_52087
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have aux_sym_5059 : f S ≤ e := aux_le_lem_3268 hf h_step_52087 hQe
  have aux_sym_3610 : f T ≤ e ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul h_step_52087 hQe (AbsoluteValue.nonneg _ _) he0
  have aux_sym_9157 := AbsoluteValue.nonneg f W.c₄
  have aux_sym_2362 := AbsoluteValue.nonneg f W.c₆
  have h_step_31039 := AbsoluteValue.nonneg f S
  have aux_sym_8477 := AbsoluteValue.nonneg f T
  have hr1 : ρ ^ 2 * e ≤ 1 := he.le
  have t1 : f (6 * W.c₄ * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul]
    calc f 6 * f W.c₄ * f T ≤ 1 * ρ ^ 4 * e ^ 2 := by
          gcongr
          exact aux_le_lem_2794 hf 6
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr
      _ = ρ ^ 2 * e := mul_one _
  have t2 : f (8 * W.c₆ * S * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_mul]
    calc f 8 * f W.c₆ * f S * f T ≤ 1 * ρ ^ 6 * e * e ^ 2 := by
          gcongr
          exact aux_le_lem_2794 hf 8
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have aux_sym_9222 : f (9 * W.c₄ ^ 2 * T ^ 2) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_pow, map_pow]
    calc f 9 * f W.c₄ ^ 2 * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * (e ^ 2) ^ 2 := by
          gcongr
          exact aux_le_lem_2794 hf 9
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 3 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have h_step_35087 : f (aux_sym_6713 - 1) ≤ ρ ^ 2 * e := by
    have : aux_sym_6713 - 1 = 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 := by
      rw [hg0]; ring
    rw [this]
    exact aux_le_lem_3268 hf (aux_le_lem_3268 hf t1 t2) aux_sym_9222
  have h_step_23233 : 1 ≤ f aux_sym_6713 := by
    by_contra hlt
    rw [not_le] at hlt
    have : f (aux_sym_6713 - (aux_sym_6713 - 1)) ≤ max (f aux_sym_6713) (ρ ^ 2 * e) :=
      aux_le_lem_9240 hf (le_max_left _ _) (h_step_35087.trans (le_max_right _ _))
    rw [sub_sub_cancel, map_one] at this
    exact absurd this (not_le.mpr (max_lt hlt he))
  have h_step_24396 : aux_sym_6713 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_23233
    linarith
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hR hQ)
  have aux_sym_8200 : auxDef_14106 W (R + Q) * auxDef_14106 W (R - Q) ≠ 0 := by
    intro h
    rw [h, mul_zero] at e0
    exact mul_ne_zero hab h_step_24396 e0.symm
  have h_step_1239 := left_ne_zero_of_mul aux_sym_8200
  have h_step_38562 := right_ne_zero_of_mul aux_sym_8200
  refine ⟨h_step_1239, h_step_38562, ?_⟩
  have h_step_2030 : (auxDef_5520 W (R + Q) + auxDef_5520 W (R - Q)) * aux_sym_6713 = g1 := by
    have h' : (auxDef_5520 W (R + Q) + auxDef_5520 W (R - Q)) * ((a * b) ^ 2 * aux_sym_6713) =
        (a * b) ^ 2 * g1 := by
      rw [← e0, ← e1]
      simp only [auxDef_5520]
      field_simp
      ring
    have h'' : (a * b) ^ 2 * ((auxDef_5520 W (R + Q) + auxDef_5520 W (R - Q)) * aux_sym_6713) =
        (a * b) ^ 2 * g1 := by
      rw [← h']; ring
    exact mul_left_cancel₀ hab h''
  have hdiff : auxDef_5520 W (R + Q) + auxDef_5520 W (R - Q) - 2 * (h_step_54230 + h_step_26348) =
      (g1 - 2 * S * aux_sym_6713) / aux_sym_6713 := by
    rw [eq_div_iff h_step_24396, sub_mul, h_step_2030]
  have hnum : g1 - 2 * S * aux_sym_6713 = -(18 * W.c₄ * S * T) - 8 * W.c₆ * T ^ 2 -
      16 * W.c₆ * S ^ 2 * T - 18 * W.c₄ ^ 2 * S * T ^ 2 := by
    rw [hg0, hg1]; ring
  have u1 : f (18 * W.c₄ * S * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul]
    calc f 18 * f W.c₄ * f S * f T ≤ 1 * ρ ^ 4 * e * e ^ 2 := by
          gcongr
          exact aux_le_lem_2794 hf 18
      _ = ρ ^ 4 * e ^ 3 := by ring
  have aux_sym_8753 : f (8 * W.c₆ * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_pow]
    calc f 8 * f W.c₆ * f T ^ 2 ≤ 1 * ρ ^ 6 * (e ^ 2) ^ 2 := by
          gcongr
          exact aux_le_lem_2794 hf 8
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have aux_sym_10939 : f (16 * W.c₆ * S ^ 2 * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow]
    calc f 16 * f W.c₆ * f S ^ 2 * f T ≤ 1 * ρ ^ 6 * e ^ 2 * e ^ 2 := by
          gcongr
          exact aux_le_lem_2794 hf 16
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have u4 : f (18 * W.c₄ ^ 2 * S * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc f 18 * f W.c₄ ^ 2 * f S * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * e * (e ^ 2) ^ 2 := by
          gcongr
          exact aux_le_lem_2794 hf 18
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have h_step_17260 : f (g1 - 2 * S * aux_sym_6713) ≤ ρ ^ 4 * e ^ 3 := by
    rw [hnum]
    refine aux_le_lem_9240 hf (aux_le_lem_9240 hf (aux_le_lem_9240 hf ?_ aux_sym_8753) aux_sym_10939) u4
    rwa [map_neg_eq_map]
  rw [hdiff, map_div₀]
  calc f (g1 - 2 * S * aux_sym_6713) / f aux_sym_6713 ≤ f (g1 - 2 * S * aux_sym_6713) / 1 := by
        gcongr
    _ ≤ ρ ^ 4 * e ^ 3 := by rw [div_one]; exact h_step_17260

end AuxNs5445

section h_step_26813

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] {W : WeierstrassCurve L}
  {f : AbsoluteValue L ℝ}

private lemma aux_ne_zero_lem_44 (hf : IsNonarchimedean f) {ρ : ℝ} (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (aux_sym_10106 : f W.c₆ ≤ ρ ^ 6) {P : W.toAffine.Point}
    (hP : auxDef_14106 W P ≠ 0) (hPs : ρ ^ 2 * f (auxDef_5520 W P) < 1) (n : ℕ) :
    auxDef_14106 W (n • P) ≠ 0 ∧
      f (auxDef_5520 W (n • P) - (n : L) ^ 2 * auxDef_5520 W P) ≤
        ρ ^ 4 * f (auxDef_5520 W P) ^ 3 := by
  set e := f (auxDef_5520 W P) with he
  have he0 : 0 ≤ e := AbsoluteValue.nonneg _ _
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have small : ∀ (R : W.toAffine.Point) (k : ℕ),
      f (auxDef_5520 W R - (k : L) ^ 2 * auxDef_5520 W P) ≤ ρ ^ 4 * e ^ 3 →
        f (auxDef_5520 W R) ≤ e := by
    intro R k hR
    have hsplit : auxDef_5520 W R = (auxDef_5520 W R - (k : L) ^ 2 * auxDef_5520 W P) +
        (k : L) ^ 2 * auxDef_5520 W P := by ring
    rw [hsplit]
    refine aux_le_lem_3268 hf (hR.trans ?_) ?_
    · calc ρ ^ 4 * e ^ 3 = e * (ρ ^ 2 * e) ^ 2 := by ring
        _ ≤ e * 1 := by gcongr; exact pow_le_one₀ hr0 hPs.le
        _ = e := mul_one e
    · rw [map_mul, map_pow, ← he]
      calc f (k : L) ^ 2 * e ≤ 1 * e := by
            gcongr
            exact pow_le_one₀ (AbsoluteValue.nonneg _ _) (aux_le_lem_1726 hf k)
        _ = e := one_mul e
  have pair : ∀ k : ℕ, (auxDef_14106 W (k • P) ≠ 0 ∧
      f (auxDef_5520 W (k • P) - (k : L) ^ 2 * auxDef_5520 W P) ≤ ρ ^ 4 * e ^ 3) ∧
      (auxDef_14106 W ((k + 1) • P) ≠ 0 ∧
      f (auxDef_5520 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * auxDef_5520 W P) ≤
        ρ ^ 4 * e ^ 3) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [auxDef_14106]
      · have h0 : auxDef_5520 W ((0 : ℕ) • P) - ((0 : ℕ) : L) ^ 2 * auxDef_5520 W P = 0 := by
          simp [auxDef_5520]
        rw [h0, map_zero]
        positivity
      · simpa using hP
      · have h1 : auxDef_5520 W ((0 + 1 : ℕ) • P) - ((0 + 1 : ℕ) : L) ^ 2 * auxDef_5520 W P =
            0 := by
          simp
        rw [h1, map_zero]
        positivity
    | succ k ih =>
      obtain ⟨⟨-, hk⟩, ⟨h_step_23066, aux_sym_6640⟩⟩ := ih
      refine ⟨⟨h_step_23066, aux_sym_6640⟩, ?_⟩
      obtain ⟨h_step_1239, -, hE⟩ :=
        aux_ne_zero_lem_935 hf hρ h4 aux_sym_10106 hPs (R := (k + 1) • P) (Q := P) h_step_23066 hP
        (small _ _ aux_sym_6640) le_rfl
      have e1 : (k + 1) • P + P = (k + 1 + 1) • P := (succ_nsmul P (k + 1)).symm
      have e2 : (k + 1) • P - P = k • P := by rw [succ_nsmul, add_sub_cancel_right]
      rw [e1, e2] at hE
      rw [e1] at h_step_1239
      refine ⟨h_step_1239, ?_⟩
      have hsplit :
          auxDef_5520 W ((k + 1 + 1) • P) - ((k + 1 + 1 : ℕ) : L) ^ 2 * auxDef_5520 W P =
          (auxDef_5520 W ((k + 1 + 1) • P) + auxDef_5520 W (k • P) -
            2 * (auxDef_5520 W ((k + 1) • P) + auxDef_5520 W P)) -
          (auxDef_5520 W (k • P) - (k : L) ^ 2 * auxDef_5520 W P) +
          2 * (auxDef_5520 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * auxDef_5520 W P) := by
        push_cast
        ring
      rw [hsplit]
      refine aux_le_lem_3268 hf (aux_le_lem_9240 hf hE hk) ?_
      rw [map_mul]
      calc f 2 * f (auxDef_5520 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * auxDef_5520 W P) ≤
            1 * (ρ ^ 4 * e ^ 3) := by
            gcongr
            exact aux_le_lem_2794 hf 2
        _ = ρ ^ 4 * e ^ 3 := one_mul _
  exact (pair n).1

end h_step_26813

section aux_sym_9762

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private noncomputable def nnrealDef_148 : AbsoluteValue L ℝ :=
  w.adicAbv (show (1 : ℝ≥0) < 2 by norm_num)

private lemma aux_lem_24165 : IsNonarchimedean (nnrealDef_148 w) :=
  w.isNonarchimedean_adicAbv _

private lemma aux_iff_lem_45 (a b : L) :
    w.valuation L a ≤ w.valuation L b ↔ nnrealDef_148 w a ≤ nnrealDef_148 w b := by
  change _ ↔ (w.adicAbvDef _ a : ℝ) ≤ (w.adicAbvDef _ b : ℝ)
  rw [NNReal.coe_le_coe, HeightOneSpectrum.adicAbvDef, HeightOneSpectrum.adicAbvDef]
  exact ((WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).le_iff_le).symm

private lemma aux_eq_lem_14928 {a : L} (ha : w.valuation L a = 1) : nnrealDef_148 w a = 1 := by
  apply le_antisymm
  · rw [← map_one (nnrealDef_148 w), ← aux_iff_lem_45, ha, map_one]
  · rw [← map_one (nnrealDef_148 w), ← aux_iff_lem_45, ha, map_one]

end aux_sym_9762

theorem aux_lem_26604 : weierstrassNumberFieldPrimeDef_10 := by
  intro L _ _ W w p x y h hΔ hp h_step_14477 h4 hpP
  classical
  set f := nnrealDef_148 w with h_step_21895
  have hf : IsNonarchimedean f := aux_lem_24165 w
  have key := aux_iff_lem_45 w
  have h_step_40992 : f (2 * 3 * p) = 1 := by
    have := aux_eq_lem_14928 w h_step_14477
    rwa [show (6 : L) = 2 * 3 by norm_num] at this
  rw [map_mul, map_mul] at h_step_40992
  have h_step_7046 := aux_le_lem_2794 hf (f := f) 2
  have h_step_8052 := aux_le_lem_2794 hf (f := f) 3
  have aux_sym_7039 := aux_le_lem_1726 hf (f := f) p
  have h_step_41701 := AbsoluteValue.nonneg f (2 : L)
  have h_step_38790 := AbsoluteValue.nonneg f (3 : L)
  have hp0 := AbsoluteValue.nonneg f (p : L)
  have h2 : f 2 = 1 := by nlinarith [mul_le_mul h_step_8052 aux_sym_7039 hp0 zero_le_one]
  have h3 : f 3 = 1 := by nlinarith [mul_le_mul h_step_7046 aux_sym_7039 hp0 zero_le_one]
  have hpf : f p = 1 := by nlinarith [mul_le_mul h_step_7046 h_step_8052 h_step_38790 zero_le_one]
  have h_step_48108 : 0 < f W.Δ := AbsoluteValue.pos _ hΔ
  set ρ := f W.Δ ^ ((12 : ℕ) : ℝ)⁻¹ with h_step_44124
  have hρ : 0 < ρ := Real.rpow_pos_of_pos h_step_48108 _
  have h_step_37232 : ρ ^ 12 = f W.Δ := Real.rpow_inv_natCast_pow h_step_48108.le (by norm_num)
  have h_step_8279 : f W.c₄ ≤ ρ ^ 4 := by
    have h_step_6129 := (key _ _).1 h4
    rw [map_pow, ← h_step_37232] at h_step_6129
    exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact h_step_6129)
  have h_step_46974 : f W.c₆ ≤ ρ ^ 6 := by
    have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    have hle : f (W.c₆ ^ 2) ≤ ρ ^ 12 := by
      rw [hrel]
      refine aux_le_lem_9240 hf ?_ ?_
      · rw [map_pow]
        calc f W.c₄ ^ 3 ≤ (ρ ^ 4) ^ 3 := by gcongr
          _ = ρ ^ 12 := by ring
      · rw [map_mul, h_step_37232]
        calc f 1728 * f W.Δ ≤ 1 * f W.Δ := by gcongr; exact aux_le_lem_2794 hf 1728
          _ = f W.Δ := one_mul _
    rw [map_pow] at hle
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact hle)
  have hX : f (12 * x + W.b₂) ≤ ρ ^ 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have h_step_43411 : auxDef_14106 W (Affine.Point.some x y h) = 12 * x + W.b₂ := by
      simp [auxDef_14106]
    have h_step_54353 : 12 * x + W.b₂ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hlt
      have : 0 < ρ ^ 2 := by positivity
      linarith
    have hinv : auxDef_5520 W (Affine.Point.some x y h) = (12 * x + W.b₂)⁻¹ := by
      simp [auxDef_5520, h_step_43411]
    have hPs : ρ ^ 2 * f (auxDef_5520 W (Affine.Point.some x y h)) < 1 := by
      rw [hinv, map_inv₀, ← div_eq_mul_inv, div_lt_one (AbsoluteValue.pos _ h_step_54353)]
      exact hlt
    obtain ⟨-, hbound⟩ := aux_ne_zero_lem_44 hf hρ h_step_8279 h_step_46974 (h_step_43411 ▸ h_step_54353) hPs p
    rw [hpP, hinv] at hbound
    have aux_sym_6647 : auxDef_5520 W (0 : W.toAffine.Point) = 0 := by simp [auxDef_5520]
    rw [aux_sym_6647, zero_sub, map_neg_eq_map, map_mul, map_pow, hpf, one_pow, one_mul] at hbound
    have he : 0 < f (12 * x + W.b₂)⁻¹ := AbsoluteValue.pos _ (inv_ne_zero h_step_54353)
    have h_step_41736 : ρ ^ 2 * f (12 * x + W.b₂)⁻¹ < 1 := hinv ▸ hPs
    have : ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 < f (12 * x + W.b₂)⁻¹ := by
      calc ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 =
            f (12 * x + W.b₂)⁻¹ * (ρ ^ 2 * f (12 * x + W.b₂)⁻¹) ^ 2 := by ring
        _ < f (12 * x + W.b₂)⁻¹ * 1 := by
          gcongr
          exact pow_lt_one₀ (by positivity) h_step_41736 (by norm_num)
        _ = f (12 * x + W.b₂)⁻¹ := mul_one _
    linarith
  have h_step_54353 := AbsoluteValue.nonneg f (12 * x + W.b₂)
  refine ⟨?_, ?_⟩
  · rw [key, map_pow, ← h_step_37232]
    calc f (12 * x + W.b₂) ^ 6 ≤ (ρ ^ 2) ^ 6 := by gcongr
      _ = ρ ^ 12 := by ring
  · have heq := (W.toAffine.equation_iff x y).mp h.1
    have hY : (432 : L) * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
        (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
      simp only [c₄, c₆, b₂, b₄, b₆]
      linear_combination 1728 * heq
    have h_step_10022 : f 432 = 1 := by
      rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
      norm_num
    have h_step_33477 : f (2 * y + W.a₁ * x + W.a₃) ^ 2 ≤ ρ ^ 6 := by
      have := congrArg f hY
      rw [map_mul, h_step_10022, one_mul, map_pow] at this
      rw [this]
      refine aux_le_lem_9240 hf (aux_le_lem_9240 hf ?_ ?_) ?_
      · rw [map_pow]
        calc f (12 * x + W.b₂) ^ 3 ≤ (ρ ^ 2) ^ 3 := by gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul, map_mul]
        calc f 3 * f W.c₄ * f (12 * x + W.b₂) ≤ 1 * ρ ^ 4 * ρ ^ 2 := by
              gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul]
        calc f 2 * f W.c₆ ≤ 1 * ρ ^ 6 := by gcongr
          _ = ρ ^ 6 := one_mul _
    rw [key, map_pow, ← h_step_37232]
    calc f (2 * y + W.a₁ * x + W.a₃) ^ 4 = (f (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2 := by ring
      _ ≤ (ρ ^ 6) ^ 2 := by gcongr
      _ = ρ ^ 12 := by ring

end AuxNs3019
