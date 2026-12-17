module
public import Proofs.Derivation.DerivationMvpolyPoly51
public import Proofs.General.SqrtLe

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial

namespace AuxNs5865

theorem eval_eq_lem_100 (G : aux_sym_3199) (x y : ℚ) :
    ((eval ![x, y] G : ℚ) : ℝ) = aeval ![(x : ℝ), (y : ℝ)] G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem aeval_eq_lem_73 (G : aux_sym_3199) (z : ℤ × ℤ) : ((val G z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] G := by
  rw [val, ev, eval_eq_lem_100]
  simp

theorem eval_le_of_poly_lem_15 (P : Polynomial ℝ) (x y L : ℝ)
    (hL : ∀ t, min x y ≤ t → t ≤ max x y → L ≤ |P.derivative.eval t|) :
    L * |x - y| ≤ |P.eval x - P.eval y| := by
  wlog hxy : x < y generalizing x y
  · rcases (not_lt.1 hxy).lt_or_eq with h | rfl
    · have := this y x (fun t h1 h2 => hL t (by rwa [min_comm]) (by rwa [max_comm])) h
      rwa [abs_sub_comm y x, abs_sub_comm (P.eval y)] at this
    · simp
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (fun t => P.eval t)
    (fun t => P.derivative.eval t) hxy P.continuous.continuousOn (fun t _ => P.hasDerivAt t)
  have hyx : 0 < y - x := sub_pos.2 hxy
  have hL' := hL c (by rw [min_eq_left hxy.le]; exact hc.1.le)
    (by rw [max_eq_right hxy.le]; exact hc.2.le)
  have hd' : P.eval y - P.eval x = P.derivative.eval c * (y - x) := by
    rw [hd, div_mul_cancel₀ _ hyx.ne']
  rw [abs_sub_comm x y, abs_of_pos hyx, abs_sub_comm, hd', abs_mul, abs_of_pos hyx]
  exact mul_le_mul_of_nonneg_right hL' hyx.le

theorem aux_le_lem_9590 (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le y, le_abs_self y]


theorem le_of_mvpoly_lem_166 (f H : aux_sym_3199) (k : ℕ) (hk : 1 ≤ k) (a b aux_sym_7932 h_step_15108 c0 e0 aux_sym_2428 : ℝ) (ha : 0 < a)
    (h_step_18868 : 0 < h_step_15108) (hc0 : 1 ≤ c0) (he0 : 0 < e0) (h_step_10688 : 1 ≤ aux_sym_2428)
    (h_step_33515 : ∀ v : ℝ, 1 ≤ v → |aeval ![a * v + b, v] ((pderiv 0)^[k - 1] f)| ≤ aux_sym_7932 * v ^ k)
    (aux_sym_8976 : ∀ u v : ℝ, |u - a * v| ≤ h_step_15108 * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (hch : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (aux_sym_2428 * aux_decl_53 z ^ (1 / (4 * (k : ℝ)))) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_6577 1 a (h_step_15108 / 2) (c0 + 2 * |b| / h_step_15108))
    (h_step_21811 : val H z ≠ 0) :
    1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ h_step_15108 / 2 * z.2 ∧ aux_decl_53 z ≤ (2 + a + h_step_15108) * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ (aux_sym_2428 ^ k * 2 ^ k) ^ 4 * (2 + a + h_step_15108) / e0 ^ 4 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        aux_sym_2428 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * aux_decl_53 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |aux_sym_7932| * (z.2 : ℝ) ^ k := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcb : 0 ≤ 2 * |b| / h_step_15108 := by positivity
  simp only [auxDef_6577, Set.mem_ofPred_eq, Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at hz
  obtain ⟨aux_sym_10234, hz2⟩ := hz
  rw [aeval_eq_lem_73]
  obtain ⟨U, hU⟩ : ∃ U : ℝ, (z.1 : ℝ) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, (z.2 : ℝ) = V := ⟨_, rfl⟩
  have aux_sym_2965 : aux_decl_53 z = 1 + |U| + |V| := by rw [aux_decl_53, hU, hV]
  simp only [hU, hV] at aux_sym_10234 hz2 ⊢
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have h_step_38012 : c0 < V := by linarith
  have h_step_35645 : |b| ≤ h_step_15108 / 2 * V := by
    have h1 : 2 * |b| / h_step_15108 < V := by linarith
    rw [div_lt_iff₀ h_step_18868] at h1
    linarith
  have h_step_27031 : aux_decl_53 z ≤ (2 + a + h_step_15108) * V := by
    rw [aux_sym_2965, abs_of_pos hV0]
    have h_step_34449 : 0 < a * V := by positivity
    have h1 : |U| ≤ a * V + h_step_15108 / 2 * V := by
      have := abs_le.1 aux_sym_10234
      rw [abs_le]
      constructor <;> nlinarith [this.1, this.2]
    nlinarith
  have h_step_25411 : 1 ≤ aux_decl_53 z := by rw [aux_sym_2965]; linarith [abs_nonneg U, abs_nonneg V]
  have h_step_45645 : 0 ≤ aux_decl_53 z := by linarith
  have hchain : ∀ i, i ≤ k → |aeval ![U, V] ((pderiv 0)^[i] f)| ≤
      aux_sym_2428 ^ i * (2 * V) ^ i * aux_decl_53 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
    intro i hi
    have h := hch z h_step_21811 i 0
    simp only [Function.iterate_zero, id, add_zero, pow_zero, mul_one, aeval_eq_lem_73, hU, hV] at h
    refine h.trans ?_
    rw [mul_pow, ← Real.rpow_natCast (aux_decl_53 z ^ _), ← Real.rpow_mul h_step_45645, abs_of_pos hV0]
    have h1 : aux_decl_53 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) ≤ aux_decl_53 z ^ (1 / 4 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le h_step_25411 ?_
      have : (i : ℝ) ≤ k := by exact_mod_cast hi
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (1 + V) ^ i ≤ (2 * V) ^ i := pow_le_pow_left₀ (by linarith) (by linarith) i
    have h3 : 0 ≤ aux_decl_53 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) := Real.rpow_nonneg h_step_45645 _
    have h4 : 0 ≤ aux_sym_2428 ^ i := by positivity
    calc aux_sym_2428 ^ i * aux_decl_53 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) * (1 + V) ^ i * |aeval ![U, V] f|
        ≤ aux_sym_2428 ^ i * aux_decl_53 z ^ (1 / 4 : ℝ) * (2 * V) ^ i * |aeval ![U, V] f| := by
          gcongr
      _ = _ := by ring
  have h_step_37594 := aux_sym_8976 U V (aux_sym_10234.trans (by nlinarith)) h_step_38012
  refine ⟨hV1, aux_sym_10234, h_step_27031, ?_, ?_⟩
  · have h1 := h_step_37594.trans (hchain k le_rfl)
    have h_step_43665 : 0 < V ^ k := by positivity
    have h2 : e0 * V ≤ aux_sym_2428 ^ k * 2 ^ k * aux_decl_53 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
      rw [mul_pow, pow_succ] at h1
      refine le_of_mul_le_mul_left ?_ h_step_43665
      linarith
    have h_step_708 : (aux_decl_53 z ^ (1 / 4 : ℝ)) ^ 4 = aux_decl_53 z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_45645]; norm_num
    have h3 : (e0 * V) ^ 4 ≤ (aux_sym_2428 ^ k * 2 ^ k) ^ 4 * aux_decl_53 z * |aeval ![U, V] f| ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) h2 4
      rwa [show (aux_sym_2428 ^ k * 2 ^ k * aux_decl_53 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f|) ^ 4 =
        (aux_sym_2428 ^ k * 2 ^ k) ^ 4 * (aux_decl_53 z ^ (1 / 4 : ℝ)) ^ 4 * |aeval ![U, V] f| ^ 4 by ring,
        h_step_708] at this
    have h4 : (e0 * V) ^ 4 ≤ (aux_sym_2428 ^ k * 2 ^ k) ^ 4 * ((2 + a + h_step_15108) * V) * |aeval ![U, V] f| ^ 4 :=
      h3.trans (by gcongr)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hV0
    linarith
  · have hgk : pderiv 0 ((pderiv 0)^[k - 1] f) = (pderiv 0)^[k] f := by
      rw [← Function.iterate_succ_apply' (pderiv 0), Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    have h_step_27897 := eval_le_of_poly_lem_15 (polyAevalDef_5 V ((pderiv 0)^[k - 1] f)) U (a * V + b) (e0 * V ^ (k + 1))
      (fun t aux_sym_799 aux_sym_4050 => by
        rw [mvpoly_poly_eq_lem_100, hgk, aeval_eval_eq_lem_7]
        refine aux_sym_8976 t V ?_ h_step_38012
        have l1 : a * V - h_step_15108 / 2 * V ≤ t :=
          le_trans (le_min (by linarith [(abs_le.1 aux_sym_10234).1]) (by linarith [(abs_le.1 h_step_35645).1])) aux_sym_799
        have aux_sym_1247 : t ≤ a * V + h_step_15108 / 2 * V :=
          le_trans aux_sym_4050 (max_le (by linarith [(abs_le.1 aux_sym_10234).2]) (by linarith [(abs_le.1 h_step_35645).2]))
        rw [abs_le]
        constructor <;> nlinarith)
    rw [aeval_eval_eq_lem_7, aeval_eval_eq_lem_7] at h_step_27897
    have hg1 := hchain (k - 1) (by omega)
    have hg2 := h_step_33515 V hV1
    have h_step_25384 : aux_sym_7932 * V ^ k ≤ |aux_sym_7932| * V ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    rw [sub_sub]
    refine h_step_27897.trans ((aux_le_lem_9590 _ _).trans ?_)
    linarith

theorem aux_le_lem_8619 {V F K : ℝ} (hF : 0 ≤ F) (h : V ^ 3 ≤ K * F ^ 4) :
    V ≤ max 1 K * (1 + F) ^ 2 := by
  have hM1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
  have h_step_17673 : K ≤ max 1 K := le_max_right _ _
  by_contra hcon
  push Not at hcon
  have h1 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have h2 : F ^ 4 ≤ ((1 + F) ^ 2) ^ 3 :=
    calc F ^ 4 ≤ (1 + F) ^ 4 := pow_le_pow_left₀ hF (by linarith) 4
      _ ≤ (1 + F) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = ((1 + F) ^ 2) ^ 3 := by ring
  have h3 : K * F ^ 4 ≤ (max 1 K * (1 + F) ^ 2) ^ 3 := by
    rw [mul_pow]
    exact mul_le_mul (h_step_17673.trans (le_self_pow₀ hM1 (by norm_num))) h2 (by positivity) (by positivity)
  linarith

theorem card_le_of_finset_lem_33 (f H : aux_sym_3199) (k : ℕ) (S : Set (ℚ × ℚ)) (a b aux_sym_7932 h_step_15108 e0 aux_sym_2428 aux_sym_2857 aux_sym_8737 aux_sym_995 K1 K2 aux_sym_5953 A1 : ℝ)
    (e : ℕ) (h_step_18868 : 0 < h_step_15108) (he0 : 0 < e0) (h_step_10688 : 1 ≤ aux_sym_2428) (h_step_46352 : 0 ≤ K1) (hA1 : 0 < A1)
    (he1 : 1 ≤ e) (aux_sym_5187 : e ≤ 2) (hk : 1 ≤ k)
    (hK2 : K2 = aux_sym_2428 ^ (k - 1) * 2 ^ (k - 1) / e0) (h_step_2971 : aux_sym_5953 = |aux_sym_7932| / e0)
    (aux_sym_2202 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
      1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ h_step_15108 / 2 * z.2 ∧ aux_decl_53 z ≤ A1 * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ K1 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        aux_sym_2428 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * aux_decl_53 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |aux_sym_7932| * (z.2 : ℝ) ^ k)
    (h_step_2826 : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ aux_sym_2857 * (1 + l * (w + w ^ (1 / e : ℝ))))
    (hCs : ∀ (B N : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → B ^ 3 ≤ N → 1 ≤ e → e ≤ 2 →
      1 + B * (2 * (h_step_15108 / 2) * B + (2 * (h_step_15108 / 2) * B) ^ (1 / e : ℝ)) ≤ aux_sym_8737 * N ^ (3 / 4 : ℝ))
    (h_step_8071 : ∀ (B N R : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → N ≤ B ^ 3 → B ^ 3 ≤ K1 * N ^ 4 → 0 ≤ R →
      R ^ 4 = 2 * A1 * B → 1 ≤ e → e ≤ 2 →
      1 + B * ((K2 * R * N / B ^ 2 + aux_sym_5953 / B) + (K2 * R * N / B ^ 2 + aux_sym_5953 / B) ^ (1 / e : ℝ)) ≤
        aux_sym_995 * N ^ (3 / 4 : ℝ))
    (N B : ℝ) (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
      B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) :
    (T.card : ℝ) ≤ max (max 1 K1) (max aux_sym_2857 0 * max aux_sym_8737 aux_sym_995) * N ^ (1 - 1 / 4 : ℝ) := by
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
  have h_step_16015 : 0 ≤ N ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 < B := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨z0, h_step_18726⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))) h_step_16015
  have aux_sym_8842 : B ^ 3 ≤ K1 * N ^ 4 := by
    obtain ⟨hs, hHs, h_step_45346, h_step_36524, -⟩ := hT z0 h_step_18726
    obtain ⟨-, -, -, hV3, -⟩ := aux_sym_2202 z0 hs hHs
    calc B ^ 3 ≤ (z0.2 : ℝ) ^ 3 := pow_le_pow_left₀ hB0.le h_step_36524 3
      _ ≤ K1 * |(val f z0 : ℝ)| ^ 4 := hV3
      _ ≤ K1 * N ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h_step_45346 4) h_step_46352
  have h_step_55462 : ∀ s w : ℝ, 0 ≤ w → (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w) →
      (T.card : ℝ) ≤ max aux_sym_2857 0 * (1 + B * (w + w ^ (1 / e : ℝ))) := by
    intro s w hw hzs
    refine (h_step_2826 s B w B T hw hB fun z hz => ⟨hzs z hz, ?_⟩).trans ?_
    · obtain ⟨-, -, -, h_step_36524, hV2⟩ := hT z hz
      rw [abs_le]
      constructor <;> linarith
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg zero_le_one (mul_nonneg hB0.le (add_nonneg hw (Real.rpow_nonneg hw _))))
  rcases le_or_gt (B ^ 3) N with aux_sym_4595 | hlg
  · have h := h_step_55462 0 (2 * (h_step_15108 / 2) * B) (mul_nonneg (by positivity) hB0.le) fun z hz => by
      obtain ⟨hs, hHs, -, -, hV2⟩ := hT z hz
      obtain ⟨-, aux_sym_10234, -⟩ := aux_sym_2202 z hs hHs
      rw [sub_zero]
      exact aux_sym_10234.trans (by nlinarith)
    calc (T.card : ℝ)
        ≤ max aux_sym_2857 0 * (1 + B * (2 * (h_step_15108 / 2) * B + (2 * (h_step_15108 / 2) * B) ^ (1 / e : ℝ))) := h
      _ ≤ max aux_sym_2857 0 * (aux_sym_8737 * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hCs B N e hB hN aux_sym_4595 he1 aux_sym_5187) (le_max_right _ _)
      _ ≤ max aux_sym_2857 0 * (max aux_sym_8737 aux_sym_995 * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_16015)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max aux_sym_2857 0 * max aux_sym_8737 aux_sym_995) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) h_step_16015
  · have hAB : 0 ≤ 2 * A1 * B := by positivity
    set R : ℝ := (2 * A1 * B) ^ (1 / 4 : ℝ) with hR
    have h_step_12408 : 0 ≤ R := Real.rpow_nonneg hAB _
    have h_step_47396 : R ^ 4 = 2 * A1 * B := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hAB]; norm_num
    have h_step_23109 : 0 ≤ K2 := by rw [hK2]; positivity
    have h_step_19956 : 0 ≤ aux_sym_5953 := by rw [h_step_2971]; positivity
    have hw0 : 0 ≤ K2 * R * N / B ^ 2 + aux_sym_5953 / B := by
      have : 0 ≤ N := by linarith
      positivity
    have h := h_step_55462 b (K2 * R * N / B ^ 2 + aux_sym_5953 / B) hw0 fun z hz => by
      obtain ⟨hs, hHs, h_step_45346, h_step_36524, hV2⟩ := hT z hz
      obtain ⟨hV1, -, h_step_27031, -, h_step_27897⟩ := aux_sym_2202 z hs hHs
      have hV0 : 0 < (z.2 : ℝ) := by linarith
      have h_step_45645 : 0 ≤ aux_decl_53 z := by rw [aux_decl_53]; positivity
      have h_step_49983 : aux_decl_53 z ^ (1 / 4 : ℝ) ≤ R := by
        rw [hR]
        refine Real.rpow_le_rpow h_step_45645 (h_step_27031.trans ?_) (by norm_num)
        nlinarith
      have hP : 0 < e0 * (z.2 : ℝ) ^ (k + 1) := by positivity
      refine le_of_mul_le_mul_left (h_step_27897.trans ?_) hP
      have e1 : e0 * (z.2 : ℝ) ^ (k + 1) * (K2 * R * N / B ^ 2 + aux_sym_5953 / B) =
          aux_sym_2428 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) +
            |aux_sym_7932| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) := by
        rw [hK2, h_step_2971, show (z.2 : ℝ) ^ (k + 1) = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) ^ 2 by
            rw [← pow_add]; congr 1; omega,
          show (z.2 : ℝ) ^ k = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) by
            rw [← pow_succ]; congr 1; omega, mul_pow]
        field_simp
      rw [e1]
      have hA : 0 ≤ aux_sym_2428 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) := by positivity
      have h_step_32193 : 1 ≤ (z.2 : ℝ) ^ 2 / B ^ 2 := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hB0.le h_step_36524 2
      have h_step_12375 : 1 ≤ (z.2 : ℝ) / B := by rw [one_le_div hB0]; exact h_step_36524
      have t1 : aux_sym_2428 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * aux_decl_53 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| ≤
          aux_sym_2428 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left h_step_49983 hA) h_step_45346 (abs_nonneg _) (mul_nonneg hA h_step_12408)).trans
          (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hA h_step_12408) (by linarith)) h_step_32193)
      have t2 : |aux_sym_7932| * (z.2 : ℝ) ^ k ≤ |aux_sym_7932| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) :=
        le_mul_of_one_le_right (by positivity) h_step_12375
      linarith
    calc (T.card : ℝ) ≤ max aux_sym_2857 0 * (1 + B * ((K2 * R * N / B ^ 2 + aux_sym_5953 / B) +
          (K2 * R * N / B ^ 2 + aux_sym_5953 / B) ^ (1 / e : ℝ))) := h
      _ ≤ max aux_sym_2857 0 * (aux_sym_995 * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h_step_8071 B N R e hB hN hlg.le aux_sym_8842 h_step_12408 h_step_47396 he1 aux_sym_5187) (le_max_right _ _)
      _ ≤ max aux_sym_2857 0 * (max aux_sym_8737 aux_sym_995 * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) h_step_16015)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max aux_sym_2857 0 * max aux_sym_8737 aux_sym_995) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) h_step_16015

end AuxNs5865

open AuxNs5865 in
theorem aux_sym_6880 : auxDef_10624 := by
  intro h_step_39245 h_step_50456 aux_sym_812 h_step_8482 f k a hTop ha hirr aux_sym_8921 hk h_step_5457
  have h_step_28045 : AuxNs1360 (2 * k + 1) f := fun m hm => by
    have h := hTop.1 m hm
    simp only [wt, mul_one] at h
    exact_mod_cast h
  have h_step_5968 : aux_decl_391 f 1 (2 * k + 1) = polyCoeffSumDef_4 (2 * k + 1) f := by
    unfold aux_decl_391 polyCoeffSumDef_4
    refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun _ _ => rfl
    simp only [wt, mul_one]
    norm_cast
  have hm' : ((polyCoeffSumDef_4 (2 * k + 1) f).map (algebraMap ℚ ℝ)).rootMultiplicity a = k := by
    rw [← h_step_5968]; exact h_step_5457
  obtain ⟨b, aux_sym_7932, h_step_33515⟩ := mvpoly_aeval_le_of_alg_hom_lem_2 f k a hk h_step_28045 hm'
  obtain ⟨h_step_15108, c0, e0, h_step_18868, -, hc0, he0, hT⟩ := aux_sym_812 f 1 (2 * k + 1) a hTop one_pos ha
  have aux_sym_8976 : ∀ u v : ℝ, |u - a * v| ≤ h_step_15108 * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)| := by
    intro u v h1 h2
    have h := (hT u v (by simpa using h1) h2).1
    rw [h_step_5457] at h
    have hx : ((2 * (k : ℚ) + 1 : ℚ) : ℝ) - (k : ℝ) * ((1 : ℚ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rwa [hx, Real.rpow_natCast] at h
  obtain ⟨H, aux_sym_2428, hH, h_step_10688, hch⟩ := h_step_39245 f (1 / (4 * k)) (by positivity)
  obtain ⟨e, he, he1, aux_sym_5187⟩ : ∃ e : ℕ, (minpoly ℚ a).natDegree = e + 1 ∧ 1 ≤ e ∧ e ≤ 2 := by
    rcases aux_sym_8921 with h | h
    · exact ⟨1, by rw [h], le_rfl, by norm_num⟩
    · exact ⟨2, by rw [h], by norm_num, le_rfl⟩
  obtain ⟨aux_sym_2857, h_step_2826⟩ := h_step_8482 a e hirr he
  have hA1 : 0 < 2 + a + h_step_15108 := by positivity
  obtain ⟨aux_sym_8737, hCs⟩ := aux_le_lem_5342 (h_step_15108 / 2) (by positivity)
  obtain ⟨aux_sym_995, h_step_8071⟩ := aux_le_lem_7849 ((aux_sym_2428 ^ k * 2 ^ k) ^ 4 * (2 + a + h_step_15108) / e0 ^ 4) (2 * (2 + a + h_step_15108))
    (aux_sym_2428 ^ (k - 1) * 2 ^ (k - 1) / e0) (|aux_sym_7932| / e0) (by positivity) (by positivity) (by positivity)
  have aux_sym_2202 := le_of_mvpoly_lem_166 f H k hk a b aux_sym_7932 h_step_15108 c0 e0 aux_sym_2428 ha h_step_18868 hc0 he0 h_step_10688 h_step_33515 aux_sym_8976 hch
  have hcb : 0 ≤ 2 * |b| / h_step_15108 := by positivity
  refine ⟨h_step_15108 / 2, c0 + 2 * |b| / h_step_15108, by positivity, by linarith, ?_⟩
  refine h_step_50456 f H _ (1 / 4) (max (max 1 ((aux_sym_2428 ^ k * 2 ^ k) ^ 4 * (2 + a + h_step_15108) / e0 ^ 4))
    (max aux_sym_2857 0 * max aux_sym_8737 aux_sym_995)) 2 hH (by norm_num) ?_ ?_
    (card_le_of_finset_lem_33 f H k _ a b aux_sym_7932 h_step_15108 e0 aux_sym_2428 aux_sym_2857 aux_sym_8737 aux_sym_995 _ _ _ _ e h_step_18868 he0 h_step_10688 (by positivity) hA1 he1 aux_sym_5187
      hk rfl rfl aux_sym_2202 h_step_2826 hCs h_step_8071)
  · intro z hz
    simp only [auxDef_6577, Set.mem_ofPred_eq, Rat.cast_one, Real.rpow_one] at hz
    have : (1 : ℝ) ≤ z.2 := by linarith [hz.2]
    exact_mod_cast this
  · intro z hz h_step_21811
    obtain ⟨-, -, -, hV3, -⟩ := aux_sym_2202 z hz h_step_21811
    rw [Real.rpow_two]
    exact (aux_le_lem_8619 (abs_nonneg _) hV3).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end aux_sym_5167.AuxNs288.AuxNs4518
