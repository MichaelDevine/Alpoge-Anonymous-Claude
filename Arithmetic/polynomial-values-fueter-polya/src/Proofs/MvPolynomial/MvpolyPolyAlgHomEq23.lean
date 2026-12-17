module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs288.AuxNs4518

open MvPolynomial
open scoped Polynomial

namespace MvpolyPolyNs81

theorem aeval_eq_lem_155 (f : aux_sym_3199) (z : ℤ × ℤ) :
    ((val f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  unfold val ev
  rw [← MvPolynomial.aeval_eq_eval]
  change algebraMap ℚ ℝ _ = _
  rw [← MvPolynomial.aeval_algebraMap_apply]
  congr 1; ext i; fin_cases i <;> simp

def slice (f : aux_sym_3199) (u : ℝ) : ℝ[X] := aeval ![Polynomial.C u, Polynomial.X] f

theorem eval_eq_lem_47 (f : aux_sym_3199) (u t : ℝ) : (slice f u).eval t = aeval ![u, t] f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice]

theorem mvpoly_poly_eq_lem_80 (f : aux_sym_3199) (u : ℝ) :
    Polynomial.derivative (slice f u) = slice (pderiv 1 f) u := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice, Polynomial.derivative_mul, pderiv_X] <;> ring

theorem mvpoly_poly_eq_lem_9 (f : aux_sym_3199) (u : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (slice f u) = slice ((pderiv 1)^[k] f) u := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, mvpoly_poly_eq_lem_80, ih]

theorem card_le_of_finset_lem_76 (T : Finset ℤ) (x y : ℝ) (hxy : x ≤ y)
    (h : ∀ n ∈ T, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y) : (T.card : ℝ) ≤ y - x + 1 := by
  have hsub : T ⊆ Finset.Icc ⌈x⌉ ⌊y⌋ := by
    intro n hn
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.2 (h n hn).1, Int.le_floor.2 (h n hn).2⟩
  have h1 : (T.card : ℤ) ≤ max (⌊y⌋ + 1 - ⌈x⌉) 0 := by
    rw [← Int.toNat_eq_max, ← Int.card_Icc]
    exact_mod_cast Finset.card_le_card hsub
  have h2 : ((max (⌊y⌋ + 1 - ⌈x⌉) 0 : ℤ) : ℝ) ≤ y - x + 1 := by
    push_cast
    refine max_le ?_ (by linarith)
    have := Int.floor_le y
    have := Int.le_ceil x
    linarith
  calc (T.card : ℝ) = ((T.card : ℤ) : ℝ) := by norm_cast
    _ ≤ _ := by exact_mod_cast h1
    _ ≤ _ := h2

theorem card_le_of_finset_lem_57 (T : Finset (ℤ × ℤ)) (x y M : ℝ) (hxy : x ≤ y)
    (hu : ∀ z ∈ T, x ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ y)
    (hM : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ M) :
    (T.card : ℝ) ≤ (y - x + 1) * M := by
  classical
  have aux_sym_7333 : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hM 0)
  rw [Finset.card_eq_sum_card_image Prod.fst T]
  push_cast
  have h_step_23817 : ∀ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ) ≤ M := by
    intro u _
    rw [← Finset.card_image_of_injOn (f := Prod.snd)]
    · exact hM u
    · intro p hp q hq h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
  have h_step_5657 : ((T.image Prod.fst).card : ℝ) ≤ y - x + 1 := by
    refine card_le_of_finset_lem_76 _ x y hxy ?_
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    exact hu z hz
  calc ∑ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ)
      ≤ (T.image Prod.fst).card • M := Finset.sum_le_card_nsmul _ _ _ h_step_23817
    _ = (T.image Prod.fst).card * M := nsmul_eq_mul _ _
    _ ≤ (y - x + 1) * M := mul_le_mul_of_nonneg_right h_step_5657 aux_sym_7333

theorem aux_iff_lem_1568 {a κ l u v : ℝ} :
    |u - a * v ^ l| ≤ κ * v ^ l ↔ (a - κ) * v ^ l ≤ u ∧ u ≤ (a + κ) * v ^ l := by
  rw [abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem aux_le_lem_2167 (v C K e ε m F G : ℝ) (k : ℕ) (aux_sym_6589 : 1 ≤ v) (hK : 0 ≤ K)
    (he : 0 < e) (aux_sym_8976 : e * v ^ m ≤ G) (aux_sym_10764 : G ≤ (C * (K * v) ^ ε) ^ k * (2 * v) ^ k * F) :
    v ^ (m - ε * k - k) ≤ C ^ k * K ^ (ε * k) * 2 ^ k / e * F := by
  have aux_sym_10642 : 0 < v := by linarith
  have hw : 0 < v ^ (ε * k + k : ℝ) := Real.rpow_pos_of_pos aux_sym_10642 _
  have key : (C * (K * v) ^ ε) ^ k * (2 * v) ^ k =
      C ^ k * K ^ (ε * k) * 2 ^ k * v ^ (ε * k + k : ℝ) := by
    rw [Real.mul_rpow hK aux_sym_10642.le, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hK,
      ← Real.rpow_mul_natCast aux_sym_10642.le, Real.rpow_add aux_sym_10642, Real.rpow_natCast]
    ring
  have hsplit : v ^ m = v ^ (m - ε * k - k) * v ^ (ε * k + k : ℝ) := by
    rw [← Real.rpow_add aux_sym_10642]
    ring_nf
  have h3 : (e * v ^ (m - ε * k - k)) * v ^ (ε * k + k : ℝ) ≤
      (C ^ k * K ^ (ε * k) * 2 ^ k * F) * v ^ (ε * k + k : ℝ) := by
    have := aux_sym_8976.trans (aux_sym_10764.trans_eq (by rw [key]))
    rw [hsplit] at this
    linarith
  have h4 := le_of_mul_le_mul_right h3 hw
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  linarith


theorem aux_le_lem_8524 (l μ ρ e aux_sym_8737 C1 h_step_44938 B N card : ℝ) (k : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hμ : l + k * (1 + l) < μ) (hρ : l < ρ) (he : 0 < e) (hCs : 0 ≤ aux_sym_8737) (aux_sym_9197 : 0 < C1)
    (hKu : 0 ≤ h_step_44938) (hB : 1 ≤ B) (hN : 1 ≤ N) (hBN : B ^ ρ ≤ C1 * N)
    (h1 : card ≤ h_step_44938 * B ^ l * (B + 1))
    (h2 : card ≤ h_step_44938 * B ^ l * (aux_sym_8737 * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)))) :
    card ≤ (2 * h_step_44938 + h_step_44938 * aux_sym_8737 * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ)))) *
      N ^ (1 - min (1 - l / ρ) (1 - (1 + l) / μ)) := by
  have h_step_20869 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_22640 : 0 < ρ := by linarith
  have hμ0 : 0 < μ := by nlinarith
  have hB0 : 0 < B := by linarith
  have aux_sym_6804 : 0 < N := by linarith
  set δ := min (1 - l / ρ) (1 - (1 + l) / μ) with hδ
  have hA : N ^ ((1 + l) / μ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right (1 - l / ρ) (1 - (1 + l) / μ)])
  have hA' : N ^ (l / ρ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left (1 - l / ρ) (1 - (1 + l) / μ)])
  have h_step_3918 : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg aux_sym_6804.le _
  have h_step_12468 : 1 ≤ B ^ l := Real.one_le_rpow hB hl.le
  have h_step_50827 : 0 ≤ C1 ^ (l / ρ) := Real.rpow_nonneg aux_sym_9197.le _
  have aux_sym_7719 : 0 ≤ e ^ (-(1 / k : ℝ)) := Real.rpow_nonneg he.le _
  have h_step_12352 : 0 ≤ h_step_44938 * aux_sym_8737 * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ))) * N ^ (1 - δ) := by positivity
  by_cases h_step_49023 : B ^ μ ≤ N
  · have e1 : B ^ l * B = (B ^ μ) ^ ((1 + l) / μ) := by
      rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ hμ0.ne', Real.rpow_add hB0, Real.rpow_one]
      ring
    have e2 : (B ^ μ) ^ ((1 + l) / μ) ≤ N ^ ((1 + l) / μ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) h_step_49023 (by positivity)
    have aux_sym_7858 : B ^ l * (B + 1) ≤ 2 * N ^ (1 - δ) := by nlinarith
    calc card ≤ h_step_44938 * B ^ l * (B + 1) := h1
      _ = h_step_44938 * (B ^ l * (B + 1)) := by ring
      _ ≤ h_step_44938 * (2 * N ^ (1 - δ)) := mul_le_mul_of_nonneg_left aux_sym_7858 hKu
      _ ≤ _ := by nlinarith
  · rw [not_le] at h_step_49023
    have f1 : B ^ l ≤ C1 ^ (l / ρ) * N ^ (1 - δ) := by
      have : B ^ l = (B ^ ρ) ^ (l / ρ) := by
        rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ h_step_22640.ne']
      rw [this]
      calc (B ^ ρ) ^ (l / ρ) ≤ (C1 * N) ^ (l / ρ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hBN (by positivity)
        _ = C1 ^ (l / ρ) * N ^ (l / ρ) := Real.mul_rpow aux_sym_9197.le aux_sym_6804.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hA' h_step_50827
    have f2 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) ≤ e ^ (-(1 / k : ℝ)) * N ^ (1 - δ) := by
      have aux_sym_6142 : (0 : ℝ) < k := by linarith
      set β : ℝ := l - (μ - k) * (1 / k) with hβ
      have h_step_45916 : β ≤ 0 := by
        rw [hβ]
        have : (μ - k) * (1 / k) = (μ - k) / k := by ring
        rw [this, sub_nonpos, le_div_iff₀ aux_sym_6142]
        nlinarith
      have g1 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) =
          e ^ (-(1 / k : ℝ)) * (N ^ (1 / k : ℝ) * B ^ β) := by
        rw [Real.div_rpow aux_sym_6804.le (by positivity), Real.mul_rpow he.le (by positivity),
          ← Real.rpow_mul hB0.le, Real.rpow_neg he.le, hβ, Real.rpow_sub hB0]
        field_simp
      have h_step_34345 : N ^ (1 / μ) ≤ B := by
        calc N ^ (1 / μ) ≤ (B ^ μ) ^ (1 / μ) :=
              Real.rpow_le_rpow aux_sym_6804.le h_step_49023.le (by positivity)
          _ = B := by rw [← Real.rpow_mul hB0.le, mul_one_div_cancel hμ0.ne', Real.rpow_one]
      have g2 : B ^ β ≤ (N ^ (1 / μ)) ^ β :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos aux_sym_6804 _) h_step_34345 h_step_45916
      have aux_sym_8244 : N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β = N ^ ((1 + l) / μ) := by
        rw [← Real.rpow_mul aux_sym_6804.le, ← Real.rpow_add aux_sym_6804, hβ]
        congr 1
        field_simp
        ring
      rw [g1]
      refine mul_le_mul_of_nonneg_left ?_ aux_sym_7719
      calc N ^ (1 / k : ℝ) * B ^ β ≤ N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β :=
            mul_le_mul_of_nonneg_left g2 (Real.rpow_nonneg aux_sym_6804.le _)
        _ = _ := aux_sym_8244
        _ ≤ _ := hA
    have hX : 0 ≤ (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) := Real.rpow_nonneg (by positivity) _
    calc card ≤ h_step_44938 * B ^ l * (aux_sym_8737 * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ))) := h2
      _ = h_step_44938 * aux_sym_8737 * (B ^ l + B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)) := by ring
      _ ≤ h_step_44938 * aux_sym_8737 * (C1 ^ (l / ρ) * N ^ (1 - δ) + e ^ (-(1 / k : ℝ)) * N ^ (1 - δ)) := by
        gcongr
      _ ≤ _ := by nlinarith


theorem aux_sym_33 (f : aux_sym_3199) (lam μ : ℚ) (a κ c e C ε : ℝ) (k : ℕ)
    (aux_sym_2961 : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (h_step_21035 : κ < a) (hc : 1 ≤ c) (he : 0 < e) (hC : 1 ≤ C)
    (hε : 0 < ε)
    (aux_sym_8976 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k * lam) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_6577 lam a κ c)
    (aux_sym_10764 : |(val ((pderiv 0)^[k] f) z : ℝ)| ≤
      (C * aux_decl_53 z ^ ε) ^ k * (1 + |(z.2 : ℝ)|) ^ k * |(val f z : ℝ)|) :
    (z.2 : ℝ) ^ ((μ : ℝ) - k * lam - ε * k - k) ≤
      C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e * |(val f z : ℝ)| := by
  simp only [auxDef_6577, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
  obtain ⟨aux_sym_10234, hz2⟩ := hz
  have aux_sym_6589 : 1 ≤ (z.2 : ℝ) := by linarith
  have aux_sym_10642 : 0 < (z.2 : ℝ) := by linarith
  have h_step_756 : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_6589 aux_sym_2961
  have h_step_580 : 0 < (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_pos_of_pos aux_sym_10642 _
  obtain ⟨hu1, hu2⟩ := aux_iff_lem_1568.1 aux_sym_10234
  have hu0 : 0 < (z.1 : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) h_step_580) hu1
  have h_step_45645 : 0 ≤ aux_decl_53 z := by unfold aux_decl_53; positivity
  have aux_sym_2965 : aux_decl_53 z ≤ (2 + a + κ) * z.2 := by
    unfold aux_decl_53
    rw [abs_of_pos hu0, abs_of_pos aux_sym_10642]
    nlinarith
  refine aux_le_lem_2167 (z.2 : ℝ) C (2 + a + κ) e ε _ _ _ k aux_sym_6589 (by linarith) he
    (aux_sym_8976 _ _ aux_sym_10234 hz2) ?_
  rw [← aeval_eq_lem_155]
  refine aux_sym_10764.trans ?_
  have aux_sym_9176 : 0 ≤ C := by linarith
  have h2 : 1 + |(z.2 : ℝ)| ≤ 2 * z.2 := by rw [abs_of_pos aux_sym_10642]; linarith
  have h3 : aux_decl_53 z ^ ε ≤ ((2 + a + κ) * z.2) ^ ε := Real.rpow_le_rpow h_step_45645 aux_sym_2965 hε.le
  have h4 : 0 ≤ ((2 + a + κ) * (z.2 : ℝ)) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have h5 : 0 ≤ (C * ((2 + a + κ) * (z.2 : ℝ)) ^ ε) ^ k := pow_nonneg (mul_nonneg aux_sym_9176 h4) k
  gcongr


theorem aux_lem_11434 (f : aux_sym_3199) (lam μ : ℚ) (a κ c e aux_sym_8737 B N : ℝ) (k : ℕ) (u : ℤ)
    (hl : 0 < (lam : ℝ)) (hκ : 0 < κ) (h_step_21035 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (h_step_49709 : (k : ℝ) < μ)
    (aux_sym_8976 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ aux_sym_8737 * (1 + (N / L) ^ (1 / k : ℝ)))
    (V : Finset ℤ)
    (hV : ∀ v ∈ V, |(u : ℝ) - a * (v : ℝ) ^ (lam : ℝ)| ≤ κ * (v : ℝ) ^ (lam : ℝ) ∧ c < v ∧
      B ≤ v ∧ |aeval ![(u : ℝ), (v : ℝ)] f| ≤ N) :
    (V.card : ℝ) ≤ aux_sym_8737 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
  have hL : 0 < e * B ^ ((μ : ℝ) - k) := mul_pos he (Real.rpow_pos_of_pos (by linarith) _)
  rcases V.eq_empty_or_nonempty with rfl | aux_sym_8036
  · have := hCs 0 1 0 (e * B ^ ((μ : ℝ) - k)) N ∅ hL hN
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    simpa using this
  · refine hCs (slice f u) (V.min' aux_sym_8036) (V.max' aux_sym_8036) _ N V hL hN ?_ ?_
    · intro t ht
      rw [mvpoly_poly_eq_lem_9, eval_eq_lem_47]
      obtain ⟨h1, h2⟩ := ht
      obtain ⟨h_step_50422, h_step_44195, h_step_40033, -⟩ := hV _ (V.min'_mem aux_sym_8036)
      obtain ⟨h_step_21920, -, -, -⟩ := hV _ (V.max'_mem aux_sym_8036)
      have h_step_20935 : B ≤ t := le_trans h_step_40033 h1
      have aux_sym_9449 : 0 < t := by linarith
      have hm0 : (0 : ℝ) ≤ (V.min' aux_sym_8036 : ℝ) := by linarith
      have h_step_12642 : |(u : ℝ) - a * t ^ (lam : ℝ)| ≤ κ * t ^ (lam : ℝ) := by
        rw [aux_iff_lem_1568] at h_step_50422 h_step_21920 ⊢
        have m1 : ((V.min' aux_sym_8036 : ℤ) : ℝ) ^ (lam : ℝ) ≤ t ^ (lam : ℝ) :=
          Real.rpow_le_rpow hm0 h1 hl.le
        have aux_sym_1112 : t ^ (lam : ℝ) ≤ ((V.max' aux_sym_8036 : ℤ) : ℝ) ^ (lam : ℝ) :=
          Real.rpow_le_rpow aux_sym_9449.le h2 hl.le
        have aux_sym_9946 := mul_le_mul_of_nonneg_left m1 (by linarith : (0 : ℝ) ≤ a + κ)
        have aux_sym_3185 := mul_le_mul_of_nonneg_left aux_sym_1112 (by linarith : (0 : ℝ) ≤ a - κ)
        constructor <;> linarith [h_step_50422.2, h_step_21920.1]
      calc e * B ^ ((μ : ℝ) - k) ≤ e * t ^ ((μ : ℝ) - k) := by
            gcongr
        _ ≤ _ := aux_sym_8976 _ _ h_step_12642 (by linarith)
    · intro n hn
      refine ⟨⟨by exact_mod_cast V.min'_le n hn, by exact_mod_cast V.le_max' n hn⟩, ?_⟩
      rw [eval_eq_lem_47]
      exact (hV n hn).2.2.2


theorem aux_le_lem_100 (f : aux_sym_3199) (lam μ : ℚ) (a κ c e aux_sym_8737 B N : ℝ) (k : ℕ) (hl : 0 < (lam : ℝ))
    (aux_sym_2961 : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (h_step_21035 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (h_step_49709 : (k : ℝ) < μ)
    (aux_sym_8976 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ aux_sym_8737 * (1 + (N / L) ^ (1 / k : ℝ)))
    (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧
      c < z.2 ∧ B ≤ z.2 ∧ (z.2 : ℝ) ≤ 2 * B ∧ |aeval ![(z.1 : ℝ), (z.2 : ℝ)] f| ≤ N) :
    (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) * (B + 1) ∧
      (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) *
        (aux_sym_8737 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ))) := by
  have hB0 : 0 < B := by linarith
  have h_step_12468 : 1 ≤ B ^ (lam : ℝ) := Real.one_le_rpow hB hl.le
  have h_step_7046 : (2 * B) ^ (lam : ℝ) ≤ 2 * B ^ (lam : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hB0.le]
    have : (2 : ℝ) ^ (lam : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) aux_sym_2961
    nlinarith [Real.rpow_pos_of_pos hB0 (lam : ℝ)]
  have hxy : (a - κ) * B ^ (lam : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by nlinarith
  have hu : ∀ z ∈ T, (a - κ) * B ^ (lam : ℝ) ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by
    intro z hz
    obtain ⟨h1, -, h3, h4, -⟩ := hT z hz
    obtain ⟨l1, aux_sym_1247⟩ := aux_iff_lem_1568.1 h1
    have p1 : B ^ (lam : ℝ) ≤ (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_le_rpow hB0.le h3 hl.le
    have p2 : (z.2 : ℝ) ^ (lam : ℝ) ≤ (2 * B) ^ (lam : ℝ) :=
      Real.rpow_le_rpow (by linarith) h4 hl.le
    have aux_sym_1323 := mul_le_mul_of_nonneg_left p1 (by linarith : (0 : ℝ) ≤ a - κ)
    have aux_sym_1492 := mul_le_mul_of_nonneg_left (p2.trans h_step_7046) (by linarith : (0 : ℝ) ≤ a + κ)
    constructor <;> linarith
  have hlen : (a + κ) * (2 * B ^ (lam : ℝ)) - (a - κ) * B ^ (lam : ℝ) + 1 ≤
      (a + 3 * κ + 1) * B ^ (lam : ℝ) := by nlinarith
  have hM1 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ B + 1 := by
    intro u
    have := card_le_of_finset_lem_76 ((T.filter fun z => z.1 = u).image Prod.snd) B (2 * B)
      (by linarith) (by
        intro n hn
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
        have := hT z (Finset.mem_filter.1 hz).1
        exact ⟨this.2.2.1, this.2.2.2.1⟩)
    linarith
  have hM2 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤
      aux_sym_8737 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
    intro u
    refine aux_lem_11434 f lam μ a κ c e aux_sym_8737 B N k u hl hκ h_step_21035 he hB hN h_step_49709 aux_sym_8976 hCs _ ?_
    intro v aux_sym_6589
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 aux_sym_6589
    obtain ⟨h_step_36618, hzu⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1, h2, h3, -, h5⟩ := hT z h_step_36618
    subst hzu
    exact ⟨h1, h2, h3, h5⟩
  have h_step_47676 := card_le_of_finset_lem_57 T _ _ _ hxy hu hM1
  have h_step_21206 := card_le_of_finset_lem_57 T _ _ _ hxy hu hM2
  constructor
  · exact h_step_47676.trans (mul_le_mul_of_nonneg_right hlen (by linarith))
  · exact h_step_21206.trans (mul_le_mul_of_nonneg_right hlen (le_trans (Nat.cast_nonneg _) (hM2 0)))

end MvpolyPolyNs81

open MvpolyPolyNs81 in
theorem aux_sym_10241 : auxDef_946 := by
  intro h_step_24630 h_step_12033 hSub aux_sym_812 f lam μ a hTop aux_sym_6910 h_step_32984 ha hk hμ
  obtain ⟨κ, c, e, hκ, h_step_21035, hc, he, hT⟩ := aux_sym_812 f lam μ a hTop aux_sym_6910 ha
  set k := aux_sym_199 f lam μ a with h_step_4589
  have aux_sym_6142 : 0 < k := hk
  have hl : (0 : ℝ) < lam := by exact_mod_cast aux_sym_6910
  have aux_sym_2961 : (lam : ℝ) ≤ 1 := by exact_mod_cast h_step_32984
  have h_step_33373 : (lam : ℝ) + k * (1 + lam) < μ := by exact_mod_cast hμ
  have h_step_20869 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_36929 : κ < a := by linarith
  have h_step_49709 : (k : ℝ) < μ := by nlinarith
  set ε : ℝ := (μ - k * (1 + lam) - lam) / (2 * k) with h_step_14735
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨H, C, hH, hC, h_step_48651⟩ := h_step_24630 f ε hε
  obtain ⟨aux_sym_8737, hCs⟩ := hSub k aux_sym_6142
  have h_step_37019 : 0 ≤ aux_sym_8737 := by
    have := hCs 0 1 0 1 0 ∅ one_pos le_rfl
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    rw [zero_div, Real.zero_rpow (by positivity), add_zero, mul_one, Finset.card_empty,
      Nat.cast_zero] at this
    exact this
  set ρ : ℝ := (μ : ℝ) - k * lam - ε * k - k with h_step_44124
  have hρ : (lam : ℝ) < ρ := by
    have : ε * k = (μ - k * (1 + lam) - lam) / 2 := by
      rw [h_step_14735]
      field_simp
    rw [h_step_44124, this]
    linarith
  have h_step_22640 : 0 < ρ := by linarith
  set C1 : ℝ := C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e with h_step_37963
  have aux_sym_9197 : 0 < C1 := by
    have : 0 < 2 + a + κ := by linarith
    positivity
  have h_step_13691 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_6577 lam a κ c → val H z ≠ 0 →
      (z.2 : ℝ) ^ ρ ≤ C1 * |(val f z : ℝ)| := by
    intro z hz h_step_21811
    have aux_sym_10764 := h_step_48651 z h_step_21811 k 0
    simp only [Function.iterate_zero_apply, add_zero, pow_zero, mul_one] at aux_sym_10764
    exact aux_sym_33 f lam μ a κ c e C ε k aux_sym_2961 hκ h_step_36929 hc he hC hε
      (fun u v h1 h2 => (hT u v h1 h2).1) z hz aux_sym_10764
  set δ : ℝ := min (1 - lam / ρ) (1 - (1 + lam) / μ) with h_step_52427
  have hδ : 0 < δ := lt_min (by rw [sub_pos, div_lt_one h_step_22640]; exact hρ)
    (by rw [sub_pos, div_lt_one (by linarith)]; nlinarith)
  set h_step_44938 : ℝ := a + 3 * κ + 1 with hKu
  set K2 : ℝ := 2 * h_step_44938 + h_step_44938 * aux_sym_8737 * (C1 ^ ((lam : ℝ) / ρ) + e ^ (-(1 / k : ℝ))) with hK2
  refine ⟨κ, c, hκ, by linarith, ?_⟩
  refine h_step_12033 f H (auxDef_6577 lam a κ c) δ (max K2 (C1 ^ (1 / ρ))) (1 / ρ) hH hδ ?_ ?_ ?_
  · intro z hz
    simp only [auxDef_6577, Set.mem_ofPred_eq] at hz
    have : (1 : ℝ) < z.2 := by linarith [hz.2]
    exact_mod_cast this.le
  · intro z hz h_step_21811
    have h1 := h_step_13691 z hz h_step_21811
    simp only [auxDef_6577, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
    have aux_sym_10642 : 0 < (z.2 : ℝ) := by linarith [hz.2]
    have hF : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ ρ) ^ (1 / ρ) := by
          rw [← Real.rpow_mul aux_sym_10642.le, mul_one_div_cancel h_step_22640.ne', Real.rpow_one]
      _ ≤ (C1 * (1 + |(val f z : ℝ)|)) ^ (1 / ρ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg aux_sym_10642.le _) (h1.trans (by nlinarith)) (by positivity)
      _ = C1 ^ (1 / ρ) * (1 + |(val f z : ℝ)|) ^ (1 / ρ) := Real.mul_rpow aux_sym_9197.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  · intro N B hN hB T hTm
    have h_step_45713 := aux_le_lem_100 f lam μ a κ c e aux_sym_8737 B N k hl aux_sym_2961 hκ h_step_36929 he hB (by linarith) h_step_49709
      (fun u v h1 h2 => (hT u v h1 h2).2) hCs T (by
        intro z hz
        obtain ⟨h_step_3067, -, h_step_46842, h_step_3994, h_step_40543⟩ := hTm z hz
        simp only [auxDef_6577, Set.mem_ofPred_eq, Rat.cast_intCast] at h_step_3067
        rw [aeval_eq_lem_155] at h_step_46842
        exact ⟨h_step_3067.1, h_step_3067.2, h_step_3994, h_step_40543, h_step_46842⟩)
    have h_step_3918 : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg (by linarith) _
    rcases T.eq_empty_or_nonempty with h_step_39840 | ⟨z, hz⟩
    · rw [h_step_39840, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (le_max_of_le_right (Real.rpow_nonneg aux_sym_9197.le _)) h_step_3918
    · obtain ⟨h_step_3067, h_step_44395, h_step_46842, h_step_31160, -⟩ := hTm z hz
      have hBN : B ^ ρ ≤ C1 * N := by
        calc B ^ ρ ≤ (z.2 : ℝ) ^ ρ := Real.rpow_le_rpow (by linarith) h_step_31160 h_step_22640.le
          _ ≤ C1 * |(val f z : ℝ)| := h_step_13691 z h_step_3067 h_step_44395
          _ ≤ C1 * N := mul_le_mul_of_nonneg_left h_step_46842 aux_sym_9197.le
      have := aux_le_lem_8524 lam μ ρ e aux_sym_8737 C1 h_step_44938 B N T.card k aux_sym_6142 hl h_step_33373 hρ he h_step_37019 aux_sym_9197
        (by linarith) hB hN hBN h_step_45713.1 h_step_45713.2
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_3918)

end aux_sym_5167.AuxNs288.AuxNs4518
