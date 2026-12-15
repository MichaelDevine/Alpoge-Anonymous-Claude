import Proofs.LinearRecurrence.WittSubspaceNs940SymbolsMvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open MvPolynomial _root_.NumberField IsDedekindDomain
namespace PolynomialRingsNs352

private theorem abs_eq_lem_338 {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) :
    a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

private theorem polynomial_rings_eq_lem_4290 {L : Type} [Field L] [NumberField L] (w : primeSpectrumDef_62 L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) : wittSubspaceDef_478 w q a = -wittSubspaceDef_478 w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases abs_eq_lem_338 h with rfl | rfl <;> simp
  rw [wittSubspaceDef_478, wittSubspaceDef_478, IsSubmoduleAbsSubmoduleExistsPred6, this, WithZero.log_inv, ← neg_div, IsSubmoduleAbsSubmoduleExistsPred6,
      IsSubmoduleAbsSubmoduleExistsPred6]
  push_cast
  rfl

private theorem log_norm_eq_lem_10 {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases abs_eq_lem_338 h with rfl | rfl <;> simp

private theorem val_eq_of_prime_spectrum_ideal_lem_26 {L : Type} [Field L] [NumberField L] (w : primeSpectrumDef_62 L) (y :
    L)
    {N : ℕ} (hN : N ≠ 0) : w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
    fun h => by rw [h, one_pow]⟩

theorem card_supp_le_of_mvpoly_poly_lem_30 {s κ : ℕ} {H : MvPolynomial (Fin s) ℤ} (h : H.totalDegree ≤ κ) :
    H.support.card ≤ (κ + 1) ^ s := by
  have := Finset.card_le_card_of_injOn (s := H.support)
    (t := Fintype.piFinset fun _ : Fin s => Finset.range (κ + 1))
    (fun a => (a : Fin s → ℕ)) (fun a ha => ?_) fun a _ b _ e => DFunLike.coe_injective e
  · simpa using this
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_)
    exact Nat.lt_succ_of_le ((monomial_le_degreeOf i ha).trans
      ((degreeOf_le_totalDegree H i).trans h))

theorem polynomial_rings_prop_of_log_lem {s κ m X : ℕ} {J : ℝ} {t : Fin s → ℚ} (hs : 0 < s)
    (hm : 0 < m) (hX : 2 ≤ X) (matrix_eq_zero_lem_168 : J ≤ m * Real.log X) (h : WittSubspaceNs940.IsMvpolyPolyInfPlaceExistsPred10 κ m J t) :
    IsMvpolyPolyExistsPred246 X (κ * s + 1) t := by
  obtain ⟨H, H0, ⟨hd, hc⟩, MatrixLinearNs2648⟩ := h
  refine ⟨H, H0, ⟨hd.trans ((Nat.le_mul_of_pos_right κ hs).trans (Nat.le_succ _)), ?_⟩, MatrixLinearNs2648⟩
  have coef : ∀ a, (H.coeff a).natAbs ≤ X := fun a => by
    have h₁ : Arithmetic2.artinGaloisDef (H.coeff a) ≤ Real.log X :=
      le_of_mul_le_mul_left ((hc a).trans matrix_eq_zero_lem_168) (Nat.cast_pos.2 hm)
    have h₂ := (le_max_right _ _).trans
      ((Real.log_le_log_iff (by positivity) (Nat.cast_pos.2 (by omega : 0 < X))).1 h₁)
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h₂
    exact_mod_cast h₂
  refine (Finset.sum_le_card_nsmul _ _ X fun a _ => coef a).trans ?_
  rw [smul_eq_mul, pow_succ, pow_mul]
  exact Nat.mul_le_mul_right X ((card_supp_le_of_mvpoly_poly_lem_30 hd).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hX κ)) s))

private theorem matrix_linear_le_lem_536 {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (finrank_le_lem_260 : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b) (hY : J / (n + 2) ≤ Y) (matrix_eq_zero_lem_168 : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) :
    J / b ≤ s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have matrix_linear_eq_lem_4104 : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have ConvexMeasureNs1902 : 0 ≤ J := le_trans (by positivity) matrix_eq_zero_lem_168
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ matrix_linear_eq_lem_4104 (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have IsPolynomialRingsExistsPred146 : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left IsPolynomialRingsExistsPred146 (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ matrix_linear_eq_lem_4104]
    refine le_trans ?_ matrix_eq_zero_lem_168
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this matrix_linear_eq_lem_4104.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {monoAbsDef : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

private theorem mvpolyPolyAbsDef_2 (hH : IsLogHeightFinrankLogLePred2 G) (hS : IsGaloisFinrankExistsPred G) (hW : IsMvpolyPolyInfPlaceNeZeroPred4 d G monoAbsDef)
    (hP : WittSubspaceNs686) (hF : LinearRecurrenceStruct4) (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1)
    {X b s r m n : ℕ} (S₀ : MatrixLinearStateNs X b s r (coeffDef_90 d x₀)) (hsr : s + r = d) (hs : 0 < s)
    (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : AbcStatement.ht x₀ / (n + 2) ≤ AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d)
    (matrix_eq_zero_lem_168 : 100 * ((G b : ℝ) + 1) ^ 5 ≤ AbcStatement.ht x₀) (h_le_hyp_6646 : Real.log X ≤ AbcStatement.ht x₀)
    (ht : monoAbsDef (G b) m * Real.log X ≤ AbcStatement.ht x₀) :
    IsMvpolyPolyExistsPred246 X (G b) S₀.combinatorics_graph_eq_of_finrank_lem ∨ WittSubspaceNs940.IsMvpolyPolyInfPlaceExistsPred10 (G (G b)) m (AbcStatement.ht x₀)
        S₀.combinatorics_graph_eq_of_finrank_lem := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, polynomial_rings_eq_of_mvpoly_poly_lem_560, hat, hgen, diff_det_eq_of_matrix_lem_6, hfr⟩
  obtain ⟨w, H, τ, AbsStruct68, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen diff_det_eq_of_matrix_lem_6
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, h_step_hyp_25648⟩ := hfr AbsStruct68 hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX polynomial_rings_eq_of_mvpoly_poly_lem_560 ht hat
    (hH X b s r d F x₀ S₀ hd hX hb h_le_hyp_6646) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, h_step_hyp_4030⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).value_2 ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [h_step_hyp_4030])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.IsValEqPred2 Empty.elim S₀.combinatorics_graph_eq_of_finrank_lem ϑ (w q) (β q) =
        IsValEqPred ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [ArtinGaloisNs3096.IsValEqPred2, IsValEqPred]
      refine if_congr ?_ rfl rfl
      simp only [hβ, LinearRecurrenceSymbolsNs.value_2, val_eq_of_prime_spectrum_ideal_lem_26 _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right
        (q := fun a => (w q).valuation L ((H q a).ArtinGaloisStruct12 ζ fun i => σ i x₀) = 1)
    simp only [fun q => polynomial_rings_eq_lem_4290 (w q) (q : Nat.Primes) (hph q), eps, log_norm_eq_lem_10 τ h_step_hyp_25648,
      sub_neg_eq_add]
    exact (matrix_linear_le_lem_536 hs (by omega) hat.card (hn.trans hG) hY matrix_eq_zero_lem_168).trans hsum

theorem polynomial_rings_exists_lem_776 {J : ℝ} {Q X : ℕ} (hQ : 0 < Q) (hX : 2 ≤ X)
    (h : 4 * Q * Real.log X ≤ J) :
    ∃ X' : ℕ, X ≤ X' ∧ Q * Real.log X' ≤ J ∧ J ≤ (2 * Q : ℕ) * Real.log X' := by
  have CoreArithmeticNs3418 : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have sqrtNormIntegralDef : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos PolynomialRingsNs1210
  have convexMeasureDef_642 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy : 4 * Real.log X ≤ J / Q := (le_div_iff₀ CoreArithmeticNs3418).2 (by linarith)
  have h_step_hyp_30444 : X ≤ ⌊Real.exp (J / Q)⌋₊ :=
    Nat.le_floor ((Real.log_le_iff_le_exp (by linarith)).1 (by linarith))
  have h_exp_le_hyp_100 : (2 : ℝ) ≤ ⌊Real.exp (J / Q)⌋₊ := PolynomialRingsNs1210.trans (Nat.cast_le.2 h_step_hyp_30444)
  refine ⟨_, h_step_hyp_30444, ?_, ?_⟩
  · rw [← le_div_iff₀' CoreArithmeticNs3418, Real.log_le_iff_le_exp (by linarith)]
    exact Nat.floor_le (Real.exp_pos _).le
  · have h₁ : J / Q ≤ Real.log 2 + Real.log ⌊Real.exp (J / Q)⌋₊ := by
      rw [← Real.log_mul two_ne_zero (by linarith), Real.le_log_iff_exp_le (by linarith)]
      linarith [Nat.lt_floor_add_one (Real.exp (J / Q))]
    have h₂ : J / Q ≤ 2 * Real.log ⌊Real.exp (J / Q)⌋₊ := by linarith
    rw [div_le_iff₀ CoreArithmeticNs3418] at h₂
    push_cast
    linarith

def polynomial_rings_exists_lem_6 (b : ℕ) (a : Fin d → ℚ) : MatrixLinearStateNs 2 b d 0 a where
  left := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.sumEmpty (Fin d) (Fin 0)) (Equiv.refl _)
  right := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.refl _) (Equiv.sumEmpty (Fin d) (Fin 0))
  inv := by
    have one : ∀ i j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℤ) i j).natAbs ≤ 2 ^ b := fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      · exact Nat.one_le_two_pow
      · exact Nat.zero_le _
    exact ⟨by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv],
      by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv],
      fun _ _ => one _ _, fun _ _ => one _ _⟩
  scale := 1
  prop_fld_222 := ⟨one_ne_zero, Nat.one_le_two_pow⟩
  eqn := Fin.elim0
  prop_fld_488 := fun i => i.elim0

end PolynomialRingsNs352
open PolynomialRingsNs352

theorem polynomial_rings_le_lem_1456 : PolynomialRingsNs352 := by
  intro d G monoAbsDef _ hG hD IsConvexMeasureExistsPred82 hH hS hW hP hF hM n F _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have sq : ∀ b, b * b + b + 1 ≤ G b := fun b =>
    le_trans (by nlinarith [Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num : 2 ≤ 5)]) (hG b)
  have up : ∀ b, b < G b := fun b => by have := sq b; omega
  have pos : ∀ s b, 0 < absDef_480 G monoAbsDef s b := by
    rintro (_ | s) b
    · exact (Nat.zero_le _).trans_lt (up b)
    · have := up (G b)
      rw [absDef_480]
      omega
  have IsPolynomialRingsExistsPred146 : 0 ≤ AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (Arithmetic2.log_le_lem_490 x₀) (div_nonneg
      (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg d))
  have C0 : (0 : ℝ) ≤ linearRecurrenceDef_166 G monoAbsDef d n := Nat.cast_nonneg _
  have hC : (linearRecurrenceDef_166 G monoAbsDef d n : ℝ) ≤ AbcStatement.ht x₀ := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by
      positivity
    linarith
  have hY : AbcStatement.ht x₀ / (n + 2) ≤
      AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : (n + 2) / (n + 1) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) ≤
        AbcStatement.ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have card_le_lem_1152 : ∀ s r b X : ℕ, s + r = d → d + 2 * n + 5 ≤ b → 2 ≤ X →
      MatrixLinearStateNs X b s r (coeffDef_90 d x₀) →
      absDef_480 G monoAbsDef s b * Real.log X ≤ AbcStatement.ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro r b X hr hb hX S matrix_eq_zero_lem_168
      obtain rfl : r = d := by omega
      exact (IsConvexMeasureExistsPred82 X b r F x₀ hd hX (by omega) S).not_ge matrix_eq_zero_lem_168
    | succ s ih =>
      intro r b X hr hb hX S matrix_eq_zero_lem_168
      have matrix_linear_eq_lem_662 : G^[4] b = G (G (G (G b))) := rfl
      rw [absDef_480, matrix_linear_eq_lem_662] at matrix_eq_zero_lem_168
      have CoreArithmeticNs3418 := pos s (G (G (G (G b))))
      generalize hQ : absDef_480 G monoAbsDef s (G (G (G (G b)))) = Q at matrix_eq_zero_lem_168 CoreArithmeticNs3418
      push_cast at matrix_eq_zero_lem_168
      have sqrtNormIntegralDef : 1 / 2 ≤ Real.log X :=
        le_trans (by linarith [Real.log_two_gt_d9])
          (Real.log_le_log two_pos (by exact_mod_cast hX))
      have convexMeasureDef_642 : 0 ≤ Real.log X := by linarith
      have t1 : 0 ≤ monoAbsDef (G b) (2 * Q) * Real.log X := by positivity
      have t2 : Real.log X ≤ Q * Real.log X := le_mul_of_one_le_left convexMeasureDef_642 (Nat.one_le_cast.2 CoreArithmeticNs3418)
      have matrix_linear_le_lem_2088 : (G (G b) : ℝ) * (1 / 2) ≤ G (G b) * Real.log X :=
        mul_le_mul_of_nonneg_left sqrtNormIntegralDef (Nat.cast_nonneg _)
      have matrix_linear_lt_lem_352 : 100 * ((G b : ℝ) + 1) ^ 5 ≤ G (G b) := by exact_mod_cast hG (G b)
      have matrix_linear_eq_lem_12402 : (0 : ℝ) ≤ G (G b) := Nat.cast_nonneg _
      obtain ⟨X', h_step_hyp_30444, hX1, hX2⟩ := polynomial_rings_exists_lem_776 (J := AbcStatement.ht x₀) CoreArithmeticNs3418 hX (by linarith)
      have u1 := up b
      have core_arithmetic_eq_lem_20322 := up (G b)
      have wittMvpolyPolyDef_84 := up (G (G b))
      have u4 := up (G (G (G b)))
      have hrel : IsMvpolyPolyExistsPred246 X' (G (G (G b))) S.combinatorics_graph_eq_of_finrank_lem := by
        rcases mvpolyPolyAbsDef_2 (m := 2 * Q) hH hS hW hP hF hd h0 h1 S hr s.succ_pos hX (by omega) u1.le
          (by omega) hY (by linarith) (by linarith) (by linarith) with h | h
        · exact hM.2 _ _ _ _ _ _ hX h_step_hyp_30444 (by omega) h
        · refine hM.2 _ _ _ _ _ _ (hX.trans h_step_hyp_30444) le_rfl ?_
            (polynomial_rings_prop_of_log_lem s.succ_pos (by omega) (hX.trans h_step_hyp_30444) hX2 h)
          have := Nat.mul_le_mul_left (G (G b)) (by omega : s + 1 ≤ G (G b))
          have := sq (G (G b))
          omega
      obtain ⟨S', hS'⟩ := hM.1 X X' b (G (G (G b))) _ _ _ _ S hX h_step_hyp_30444 (by omega)
      obtain ⟨S''⟩ := hD X' _ s r d _ S' hr (hX.trans h_step_hyp_30444) (by omega) (hS' ▸ hrel)
      exact ih (r + 1) _ X' (by omega) (by omega) (hX.trans h_step_hyp_30444) S'' (hQ ▸ hX1)
  refine card_le_lem_1152 d 0 _ 2 rfl le_rfl le_rfl (polynomial_rings_exists_lem_6 _ _) (le_trans (mul_le_of_le_one_right C0 ?_) hC)
  push_cast
  linarith [Real.log_two_lt_d9]

end ExplicitBounds.WittSubspaceNs940
