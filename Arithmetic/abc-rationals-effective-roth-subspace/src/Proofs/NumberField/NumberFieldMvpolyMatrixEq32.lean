import Proofs.Galois.GaloisNumberFieldMvpoly13

section

noncomputable section
namespace aux_sym_4781.aux_sym_8528
open MvPolynomial _root_.NumberField IsDedekindDomain
namespace AuxNs1150

private theorem aux_sym_2437 {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) :
    a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

private theorem eq_of_number_field_lem_37 {L : Type} [Field L] [NumberField L] (w : numberFieldDef_206 L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) : aux_sym_4704 w q a = -aux_sym_4704 w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases aux_sym_2437 h with rfl | rfl <;> simp
  rw [aux_sym_4704, aux_sym_4704, aux_sym_5622, this, WithZero.log_inv, ← neg_div, aux_sym_5622,
      aux_sym_5622]
  push_cast
  rfl

private theorem norm_log_eq_of_ring_hom_lem {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases aux_sym_2437 h with rfl | rfl <;> simp

private theorem aux_lem_33063 {L : Type} [Field L] [NumberField L] (w : numberFieldDef_206 L) (y :
    L)
    {N : ℕ} (hN : N ≠ 0) : w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
    fun h => by rw [h, one_pow]⟩

theorem aux_le_lem_8643 {s κ : ℕ} {H : MvPolynomial (Fin s) ℤ} (h : H.totalDegree ≤ κ) :
    H.support.card ≤ (κ + 1) ^ s := by
  have := Finset.card_le_card_of_injOn (s := H.support)
    (t := Fintype.piFinset fun _ : Fin s => Finset.range (κ + 1))
    (fun a => (a : Fin s → ℕ)) (fun a ha => ?_) fun a _ b _ e => DFunLike.coe_injective e
  · simpa using this
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_)
    exact Nat.lt_succ_of_le ((monomial_le_degreeOf i ha).trans
      ((degreeOf_le_totalDegree H i).trans h))

theorem of_log_lem_5 {s κ m X : ℕ} {J : ℝ} {t : Fin s → ℚ} (hs : 0 < s)
    (hm : 0 < m) (hX : 2 ≤ X) (aux_sym_5952 : J ≤ m * Real.log X) (h : aux_sym_8528.mvpolyDef_267 κ m J t) :
    mvpolyDef_257 X (κ * s + 1) t := by
  obtain ⟨H, H0, ⟨hd, hc⟩, aux_sym_9913⟩ := h
  refine ⟨H, H0, ⟨hd.trans ((Nat.le_mul_of_pos_right κ hs).trans (Nat.le_succ _)), ?_⟩, aux_sym_9913⟩
  have coef : ∀ a, (H.coeff a).natAbs ≤ X := fun a => by
    have h₁ : aux_sym_5167.aux_sym_17 (H.coeff a) ≤ Real.log X :=
      le_of_mul_le_mul_left ((hc a).trans aux_sym_5952) (Nat.cast_pos.2 hm)
    have h₂ := (le_max_right _ _).trans
      ((Real.log_le_log_iff (by positivity) (Nat.cast_pos.2 (by omega : 0 < X))).1 h₁)
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h₂
    exact_mod_cast h₂
  refine (Finset.sum_le_card_nsmul _ _ X fun a _ => coef a).trans ?_
  rw [smul_eq_mul, pow_succ, pow_mul]
  exact Nat.mul_le_mul_right X ((aux_le_lem_8643 hd).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hX κ)) s))

private theorem aux_sym_2476 {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (aux_sym_8090 : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b) (hY : J / (n + 2) ≤ Y) (aux_sym_5952 : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) :
    J / b ≤ s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have aux_sym_3389 : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have aux_sym_9461 : 0 ≤ J := le_trans (by positivity) aux_sym_5952
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ aux_sym_3389 (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have aux_sym_3415 : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left aux_sym_3415 (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ aux_sym_3389]
    refine le_trans ?_ aux_sym_5952
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this aux_sym_3389.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {aux_sym_7575 : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

private theorem aux_sym_282 (hH : numberFieldFinrankLogDef_93 G) (hS : galoisNumberFieldMatrixDef G) (hW : numberFieldSumDef_15 d G aux_sym_7575)
    (hP : AuxNs4039) (hF : numberFieldAlgHomDef_10) (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1)
    {X b s r m n : ℕ} (S₀ : AuxNs343 X b s r (aux_sym_10132 d x₀)) (hsr : s + r = d) (hs : 0 < s)
    (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : aux_sym_4157.ht x₀ / (n + 2) ≤ aux_sym_4157.ht x₀ - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| / d)
    (aux_sym_5952 : 100 * ((G b : ℝ) + 1) ^ 5 ≤ aux_sym_4157.ht x₀) (h_step_23792 : Real.log X ≤ aux_sym_4157.ht x₀)
    (ht : aux_sym_7575 (G b) m * Real.log X ≤ aux_sym_4157.ht x₀) :
    mvpolyDef_257 X (G b) S₀.aux_sym_313 ∨ aux_sym_8528.mvpolyDef_267 (G (G b)) m (aux_sym_4157.ht x₀)
        S₀.aux_sym_313 := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, aux_sym_4595, hat, hgen, aux_sym_6395, hfr⟩
  obtain ⟨w, H, τ, aux_sym_6592, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen aux_sym_6395
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, h_step_22666⟩ := hfr aux_sym_6592 hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX aux_sym_4595 ht hat
    (hH X b s r d F x₀ S₀ hd hX hb h_step_23792) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, h_step_3546⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).aux_sym_42 ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [h_step_3546])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.auxDef_10019 Empty.elim S₀.aux_sym_313 ϑ (w q) (β q) =
        auxDef_5966 ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [AuxNs6735.auxDef_10019, auxDef_5966]
      refine if_congr ?_ rfl rfl
      simp only [hβ, AuxNs323.aux_sym_42, aux_lem_33063 _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right
        (q := fun a => (w q).valuation L ((H q a).aux_sym_363 ζ fun i => σ i x₀) = 1)
    simp only [fun q => eq_of_number_field_lem_37 (w q) (q : Nat.Primes) (hph q), eps, norm_log_eq_of_ring_hom_lem τ h_step_22666,
      sub_neg_eq_add]
    exact (aux_sym_2476 hs (by omega) hat.card (hn.trans hG) hY aux_sym_5952).trans hsum

theorem aux_lem_29971 {J : ℝ} {Q X : ℕ} (hQ : 0 < Q) (hX : 2 ≤ X)
    (h : 4 * Q * Real.log X ≤ J) :
    ∃ X' : ℕ, X ≤ X' ∧ Q * Real.log X' ≤ J ∧ J ≤ (2 * Q : ℕ) * Real.log X' := by
  have aux_sym_9284 : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have aux_sym_5471 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have aux_sym_1247 : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos aux_sym_5471
  have aux_sym_7933 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy : 4 * Real.log X ≤ J / Q := (le_div_iff₀ aux_sym_9284).2 (by linarith)
  have h_step_26865 : X ≤ ⌊Real.exp (J / Q)⌋₊ :=
    Nat.le_floor ((Real.log_le_iff_le_exp (by linarith)).1 (by linarith))
  have h_step_38139 : (2 : ℝ) ≤ ⌊Real.exp (J / Q)⌋₊ := aux_sym_5471.trans (Nat.cast_le.2 h_step_26865)
  refine ⟨_, h_step_26865, ?_, ?_⟩
  · rw [← le_div_iff₀' aux_sym_9284, Real.log_le_iff_le_exp (by linarith)]
    exact Nat.floor_le (Real.exp_pos _).le
  · have h₁ : J / Q ≤ Real.log 2 + Real.log ⌊Real.exp (J / Q)⌋₊ := by
      rw [← Real.log_mul two_ne_zero (by linarith), Real.le_log_iff_exp_le (by linarith)]
      linarith [Nat.lt_floor_add_one (Real.exp (J / Q))]
    have h₂ : J / Q ≤ 2 * Real.log ⌊Real.exp (J / Q)⌋₊ := by linarith
    rw [div_le_iff₀ aux_sym_9284] at h₂
    push_cast
    linarith

def aux_decl_134 (b : ℕ) (a : Fin d → ℚ) : AuxNs343 2 b d 0 a where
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
  fld_286 := ⟨one_ne_zero, Nat.one_le_two_pow⟩
  eqn := Fin.elim0
  poly_fld_5 := fun i => i.elim0

end AuxNs1150
open AuxNs1150

theorem aux_lem_25128 : AuxNs1150 := by
  intro d G aux_sym_7575 _ hG hD aux_sym_5944 hH hS hW hP hF hM n F _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have sq : ∀ b, b * b + b + 1 ≤ G b := fun b =>
    le_trans (by nlinarith [Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num : 2 ≤ 5)]) (hG b)
  have up : ∀ b, b < G b := fun b => by have := sq b; omega
  have pos : ∀ s b, 0 < auxDef_11820 G aux_sym_7575 s b := by
    rintro (_ | s) b
    · exact (Nat.zero_le _).trans_lt (up b)
    · have := up (G b)
      rw [auxDef_11820]
      omega
  have aux_sym_3415 : 0 ≤ aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (aux_sym_5167.le_of_number_field_lem_37 x₀) (div_nonneg
      (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg d))
  have C0 : (0 : ℝ) ≤ auxDef_10187 G aux_sym_7575 d n := Nat.cast_nonneg _
  have hC : (auxDef_10187 G aux_sym_7575 d n : ℝ) ≤ aux_sym_4157.ht x₀ := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d) := by
      positivity
    linarith
  have hY : aux_sym_4157.ht x₀ / (n + 2) ≤
      aux_sym_4157.ht x₀ - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| / d := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : (n + 2) / (n + 1) * (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d) ≤
        aux_sym_4157.ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have aux_sym_10209 : ∀ s r b X : ℕ, s + r = d → d + 2 * n + 5 ≤ b → 2 ≤ X →
      AuxNs343 X b s r (aux_sym_10132 d x₀) →
      auxDef_11820 G aux_sym_7575 s b * Real.log X ≤ aux_sym_4157.ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro r b X hr hb hX S aux_sym_5952
      obtain rfl : r = d := by omega
      exact (aux_sym_5944 X b r F x₀ hd hX (by omega) S).not_ge aux_sym_5952
    | succ s ih =>
      intro r b X hr hb hX S aux_sym_5952
      have aux_sym_755 : G^[4] b = G (G (G (G b))) := rfl
      rw [auxDef_11820, aux_sym_755] at aux_sym_5952
      have aux_sym_9284 := pos s (G (G (G (G b))))
      generalize hQ : auxDef_11820 G aux_sym_7575 s (G (G (G (G b)))) = Q at aux_sym_5952 aux_sym_9284
      push_cast at aux_sym_5952
      have aux_sym_1247 : 1 / 2 ≤ Real.log X :=
        le_trans (by linarith [Real.log_two_gt_d9])
          (Real.log_le_log two_pos (by exact_mod_cast hX))
      have aux_sym_7933 : 0 ≤ Real.log X := by linarith
      have t1 : 0 ≤ aux_sym_7575 (G b) (2 * Q) * Real.log X := by positivity
      have t2 : Real.log X ≤ Q * Real.log X := le_mul_of_one_le_left aux_sym_7933 (Nat.one_le_cast.2 aux_sym_9284)
      have aux_sym_9222 : (G (G b) : ℝ) * (1 / 2) ≤ G (G b) * Real.log X :=
        mul_le_mul_of_nonneg_left aux_sym_1247 (Nat.cast_nonneg _)
      have aux_sym_8421 : 100 * ((G b : ℝ) + 1) ^ 5 ≤ G (G b) := by exact_mod_cast hG (G b)
      have aux_sym_9739 : (0 : ℝ) ≤ G (G b) := Nat.cast_nonneg _
      obtain ⟨X', h_step_26865, hX1, hX2⟩ := aux_lem_29971 (J := aux_sym_4157.ht x₀) aux_sym_9284 hX (by linarith)
      have u1 := up b
      have aux_sym_8753 := up (G b)
      have aux_sym_10939 := up (G (G b))
      have u4 := up (G (G (G b)))
      have hrel : mvpolyDef_257 X' (G (G (G b))) S.aux_sym_313 := by
        rcases aux_sym_282 (m := 2 * Q) hH hS hW hP hF hd h0 h1 S hr s.succ_pos hX (by omega) u1.le
          (by omega) hY (by linarith) (by linarith) (by linarith) with h | h
        · exact hM.2 _ _ _ _ _ _ hX h_step_26865 (by omega) h
        · refine hM.2 _ _ _ _ _ _ (hX.trans h_step_26865) le_rfl ?_
            (of_log_lem_5 s.succ_pos (by omega) (hX.trans h_step_26865) hX2 h)
          have := Nat.mul_le_mul_left (G (G b)) (by omega : s + 1 ≤ G (G b))
          have := sq (G (G b))
          omega
      obtain ⟨S', hS'⟩ := hM.1 X X' b (G (G (G b))) _ _ _ _ S hX h_step_26865 (by omega)
      obtain ⟨S''⟩ := hD X' _ s r d _ S' hr (hX.trans h_step_26865) (by omega) (hS' ▸ hrel)
      exact ih (r + 1) _ X' (by omega) (by omega) (hX.trans h_step_26865) S'' (hQ ▸ hX1)
  refine aux_sym_10209 d 0 _ 2 rfl le_rfl le_rfl (aux_decl_134 _ _) (le_trans (mul_le_of_le_one_right C0 ?_) hC)
  push_cast
  linarith [Real.log_two_lt_d9]

end aux_sym_4781.aux_sym_8528
