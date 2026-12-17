import Proofs.Galois.GaloisNumberFieldMvpoly12

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs276
open Polynomial NumberField IsDedekindDomain aux_sym_9190.AuxNs4048

namespace AuxNs6380

section AuxNs6470
variable {L : Type} [Field L] [NumberField L]

theorem aux_lem_136 (w : HeightOneSpectrum (𝓞 L)) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (y * z) = aux_sym_8528.aux_sym_5622 w y + aux_sym_8528.aux_sym_5622 w z := by
  unfold aux_sym_8528.aux_sym_5622
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem aux_lem_27630 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : aux_sym_8528.auxDef_100 w q) :
    0 < aux_sym_8528.aux_sym_5622 w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have aux_sym_8036 : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have h := (WithZero.log_lt_log aux_sym_8036 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold aux_sym_8528.aux_sym_5622
  omega

theorem aux_eq_lem_292 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : aux_sym_8528.auxDef_100 w q) {y : L}
    (hy : y ≠ 0) :
    aux_sym_8528.aux_sym_4704 w q ((q : L) * y) = 1 + aux_sym_8528.aux_sym_4704 w q y := by
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h : (0 : ℝ) < aux_sym_8528.aux_sym_5622 w (q : L) := by exact_mod_cast aux_lem_27630 hq
  unfold aux_sym_8528.aux_sym_4704
  rw [aux_lem_136 w aux_sym_2439 hy]
  push_cast
  field_simp

theorem aux_eq_zero_lem_1895 {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    aux_sym_8528.aux_sym_4704 w q y = 0 := by
  simp [aux_sym_8528.aux_sym_4704, aux_sym_8528.aux_sym_5622, h]

theorem aux_eq_zero_lem_491 {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h₀ : w.valuation L y = 1)
    (h₁ : w.valuation L (1 - y) = 1) : aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 w q) y = 0 :=
        by
  simp [aux_sym_8528.auxDef_2750, aux_eq_zero_lem_1895 q h₀, aux_eq_zero_lem_1895 q h₁]

theorem eq_of_number_field_alg_hom_lem_3 {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] L)
    (P : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F}
    (hy : P.valuation F y = 1) : w.valuation L (ψ y) = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₁ : 1 ≤ w.valuation L (ψ y) := not_lt.1 fun h => (hP y).2 h |>.ne hy
  have h₂ : 1 ≤ w.valuation L (ψ y⁻¹) :=
      not_lt.1 fun h => (hP y⁻¹).2 h |>.ne (by rw [map_inv₀, hy, inv_one])
  have h₃ : w.valuation L (ψ y) * w.valuation L (ψ y⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, map_one]
  exact le_antisymm (h₃ ▸ le_mul_of_one_le_right' h₂) h₁

end AuxNs6470

theorem le_of_number_field_lem_110 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) :
    0 ≤ numberFieldDef_115 P q x₀ := by
  unfold numberFieldDef_115
  split_ifs
  · have h : (1 : ℝ) / (aux_sym_8528.aux_sym_5622 P (q : F) : ℝ) ≤ 1 := by
      rcases le_or_gt (aux_sym_8528.aux_sym_5622 P (q : F)) 0 with h | h
      · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one (by exact_mod_cast h)).trans zero_le_one
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    linarith
  · exact zero_le_one

section Padic
variable {q : ℕ} [Fact q.Prime]

theorem aux_le_lem_5871 {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
        (neg_nonpos.2 ht)

theorem aux_lt_lem_205 {t : ℚ} (ht : 0 ≤ padicValRat q t) :
    padicNorm q (q * t) < 1 := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  have h₁ := aux_le_lem_5871 (q := q) ht
  have h₂ : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  exact (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg q)) h₁).trans_lt h₂

end Padic

theorem sum_eq_lem_223 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) : auxDef_7086 t (fun l => ∑ b, c b * v b l) f = ∑ b,
        c b * auxDef_7086 t (v b) f := by
  unfold auxDef_7086
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem aux_eq_lem_7984 {d : ℕ} (t u : Fin d → ℚ) (r : ℚ) (f : MvPolynomial (Fin d) ℚ) :
    auxDef_7086 t (r • u) f = r * auxDef_7086 t u f := by
  unfold auxDef_7086
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem eq_of_mvpoly_matrix_lem_12 {d s : ℕ} {ι : Type} (t : Fin d → ℚ) (C' : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ)
    (f : MvPolynomial (Fin d) ℚ) (l : ι)
    (hl : ∀ b, V b l / x l = auxDef_7086 t (v b) f) (a : Fin s) :
    auxDef_7086 t ((C' * v) a) f = (C' * V) a l / x l := by
  have h : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  rw [h, sum_eq_lem_223]
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc, hl]

end AuxNs6380

open AuxNs6380 in
theorem aux_lem_24335 : AuxNs6380 := by
  intro h_step_36402 aux_sym_9614 h_step_24407 h_step_32314 aux_sym_9857 F L ι _ _ _ _ d s e x₀ v x V ψ P w q C hG hw h_step_49406 hP aux_sym_6395 hC hrows
  obtain ⟨hd, hx0, hx1, -, h_step_38998, hsym⟩ := hG
  rcases s with _ | n
  · simp [aux_sym_8528.aux_sym_4704, aux_sym_8528.aux_sym_5622]
  have : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨C', a₀, h_step_482, ⟨c, hc, aux_sym_446⟩, hint⟩ := h_step_36402 ι n q x V C hw.1 hrows
  have h_step_19206 : (numberFieldMatrixAlgHomDef_2 x₀ ψ (C * v)).det = (numberFieldMatrixAlgHomDef_2 x₀ ψ (C' * v)).det := by
    rw [h_step_24407, h_step_24407, h_step_482]
  have aux_sym_6804 : (numberFieldMatrixAlgHomDef_2 x₀ ψ (C' * v)).det ≠ 0 := by
    rw [h_step_24407, h_step_482]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) aux_sym_6395
  have hsum : ∑ a, ∑ a', (if a = a₀ then numberFieldDef_115 (P a') q x₀ else 0) = ∑ a',
      numberFieldDef_115 (P a') q x₀ := by
    rw [Finset.sum_comm]
    simp
  rw [h_step_19206, Finset.sum_sub_distrib, ← hsum]
  refine aux_sym_9857 L w q (n + 1) _
      (fun a' => aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 w q) (ψ a' x₀))
    (fun a a' => if a = a₀ then numberFieldDef_115 (P a') q x₀ else 0) hw
    (fun a a' => by split_ifs; exacts [le_of_number_field_lem_110 _ _ _, le_rfl]) ?_ aux_sym_6804
  intro a a' aux_sym_8036
  simp only [numberFieldMatrixAlgHomDef_2, Matrix.of_apply] at aux_sym_8036 ⊢
  have h_step_44231 : AuxNs4048.AuxNs336 x₀ ((C' * v) a) ≠ 0 := fun h => aux_sym_8036 (by rw [h, map_zero])
  have aux_sym_10077 : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  split_ifs with ha
  ·
    rw [← ha] at aux_sym_446
    have h_step_22251 : AuxNs4048.AuxNs336 x₀ (0 : Fin d → ℚ) = 0 := by simpa using aux_sym_9614 F d x₀ 1 0 0
    have aux_sym_8119 : AuxNs4048.AuxNs336 x₀ ((q : ℚ) • (C' * v) a) = (q : F) * AuxNs4048.AuxNs336 x₀ ((C' * v) a) := by
      simpa [h_step_22251] using aux_sym_9614 F d x₀ q ((C' * v) a) 0
    have hψ : ψ a' (AuxNs4048.AuxNs336 x₀ ((q : ℚ) • (C' * v) a)) = (q : L) * ψ a' (AuxNs4048.AuxNs336 x₀ ((C' *
        v) a)) := by
      rw [aux_sym_8119, map_mul, map_natCast]
    have h_step_40044 : AuxNs4048.AuxNs336 x₀ ((q : ℚ) • (C' * v) a) ≠ 0 := by
      rw [aux_sym_8119]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hw.1.ne_zero) h_step_44231
    have h_step_18509 : aux_sym_8528.aux_sym_4704 w q (ψ a' (AuxNs4048.AuxNs336 x₀ ((q : ℚ) • (C' * v) a))) =
        1 + aux_sym_8528.aux_sym_4704 w q (ψ a' (AuxNs4048.AuxNs336 x₀ ((C' * v) a))) := by
      rw [hψ, aux_eq_lem_292 hw aux_sym_8036]
    obtain ⟨γ, hγ⟩ := h_step_38998 ((q : ℚ) • C' a)
    have hu : (fun l => ∑ b, ((q : ℚ) • C' a) b * v b l) = (q : ℚ) • (C' * v) a := by
      funext l
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hu] at hγ
    have hcong : ∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f ≠ 0 →
        padicNorm q (auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) ((q : ℚ) • (C' * v) a) f -
          (q * c) * padicValRat q (MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f)) < 1 := by
      intro f hf h0
      obtain ⟨l, hxl, hl⟩ := hsym f hf h0
      have hfac : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have aux_sym_6589 : padicValRat q (x l) = padicValRat q (MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀)
          f) := by
        rw [hxl, padicValRat.mul (pow_ne_zero _ hfac) h0, padicValRat.pow, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ((Nat.Prime.dvd_factorial hw.1).not.2 (by omega))]
        simp
      rw [aux_eq_lem_7984, eq_of_mvpoly_matrix_lem_12 _ C' v x V f l hl, ← aux_sym_6589]
      have h : (q : ℚ) * ((C' * V) a l / x l) - q * c * padicValRat q (x l) =
          q * ((C' * V) a l / x l - c * padicValRat q (x l)) := by ring
      rw [h]
      exact aux_lt_lem_205 (aux_sym_446 l)
    have hint' : ∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        padicNorm q (auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) ((q : ℚ) • (C' * v) a) f) ≤ 1 := by
      intro f hf
      by_cases h0 : MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f = 0
      · simp [auxDef_7086, h0]
      have hρ : padicNorm q ((q : ℚ) * c * padicValRat q
          (MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f)) ≤ 1 := by
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans
            (aux_le_lem_5871 hc)
      calc padicNorm q (auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) ((q : ℚ) • (C' * v) a) f)
          = padicNorm q ((auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) ((q : ℚ) • (C' * v) a) f -
              (q * c) * padicValRat q (MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f)) +
              (q * c) * padicValRat q (MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f)) := by
                rw [sub_add_cancel]
        _ ≤ _ := padicNorm.nonarchimedean
        _ ≤ 1 := max_le (hcong f hf h0).le hρ
    have h_step_6644 := h_step_32314 F L (ψ a') w q d x₀ ((q : ℚ) • (C' * v) a) γ hd hw hx0 hx1 hγ h_step_40044 hint'
    unfold numberFieldDef_115
    split_ifs with hunit
    · have hw0 := eq_of_number_field_alg_hom_lem_3 (ψ a') (P a') w (hP a') hunit.1
      have hw1 : w.valuation L (1 - ψ a' x₀) = 1 := by
        rw [Valuation.map_sub_swap, ← map_one (ψ a'), ← map_sub]
        exact eq_of_number_field_alg_hom_lem_3 (ψ a') (P a') w (hP a') hunit.2
      rw [aux_eq_zero_lem_491 q hw0 hw1]
      have h := h_step_6644.2.2 h_step_49406 ((q : ℚ) * c) (aux_le_lem_5871 hc) hcong hw0 (P a') (hP a')
      rw [h_step_18509] at h
      linarith
    · have h := h_step_6644.2.1 h_step_49406
      rw [h_step_18509] at h
      linarith
  ·
    obtain ⟨γ, hγ⟩ := h_step_38998 (C' a)
    rw [← aux_sym_10077] at hγ
    rw [sub_zero]
    refine (h_step_32314 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ h_step_44231 ?_).2.1 h_step_49406
    intro f hf
    by_cases h0 : MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f = 0
    · simp [auxDef_7086, h0]
    obtain ⟨l, -, hl⟩ := hsym f hf h0
    rw [eq_of_mvpoly_matrix_lem_12 _ C' v x V f l hl]
    exact aux_le_lem_5871 (hint a ha l)

end aux_sym_4781.aux_sym_9190.AuxNs276
