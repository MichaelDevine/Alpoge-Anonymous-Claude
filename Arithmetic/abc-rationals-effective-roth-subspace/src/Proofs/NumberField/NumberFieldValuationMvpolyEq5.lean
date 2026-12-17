import Proofs.Galois.GaloisNumberFieldMvpoly12

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs276
open Polynomial NumberField IsDedekindDomain aux_sym_9190.AuxNs4048

namespace AuxNs3686

theorem sum_eq_lem_223 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) :
    auxDef_7086 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * auxDef_7086 t (v b) f := by
  simp only [auxDef_7086, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem aux_le_lem_5871 {q : ℕ} [Fact q.Prime] {r : ℚ} (h : 0 ≤ padicValRat q r) :
    padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_le) (by omega)

theorem mvpoly_le_of_number_field_matrix_lem {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} {q : ℕ} [Fact q.Prime]
    {C : Matrix (Fin s) (Fin s) ℚ} (hG : numberFieldMvpolyMatrixDef_13 d s e x₀ v x V) (a : Fin s)
    (hC : auxDef_12480 q x ((C * V) a)) :
    ∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      padicNorm q (auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) ((((q : ℚ) • C) * v) a) f) ≤ 1 := by
  intro f hf
  have aux_sym_10077 : (((q : ℚ) • C) * v) a = fun l' => ∑ b, ((q : ℚ) * C a b) * v b l' := by
    funext l'
    simp [Matrix.mul_apply, Matrix.smul_apply]
  rw [aux_sym_10077, sum_eq_lem_223]
  by_cases h0 : MvPolynomial.eval (aux_sym_8528.aux_sym_10132 d x₀) f = 0
  · simp [auxDef_7086, h0]
  obtain ⟨l, -, hV⟩ := hG.2.2.2.2.2 f hf h0
  obtain ⟨c, hc, hl⟩ := hC
  have key : ∑ b, (q : ℚ) * C a b * auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) (v b) f =
      q * ((C * V) a l / x l - c * padicValRat q (x l)) + (q * c) * padicValRat q (x l) := by
    simp only [← hV, Matrix.mul_apply, Finset.sum_div]
    rw [mul_sub, Finset.mul_sum]
    ring_nf
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
  · have h1 := (padicNorm.padicNorm_p_lt_one_of_prime (p := q)).le
    have h2 := aux_le_lem_5871 (hl l)
    nlinarith [padicNorm.nonneg (p := q) ((C * V) a l / x l - c * padicValRat q (x l))]
  · have h1 := aux_le_lem_5871 hc
    have h2 := padicNorm.of_int (p := q) (padicValRat q (x l))
    nlinarith [padicNorm.nonneg (p := q) (q * c)]

theorem aux_eq_lem_1593 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) {y z : L}
    (hy : y ≠ 0)
    (hz : z ≠ 0) : aux_sym_8528.aux_sym_4704 w q (y * z) = aux_sym_8528.aux_sym_4704 w q y +
        aux_sym_8528.aux_sym_4704 w q z := by
  unfold aux_sym_8528.aux_sym_4704 aux_sym_8528.aux_sym_5622
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  push_cast
  ring

theorem aux_ne_zero_lem_1170 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : aux_sym_8528.auxDef_100 w q) :
    aux_sym_8528.aux_sym_5622 w (q : L) ≠ 0 := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have aux_sym_8036 : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have h := (WithZero.log_lt_log aux_sym_8036 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold aux_sym_8528.aux_sym_5622
  omega

theorem aux_eq_lem_14155 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : aux_sym_8528.auxDef_100 w q) (s : ℕ) :
    aux_sym_8528.aux_sym_4704 w q ((q : L) ^ s) = s := by
  have h : (aux_sym_8528.aux_sym_5622 w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (aux_ne_zero_lem_1170 hw)
  have hp : aux_sym_8528.aux_sym_5622 w ((q : L) ^ s) = s * aux_sym_8528.aux_sym_5622 w (q : L) := by
    unfold aux_sym_8528.aux_sym_5622
    rw [map_pow, WithZero.log_pow]
    ring
  unfold aux_sym_8528.aux_sym_4704
  rw [hp]
  push_cast
  field_simp

end AuxNs3686

open AuxNs3686 in
theorem aux_lem_629 : AuxNs3686 := by
  intro _ h_step_24407 h_step_32314 aux_sym_9857 F L ι _ _ _ _ d s e x₀ v x V ψ w q C hG hw aux_sym_7333 hC h_step_6662
  have : Fact q.Prime := ⟨hw.1⟩
  set K : ℝ := d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))
  set C' : Matrix (Fin s) (Fin s) ℚ := (q : ℚ) • C with hC'
  set N := numberFieldMatrixAlgHomDef_2 x₀ ψ (C' * v) with hN
  obtain ⟨hd, hx0, hx1, -, h_step_38998, -⟩ := id hG
  have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hD0 : (numberFieldMatrixAlgHomDef_2 x₀ ψ (C * v)).det ≠ 0 := by
    rw [h_step_24407]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) aux_sym_7333
  have aux_sym_6395 : N.det = (q : L) ^ s * (numberFieldMatrixAlgHomDef_2 x₀ ψ (C * v)).det := by
    rw [hN, h_step_24407, h_step_24407, hC', Matrix.det_smul, Fintype.card_fin]
    push_cast
    ring
  have hentry : ∀ a a', N a a' ≠ 0 →
      aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 w q) (ψ a' x₀) - K - 0 ≤
          aux_sym_8528.aux_sym_4704 w q (N a a') := by
    intro a a' aux_sym_8036
    have h_step_44231 : AuxNs4048.AuxNs336 x₀ ((C' * v) a) ≠ 0 := fun h0 => aux_sym_8036 (by simp [hN, numberFieldMatrixAlgHomDef_2, h0])
    have aux_sym_10077 : (C' * v) a = fun l => ∑ b, C' a b * v b l := by
      funext l
      simp [Matrix.mul_apply]
    obtain ⟨γ, hγ⟩ := h_step_38998 (C' a)
    rw [← aux_sym_10077] at hγ
    have hb := (h_step_32314 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ h_step_44231
      (mvpoly_le_of_number_field_matrix_lem hG a (h_step_6662 a))).1
    simpa [hN, numberFieldMatrixAlgHomDef_2] using hb
  have h_step_7688 := aux_sym_9857 L w q s N
      (fun a' => aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 w q) (ψ a' x₀) - K)
          (fun _ _ => 0) hw
    (fun _ _ => le_refl 0) hentry (by rw [aux_sym_6395]; exact mul_ne_zero (pow_ne_zero _ hq) hD0)
  rw [aux_sym_6395, aux_eq_lem_1593 w q (pow_ne_zero _ hq) hD0, AuxNs3686.aux_eq_lem_14155 hw] at h_step_7688
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_step_7688
  linarith

end aux_sym_4781.aux_sym_9190.AuxNs276
