import Proofs.MatrixLinear.PolynomialRingsNs2342ZetaLseriesEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.PolynomialRingsNs2342
open Matrix Complex BinaryPolynomial PureShimura.L
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
open Lie (matrix_linear_le_of_matrix_lem_2)

variable {D : PolynomialRingsNs280} {g g' : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}

theorem core_arithmetic_mem_lem_660 {t : ℂ} (h : t * t = -1) : ArtinGaloisNs1938 2 t := fun q O σ p n v b => by
  have o : t ∈ O := (O.mem_or_inv_mem t).elim id fun o => by
    rw [inv_eq_of_mul_eq_one_right (b := -t) (by rw [mul_neg, h, neg_neg])] at o
    simpa using neg_mem o
  have e : σ t * σ t = t * t := by rw [← map_mul, h, map_neg, map_one]
  refine (mul_self_eq_mul_self_iff.1 e).resolve_right fun e => ?_
  have v2 := val_iff_lem_44 (O.valuation_le_one ⟨t, o⟩) (b t o (IsAlgebraic.of_pow two_pos (by rw [pow_two, h]; exact isAlgebraic_one.neg)))
  obtain ⟨k, rfl⟩ := p.odd_of_ne_two fun e => n (e ▸ dvd_rfl)
  have v3 := val_iff_lem_44 (O.valuation_le_one ⟨k, natCast_mem O k⟩) v2
  rw [← map_mul, ← map_mul] at v3
  have := O.valuation.map_sub_lt v v3
  rw [show ((2 * k + 1 : ℕ) : ℂ) - k * (t * (σ t - t)) = 1 by rw [e]; push_cast; linear_combination 2 * k * h, map_one] at this
  exact lt_irrefl _ this
theorem coprime_exists_of_ideal_lem {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {v : ι → ℂ} {a : ℂ} (v0 : v ≠ 0) (e : A *ᵥ v = a • v) :
    a ∈ spectrum ℂ A := spectrum.mem_iff.2 fun u => v0 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 u).ne_zero (by
  rw [sub_mulVec, e, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]))
theorem matrix_linear_exists_lem_22 (j : i * i = -1) (c : ∀ x ∈ U, i * ρ x = ρ x * i) : ∀ a ∈ CoreArithmeticNs742 U ρ i,
    ∃ p ∈ Algebra.adjoin ℚ (ρ '' U), ∃ q ∈ Algebra.adjoin ℚ (ρ '' U), a = p + i * q := fun a m => by
  have k : ∀ p ∈ Algebra.adjoin ℚ (ρ '' U), p * i = i * p := fun p m =>
    linear_recurrence_eq_of_matrix_lem_16 m (by rintro _ ⟨x, a, rfl⟩; exact (c x a).symm)
  induction m using Algebra.adjoin_induction with
  | mem s m =>
    rcases m with rfl | m
    · exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
    · exact ⟨s, Algebra.subset_adjoin m, 0, zero_mem _, by simp⟩
  | algebraMap r => exact ⟨_, algebraMap_mem _ r, 0, zero_mem _, by simp⟩
  | add s t _ _ a b =>
    obtain ⟨p, a, q, a', rfl⟩ := a
    obtain ⟨p', b, q', b', rfl⟩ := b
    exact ⟨_, add_mem a b, _, add_mem a' b', by noncomm_ring⟩
  | mul s t _ _ a b =>
    obtain ⟨p, a, q, a', rfl⟩ := a
    obtain ⟨p', b, q', b', rfl⟩ := b
    exact ⟨_, sub_mem (mul_mem a b) (mul_mem a' b'), _, add_mem (mul_mem a b') (mul_mem a' b), by
      linear_combination (norm := noncomm_ring) k p a * q' + i * k q a' * q' + j * (q * q')⟩

theorem core_arithmetic_eq_lem_23900 (al : IsMatrixLinearExistsPred54) : IsMatrixLinearEqPred82 := fun D g => ⟨0, fun y U ρ τ i h r t a m z s => by
  obtain ⟨j, -, c⟩ := h.im
  obtain ⟨_, al⟩ := al D g
  obtain ⟨α, h_le_hyp_4946, h_step_hyp_20330, h_step_hyp_37622, h_step_hyp_32144⟩ := al y U ρ τ i h ρ τ (-i) h.re (by rw [neg_mul_neg, j]) fun x a => by rw [neg_mul, mul_neg, c x a]
  have le : Algebra.adjoin ℚ (ρ '' U) ≤ CoreArithmeticNs742 U ρ i := Algebra.adjoin_mono (Set.subset_insert _ _)
  have iA : i ∈ CoreArithmeticNs742 U ρ i := Algebra.subset_adjoin (.inl rfl)
  have f : ∀ p ∈ Algebra.adjoin ℚ (ρ '' U), α p = p := fun p m => by
    induction m using Algebra.adjoin_induction with
    | mem s m => obtain ⟨x, a, rfl⟩ := m; exact h_step_hyp_37622 x a
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, h_le_hyp_4946]
    | add s t _ _ a b => rw [map_add, a, b]
    | mul s t u v a b => rw [h_step_hyp_32144 _ (le u) _ (le v), a, b]
  obtain ⟨p, p1, q, witt_subspace_eq_lem_336, rfl⟩ := matrix_linear_exists_lem_22 j c a m.1
  have k : ∀ x ∈ U, p * ρ x = ρ x * p ∧ q * ρ x = ρ x * q := fun x a => by
    have xA : ρ x ∈ CoreArithmeticNs742 U ρ i := Algebra.subset_adjoin (.inr ⟨x, a, rfl⟩)
    have e : ρ x * (p + i * q) = (p + i * q) * ρ x := m.2 _ xA
    have e' := congrArg α e
    rw [h_step_hyp_32144 _ xA _ m.1, h_step_hyp_32144 _ m.1 _ xA, map_add, h_step_hyp_32144 _ iA _ (le witt_subspace_eq_lem_336), f p p1, f q witt_subspace_eq_lem_336, h_step_hyp_20330, h_step_hyp_37622 x a] at e'
    have e1 : p * ρ x = ρ x * p := smul_right_injective _ (two_ne_zero (α := ℚ)) (by
      simp only [two_smul]; linear_combination (norm := noncomm_ring) -e - e')
    exact ⟨e1, by linear_combination (norm := noncomm_ring) i * e + i * e1 + i * c x a * q + j * (q * ρ x) - j * (ρ x * q)⟩
  have ce : ∀ w ∈ CoreArithmeticNs742 U ρ i, (∀ x ∈ U, w * ρ x = ρ x * w) → w ∈ LinearRecurrenceNs142 (CoreArithmeticNs742 U ρ i) := fun w n e => ⟨n, fun b o => linear_recurrence_eq_of_matrix_lem_16 o (by
    rintro _ (rfl | ⟨x, a, rfl⟩)
    exacts [(linear_recurrence_eq_of_matrix_lem_16 n (abs_mem_lem_206 h)).symm, (e x a).symm])⟩
  obtain ⟨v, v0, v1, v2⟩ := cont_eq_of_mvpoly_poly_lem_28 (Z := matrix_linear_prop_lem_860 ℂ '' LinearRecurrenceNs142 (CoreArithmeticNs742 U ρ i)) (by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩
    rw [← map_mul, ← map_mul, b.2 A a.1]) ⟨_, m, rfl⟩ s
  obtain ⟨a, e1⟩ := v2 _ ⟨p, ce p (le p1) fun x a => (k x a).1, rfl⟩
  obtain ⟨b, e2⟩ := v2 _ ⟨q, ce q (le witt_subspace_eq_lem_336) fun x a => (k x a).2, rfl⟩
  obtain ⟨w, matrix_linear_eq_lem_9940⟩ := v2 _ ⟨i, ce i iA c, rfl⟩
  have abelianHeightsDef_260 : w * w = -1 := smul_left_injective ℂ v0 (by
    show (w * w) • v = (-1 : ℂ) • v
    rw [mul_smul, ← matrix_linear_eq_lem_9940, ← mulVec_smul, ← matrix_linear_eq_lem_9940, mulVec_mulVec, ← map_mul, j, map_neg, map_one, neg_mulVec, one_mulVec, neg_one_smul])
  have matrix_linear_mem_lem_1776 : z = a + b * w := smul_left_injective ℂ v0 (by
    show z • v = (a + b * w) • v
    rw [← v1, map_add, map_mul, add_mulVec, ← mulVec_mulVec, e1, e2, mulVec_smul, matrix_linear_eq_lem_9940, add_smul, mul_smul])
  intro l O σ l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090
  have n : ¬l ∣ r := fun o => sqrtNormIntegralDef (o.mul_left 2)
  rw [matrix_linear_mem_lem_1776, map_add, map_mul, t.2 p p1 (fun x a => (k x a).1) a (coprime_exists_of_ideal_lem v0 e1) l O σ l1 n core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090,
    t.2 q witt_subspace_eq_lem_336 (fun x a => (k x a).2) b (coprime_exists_of_ideal_lem v0 e2) l O σ l1 n core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090, core_arithmetic_mem_lem_660 abelianHeightsDef_260 l O σ l1 (fun o => sqrtNormIntegralDef (o.mul_right r)) core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090]⟩

end PureShimura.MatrixLinearNs1270.PolynomialRingsNs2342
