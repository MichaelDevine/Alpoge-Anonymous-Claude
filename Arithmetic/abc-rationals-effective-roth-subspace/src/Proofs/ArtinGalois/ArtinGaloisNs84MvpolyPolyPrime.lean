import Proofs.ArtinGalois.ArtinGaloisNs84ArtinGaloisEqPart3

section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ExplicitBounds.ArtinGaloisNs84

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

private theorem mvpoly_poly_prime_spectrum_le_lem {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at hx ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    exact WithZero.exp_le_exp.2 (by omega)

private theorem artin_galois_le_lem_1010 (P : CoreArithmeticNs226 k F) {g f : F}
    (hg : P.1 g ≤ WithZero.exp 1) (hf : P.1 (f - P.u) = WithZero.exp (-2)) :
    P.1 (g - algebraMap k F (P.ev (g * P.u)) * (matrixLinearDef_196 k P.u f / f)) ≤ 1 := by
  have hu0 : P.u ≠ 0 := P.artin_galois_ne_zero_lem_570.2.2
  have hu : P.1 P.u = WithZero.exp (-1) := P.artin_galois_ne_zero_lem_570.1
  set r := f - P.u with hr
  have hr0 : r ≠ 0 := fun e => by
    rw [e, map_zero] at hf
    exact WithZero.exp_ne_zero hf.symm
  have h_step_hyp_14366 : P.nat_deg_exists_lem r = 2 := by
    rw [CoreArithmeticNs226.nat_deg_exists_lem, hf, WithZero.log_exp]
    norm_num
  have hfu : f = P.u + r := by
    rw [hr]
    ring
  have hfv : P.1 f = WithZero.exp (-1) := by
    rw [hfu, P.1.map_add_eq_of_lt_left (by rw [hf, hu]; exact WithZero.exp_lt_exp.2 (by norm_num)),
      hu]
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun e => by
    rw [e, map_zero] at hfv
    exact WithZero.exp_ne_zero hfv.symm
  set s := matrixLinearDef_196 k P.u r with h_step_hyp_21154
  have hs : P.1 s ≤ WithZero.exp (-1) := by
    have := artin_galois_le_lem_3214 P hr0
    rw [h_step_hyp_14366] at this
    exact this.trans (WithZero.exp_le_exp.2 (by norm_num))
  have artin_galois_eq_lem_6832 : matrixLinearDef_196 k P.u f = 1 + s := by
    rw [hfu, map_add, artin_galois_eq_lem_9070 (artin_galois_exists_lem_894 P)]
  set A := algebraMap k F (P.ev (g * P.u)) with hA
  have key : g - A * (matrixLinearDef_196 k P.u f / f) =
      (g * P.u - A) / P.u + A * (r - P.u * s) / (P.u * f) := by
    rw [artin_galois_eq_lem_6832]
    field_simp
    rw [hfu]
    ring
  have hgu : P.1 (g * P.u) ≤ 1 := by
    rw [map_mul, hu]
    calc P.1 g * WithZero.exp (-1) ≤ WithZero.exp 1 * WithZero.exp (-1) := by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  rw [key]
  refine P.1.map_add_le ?_ ?_
  · have h1 := mvpoly_poly_prime_spectrum_le_lem (P.schemes_curves_le_lem_178 hgu)
    rw [map_div₀, hu, div_eq_mul_inv, ← WithZero.exp_neg]
    calc P.1 (g * P.u - A) * WithZero.exp (-(-1)) ≤ WithZero.exp (-1) * WithZero.exp (-(-1)) :=
          by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  · have h2 : P.1 (r - P.u * s) ≤ WithZero.exp (-2) := by
      refine P.1.map_sub_le hf.le ?_
      rw [map_mul, hu]
      have hus : WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := by gcongr
      calc WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := hus
        _ = WithZero.exp (-2) := by rw [← WithZero.exp_add]; norm_num
    rw [map_div₀, map_mul, map_mul, hu, hfv, ← WithZero.exp_add, div_eq_mul_inv,
      ← WithZero.exp_neg]
    calc P.1 A * P.1 (r - P.u * s) * WithZero.exp (-(-1 + -1)) ≤
          1 * WithZero.exp (-2) * WithZero.exp (-(-1 + -1)) :=
          by gcongr; exact abs_le_lem_1042 P _
      _ = 1 := by rw [one_mul, ← WithZero.exp_add]; norm_num

private theorem artin_galois_le_lem_1808 (P : CoreArithmeticNs226 k F) (a : k) {f : F} (hf : P.1 f = 1) :
    P.1 (algebraMap k F a * (matrixLinearDef_196 k P.u f / f)) ≤ 1 := by
  rw [map_mul, map_div₀, hf, div_one]
  exact mul_le_one' (abs_le_lem_1042 P a) (artin_galois_le_lem_686 P hf.le)

theorem sum_exists_lem_82 {w : F} (hw : IsDerivCoeffExistsPred2 k w) (S : Finset (CoreArithmeticNs226 k F)) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * matrixLinearDef_196 k Q.u w) ≤ WithZero.exp 1) :
    ∃ (f : CoreArithmeticNs226 k F → F) (a : CoreArithmeticNs226 k F → k), (∀ Q ∈ S, f Q ≠ 0) ∧ ∀ P ∈ S,
      P.1 ((h - ∑ Q ∈ S, algebraMap k F (a Q) * (matrixLinearDef_196 k w (f Q) / f Q)) * matrixLinearDef_196 k P.u
          w) ≤ 1 := by
  classical
  have h_step_hyp_18440 : ∀ Q : CoreArithmeticNs226 k F, ∃ f : F, (Q ∈ S → Q.1 (f - Q.u) = WithZero.exp (-2)) ∧
      ∀ P ∈ S, P ≠ Q → P.1 (f - 1) = WithZero.exp (-1) := fun Q => by
    obtain ⟨f, hf⟩ := approx S (fun P => if P = Q then Q.u else 1)
      (fun P => if P = Q then -2 else -1)
    exact ⟨f, fun hQ => by simpa using hf Q hQ, fun P hP hPQ => by simpa [hPQ] using hf P hP⟩
  choose f h_mem_hyp_2654 hfP using h_step_hyp_18440
  have h_ne_hyp_120 : ∀ Q, ∀ P ∈ S, P ≠ Q → P.1 (f Q) = 1 := fun Q P hP hPQ => by
    have core_arithmetic_eq_lem_15176 := hfP Q P hP hPQ
    have hsplit : f Q = 1 + (f Q - 1) := by ring
    have hlt : P.1 (f Q - 1) < P.1 1 := by
      rw [core_arithmetic_eq_lem_15176, map_one]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    rw [hsplit, P.1.map_add_eq_of_lt_left hlt, map_one]
  have ne_zero : ∀ Q ∈ S, f Q ≠ 0 := fun Q hQ e => by
    have core_arithmetic_eq_lem_15176 := h_mem_hyp_2654 Q hQ
    rw [e, zero_sub, Valuation.map_neg, Q.artin_galois_ne_zero_lem_570.1] at core_arithmetic_eq_lem_15176
    have := congrArg WithZero.log core_arithmetic_eq_lem_15176
    simp at this
  refine ⟨f, fun Q => Q.ev (h * matrixLinearDef_196 k Q.u w * Q.u), ne_zero, fun P hP => ?_⟩
  have h_abs_hyp_36 : ∀ Q, algebraMap k F (Q.ev (h * matrixLinearDef_196 k Q.u w * Q.u)) * (matrixLinearDef_196 k w (f Q) / f Q) *
      matrixLinearDef_196 k P.u w = algebraMap k F (Q.ev (h * matrixLinearDef_196 k Q.u w * Q.u)) *
        (matrixLinearDef_196 k P.u (f Q) / f Q) := fun Q => by
    rw [artin_galois_eq_lem_5720 (artin_galois_exists_lem_894 P) hw (f Q)]
    ring
  rw [sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun Q _ => h_abs_hyp_36 Q,
    ← Finset.add_sum_erase S _ hP, ← sub_sub]
  refine P.1.map_sub_le (artin_galois_le_lem_1010 P (hh P hP) (h_mem_hyp_2654 P hP))
    (P.1.map_sum_le fun Q hQ => artin_galois_le_lem_1808 P _
      (h_ne_hyp_120 Q P hP (Finset.ne_of_mem_erase hQ).symm))

end ExplicitBounds.ArtinGaloisNs84
