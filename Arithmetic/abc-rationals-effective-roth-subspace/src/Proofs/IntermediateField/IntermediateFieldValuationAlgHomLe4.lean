import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq4

section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace aux_sym_4781.AuxNs418

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

private theorem aux_sym_7880 {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at hx ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    exact WithZero.exp_le_exp.2 (by omega)

private theorem alg_hom_le_of_exp_lem (P : aux_sym_360 k F) {g f : F}
    (hg : P.1 g ≤ WithZero.exp 1) (hf : P.1 (f - P.u) = WithZero.exp (-2)) :
    P.1 (g - algebraMap k F (P.ev (g * P.u)) * (aux_sym_1376 k P.u f / f)) ≤ 1 := by
  have hu0 : P.u ≠ 0 := P.exp_ne_zero_lem_2.2.2
  have hu : P.1 P.u = WithZero.exp (-1) := P.exp_ne_zero_lem_2.1
  set r := f - P.u with hr
  have hr0 : r ≠ 0 := fun e => by
    rw [e, map_zero] at hf
    exact WithZero.exp_ne_zero hf.symm
  have h_step_12664 : P.aux_sym_61 r = 2 := by
    rw [aux_sym_360.aux_sym_61, hf, WithZero.log_exp]
    norm_num
  have hfu : f = P.u + r := by
    rw [hr]
    ring
  have hfv : P.1 f = WithZero.exp (-1) := by
    rw [hfu, P.1.map_add_eq_of_lt_left (by rw [hf, hu]; exact WithZero.exp_lt_exp.2 (by norm_num)),
      hu]
  have aux_sym_706 : f ≠ 0 := fun e => by
    rw [e, map_zero] at hfv
    exact WithZero.exp_ne_zero hfv.symm
  set s := aux_sym_1376 k P.u r with h_step_18713
  have hs : P.1 s ≤ WithZero.exp (-1) := by
    have := exp_le_lem_306 P hr0
    rw [h_step_12664] at this
    exact this.trans (WithZero.exp_le_exp.2 (by norm_num))
  have aux_sym_7270 : aux_sym_1376 k P.u f = 1 + s := by
    rw [hfu, map_add, aux_eq_lem_14274 (aux_lem_28459 P)]
  set A := algebraMap k F (P.ev (g * P.u)) with hA
  have key : g - A * (aux_sym_1376 k P.u f / f) =
      (g * P.u - A) / P.u + A * (r - P.u * s) / (P.u * f) := by
    rw [aux_sym_7270]
    field_simp
    rw [hfu]
    ring
  have hgu : P.1 (g * P.u) ≤ 1 := by
    rw [map_mul, hu]
    calc P.1 g * WithZero.exp (-1) ≤ WithZero.exp 1 * WithZero.exp (-1) := by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  rw [key]
  refine P.1.map_add_le ?_ ?_
  · have h1 := aux_sym_7880 (P.aux_lem_12156 hgu)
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
          by gcongr; exact alg_hom_le_lem_19 P _
      _ = 1 := by rw [one_mul, ← WithZero.exp_add]; norm_num

private theorem alg_hom_le_lem_26 (P : aux_sym_360 k F) (a : k) {f : F} (hf : P.1 f = 1) :
    P.1 (algebraMap k F a * (aux_sym_1376 k P.u f / f)) ≤ 1 := by
  rw [map_mul, map_div₀, hf, div_one]
  exact mul_le_one' (alg_hom_le_lem_19 P a) (aux_le_lem_2068 P hf.le)

theorem alg_hom_sum_ne_zero_of_exp_lem {w : F} (hw : auxDef_12956 k w) (S : Finset (aux_sym_360 k F)) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * aux_sym_1376 k Q.u w) ≤ WithZero.exp 1) :
    ∃ (f : aux_sym_360 k F → F) (a : aux_sym_360 k F → k), (∀ Q ∈ S, f Q ≠ 0) ∧ ∀ P ∈ S,
      P.1 ((h - ∑ Q ∈ S, algebraMap k F (a Q) * (aux_sym_1376 k w (f Q) / f Q)) * aux_sym_1376 k P.u
          w) ≤ 1 := by
  classical
  have h_step_16298 : ∀ Q : aux_sym_360 k F, ∃ f : F, (Q ∈ S → Q.1 (f - Q.u) = WithZero.exp (-2)) ∧
      ∀ P ∈ S, P ≠ Q → P.1 (f - 1) = WithZero.exp (-1) := fun Q => by
    obtain ⟨f, hf⟩ := approx S (fun P => if P = Q then Q.u else 1)
      (fun P => if P = Q then -2 else -1)
    exact ⟨f, fun hQ => by simpa using hf Q hQ, fun P hP hPQ => by simpa [hPQ] using hf P hP⟩
  choose f h_step_34161 hfP using h_step_16298
  have h_step_14676 : ∀ Q, ∀ P ∈ S, P ≠ Q → P.1 (f Q) = 1 := fun Q P hP hPQ => by
    have aux_sym_6589 := hfP Q P hP hPQ
    have hsplit : f Q = 1 + (f Q - 1) := by ring
    have hlt : P.1 (f Q - 1) < P.1 1 := by
      rw [aux_sym_6589, map_one]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    rw [hsplit, P.1.map_add_eq_of_lt_left hlt, map_one]
  have ne_zero : ∀ Q ∈ S, f Q ≠ 0 := fun Q hQ e => by
    have aux_sym_6589 := h_step_34161 Q hQ
    rw [e, zero_sub, Valuation.map_neg, Q.exp_ne_zero_lem_2.1] at aux_sym_6589
    have := congrArg WithZero.log aux_sym_6589
    simp at this
  refine ⟨f, fun Q => Q.ev (h * aux_sym_1376 k Q.u w * Q.u), ne_zero, fun P hP => ?_⟩
  have h_step_12338 : ∀ Q, algebraMap k F (Q.ev (h * aux_sym_1376 k Q.u w * Q.u)) * (aux_sym_1376 k w (f Q) / f Q) *
      aux_sym_1376 k P.u w = algebraMap k F (Q.ev (h * aux_sym_1376 k Q.u w * Q.u)) *
        (aux_sym_1376 k P.u (f Q) / f Q) := fun Q => by
    rw [aux_eq_lem_9095 (aux_lem_28459 P) hw (f Q)]
    ring
  rw [sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun Q _ => h_step_12338 Q,
    ← Finset.add_sum_erase S _ hP, ← sub_sub]
  refine P.1.map_sub_le (alg_hom_le_of_exp_lem P (hh P hP) (h_step_34161 P hP))
    (P.1.map_sum_le fun Q hQ => alg_hom_le_lem_26 P _
      (h_step_14676 Q P hP (Finset.ne_of_mem_erase hQ).symm))

end aux_sym_4781.AuxNs418
