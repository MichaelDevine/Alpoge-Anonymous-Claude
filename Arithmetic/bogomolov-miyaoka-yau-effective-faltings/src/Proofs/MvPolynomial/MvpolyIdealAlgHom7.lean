import Mathlib

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyIdealNs10

variable {L : Type} [Field L]

private noncomputable def auxDef_618 (t : L) : MvPolynomial (Fin 3) L :=
  C (t ^ 2) * X 0 + C t * X 1 + X 2

private noncomputable def mvpolyAlgHomAevalDef_22 (t : L) : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i

private lemma aux_eq_lem_15419 (t : L) (i : Fin 3) :
    mvpolyAlgHomAevalDef_22 t (X i) = if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i := by
  simp [mvpolyAlgHomAevalDef_22]

private lemma aux_eq_lem_12036 (t a : L) : mvpolyAlgHomAevalDef_22 t (C a) = C a := by
  simp [mvpolyAlgHomAevalDef_22, algebraMap_eq]

private lemma aux_eq_zero_lem_95 (t : L) : mvpolyAlgHomAevalDef_22 t (auxDef_618 t) = 0 := by
  simp only [auxDef_618, map_add, map_mul, aux_eq_lem_12036, aux_eq_lem_15419]
  simp

private lemma eq_of_mvpoly_lem_14 (t : L) (p : MvPolynomial (Fin 3) L) :
    mvpolyAlgHomAevalDef_22 t (mvpolyAlgHomAevalDef_22 t p) = mvpolyAlgHomAevalDef_22 t p := by
  have h : (mvpolyAlgHomAevalDef_22 t).comp (mvpolyAlgHomAevalDef_22 t) = mvpolyAlgHomAevalDef_22 t := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply]
    match i with
    | 0 => simp [aux_eq_lem_15419]
    | 1 => simp [aux_eq_lem_15419]
    | 2 => simp [aux_eq_lem_15419]
  exact DFunLike.congr_fun h p

private lemma ideal_mem_of_mvpoly_lem_13 (t : L) (p : MvPolynomial (Fin 3) L) :
    p - mvpolyAlgHomAevalDef_22 t p ∈ Ideal.span {auxDef_618 t} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : p + q - mvpolyAlgHomAevalDef_22 t (p + q) = (p - mvpolyAlgHomAevalDef_22 t p) + (q - mvpolyAlgHomAevalDef_22 t q) := by
      rw [map_add]; ring
    rw [e]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hi : X i - mvpolyAlgHomAevalDef_22 t (X i) ∈ Ideal.span {auxDef_618 t} := by
      match i with
      | 0 => simp [aux_eq_lem_15419]
      | 1 => simp [aux_eq_lem_15419]
      | 2 =>
        have e : X (2 : Fin 3) - mvpolyAlgHomAevalDef_22 t (X 2) = auxDef_618 t := by
          rw [aux_eq_lem_15419]; simp only [↓reduceIte, auxDef_618]; ring
        rw [e]
        exact Ideal.mem_span_singleton_self _
    have e : p * X i - mvpolyAlgHomAevalDef_22 t (p * X i) =
        (p - mvpolyAlgHomAevalDef_22 t p) * X i + mvpolyAlgHomAevalDef_22 t p * (X i - mvpolyAlgHomAevalDef_22 t (X i)) := by
      rw [map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hi)

private lemma of_mvpoly_lem_84 (t : L) {A : MvPolynomial (Fin 3) L} {m : ℕ}
    (hA : A.IsHomogeneous m) : (mvpolyAlgHomAevalDef_22 t A).IsHomogeneous m := by
  have := hA.aeval (fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i) (n := 1)
    (fun i => by
      split_ifs
      · exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).neg
      · exact isHomogeneous_X _ _)
  simpa [mvpolyAlgHomAevalDef_22] using this

theorem ideal_mem_of_mvpoly_eval_lem_2
    (hz : ∀ {a b : ℕ} {G H : MvPolynomial (Fin 3) L}, 0 < a → 0 < b → G.IsHomogeneous a →
      H.IsHomogeneous b → ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0)
    (hcop : ∀ {a b c : ℕ} {A B E : MvPolynomial (Fin 3) L}, A.IsHomogeneous a → B.IsHomogeneous b →
      E.IsHomogeneous c → 0 < c → A ≠ 0 →
      (∀ x, eval x A = 0 → eval x B = 0 → eval x E = 0 → x = 0) → IsRelPrime A B)
    {m : ℕ} (hm : 0 < m) {A B : MvPolynomial (Fin 3) L} (hA : A.IsHomogeneous m)
    (hB : B.IsHomogeneous m) (t : L)
    (h : ∀ x, eval x (C (t ^ 2) * X 0 + C t * X 1 + X 2) = 0 → eval x A = 0 → eval x B = 0 → x = 0)
    {g : MvPolynomial (Fin 3) L} (hg : (C (t ^ 2) * X 0 + C t * X 1 + X 2) * g ∈ Ideal.span {A, B}) :
    g ∈ Ideal.span {A, B} := by
  have aux_sym_6075 : (C (t ^ 2) * X 0 + C t * X 1 + X 2 : MvPolynomial (Fin 3) L) = auxDef_618 t := rfl
  rw [aux_sym_6075] at h hg
  have aux_sym_2961 : (auxDef_618 t).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_X _ _)
  have h_step_17229 : auxDef_618 t ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp [auxDef_618] at this
  have h_step_31253 : ∀ p, ∃ k, p = mvpolyAlgHomAevalDef_22 t p + auxDef_618 t * k := by
    intro p
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (ideal_mem_of_mvpoly_lem_13 t p)
    exact ⟨k, by rw [← hk]; ring⟩
  have heval : ∀ p x, eval x (auxDef_618 t) = 0 → eval x p = eval x (mvpolyAlgHomAevalDef_22 t p) := by
    intro p x hx
    obtain ⟨k, hk⟩ := h_step_31253 p
    conv_lhs => rw [hk]
    simp [hx]
  have h_step_48815 : mvpolyAlgHomAevalDef_22 t A ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxB⟩ := hz one_pos hm aux_sym_2961 hB
    exact hx (h x hxl (by rw [heval A x hxl, h0, map_zero]) hxB)
  have h_step_17436 : mvpolyAlgHomAevalDef_22 t B ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxA⟩ := hz one_pos hm aux_sym_2961 hA
    exact hx (h x hxl hxA (by rw [heval B x hxl, h0, map_zero]))
  have hrel : IsRelPrime (mvpolyAlgHomAevalDef_22 t A) (mvpolyAlgHomAevalDef_22 t B) :=
    hcop (of_mvpoly_lem_84 t hA) (of_mvpoly_lem_84 t hB) aux_sym_2961 one_pos h_step_48815
      (fun x hxA hxB hxl => h x hxl (by rw [heval A x hxl, hxA]) (by rw [heval B x hxl, hxB]))
  obtain ⟨aux_sym_8407, aux_sym_6691, hb⟩ := Ideal.mem_span_pair.mp hg
  have hσ : mvpolyAlgHomAevalDef_22 t aux_sym_8407 * mvpolyAlgHomAevalDef_22 t A + mvpolyAlgHomAevalDef_22 t aux_sym_6691 * mvpolyAlgHomAevalDef_22 t B = 0 := by
    have := congrArg (mvpolyAlgHomAevalDef_22 t) hb
    rwa [map_add, map_mul, map_mul, map_mul, aux_eq_zero_lem_95, zero_mul] at this
  obtain ⟨c0, hc0⟩ := hrel.symm.dvd_of_dvd_mul_right
    (⟨-mvpolyAlgHomAevalDef_22 t aux_sym_6691, by linear_combination hσ⟩ : mvpolyAlgHomAevalDef_22 t B ∣ mvpolyAlgHomAevalDef_22 t aux_sym_8407 * mvpolyAlgHomAevalDef_22 t A)
  have hb1 : mvpolyAlgHomAevalDef_22 t aux_sym_8407 = mvpolyAlgHomAevalDef_22 t B * mvpolyAlgHomAevalDef_22 t c0 := by
    have := congrArg (mvpolyAlgHomAevalDef_22 t) hc0
    rwa [eq_of_mvpoly_lem_14, map_mul, eq_of_mvpoly_lem_14] at this
  have hb2 : mvpolyAlgHomAevalDef_22 t aux_sym_6691 = -(mvpolyAlgHomAevalDef_22 t c0 * mvpolyAlgHomAevalDef_22 t A) := by
    have e : mvpolyAlgHomAevalDef_22 t B * (mvpolyAlgHomAevalDef_22 t aux_sym_6691 + mvpolyAlgHomAevalDef_22 t c0 * mvpolyAlgHomAevalDef_22 t A) = 0 := by
      rw [hb1] at hσ; linear_combination hσ
    linear_combination (mul_eq_zero.mp e).resolve_left h_step_17436
  have hc : mvpolyAlgHomAevalDef_22 t (mvpolyAlgHomAevalDef_22 t c0) = mvpolyAlgHomAevalDef_22 t c0 := eq_of_mvpoly_lem_14 t c0
  have hu : mvpolyAlgHomAevalDef_22 t (aux_sym_8407 - mvpolyAlgHomAevalDef_22 t c0 * B) = 0 := by
    rw [map_sub, map_mul, hc, hb1]; ring
  have aux_sym_6589 : mvpolyAlgHomAevalDef_22 t (aux_sym_6691 + mvpolyAlgHomAevalDef_22 t c0 * A) = 0 := by
    rw [map_add, map_mul, hc, hb2]; ring
  obtain ⟨u, hu'⟩ := h_step_31253 (aux_sym_8407 - mvpolyAlgHomAevalDef_22 t c0 * B)
  obtain ⟨v, hv'⟩ := h_step_31253 (aux_sym_6691 + mvpolyAlgHomAevalDef_22 t c0 * A)
  rw [hu, zero_add] at hu'
  rw [aux_sym_6589, zero_add] at hv'
  have hg' : auxDef_618 t * g = auxDef_618 t * (u * A + v * B) := by
    rw [← hb]
    linear_combination A * hu' + B * hv'
  rw [mul_left_cancel₀ h_step_17229 hg']
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyIdealNs10
