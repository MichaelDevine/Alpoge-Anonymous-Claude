import Mathlib

open MvPolynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs1274

variable {L : Type} [Field L]

private noncomputable def zmodZmodDef_22 (t : L) : MvPolynomial (Fin 3) L :=
  C (t ^ 2) * X 0 + C t * X 1 + X 2

private noncomputable def mvpolyPolyDef_926 (t : L) : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i

private lemma polynomial_rings_eq_lem_6878 (t : L) (i : Fin 3) :
    mvpolyPolyDef_926 t (X i) = if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i := by
  simp [mvpolyPolyDef_926]

private lemma polynomial_rings_eq_zero_lem_368 (t a : L) : mvpolyPolyDef_926 t (C a) = C a := by
  simp [mvpolyPolyDef_926, algebraMap_eq]

private lemma mvpoly_poly_eq_zero_lem_18 (t : L) : mvpolyPolyDef_926 t (zmodZmodDef_22 t) = 0 := by
  simp only [zmodZmodDef_22, map_add, map_mul, polynomial_rings_eq_zero_lem_368, polynomial_rings_eq_lem_6878]
  simp

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_48 (t : L) (p : MvPolynomial (Fin 3) L) :
    mvpolyPolyDef_926 t (mvpolyPolyDef_926 t p) = mvpolyPolyDef_926 t p := by
  have h : (mvpolyPolyDef_926 t).comp (mvpolyPolyDef_926 t) = mvpolyPolyDef_926 t := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply]
    match i with
    | 0 => simp [polynomial_rings_eq_lem_6878]
    | 1 => simp [polynomial_rings_eq_lem_6878]
    | 2 => simp [polynomial_rings_eq_lem_6878]
  exact DFunLike.congr_fun h p

private lemma ideal_mem_of_mvpoly_poly_lem_76 (t : L) (p : MvPolynomial (Fin 3) L) :
    p - mvpolyPolyDef_926 t p ∈ Ideal.span {zmodZmodDef_22 t} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : p + q - mvpolyPolyDef_926 t (p + q) = (p - mvpolyPolyDef_926 t p) + (q - mvpolyPolyDef_926 t q) := by
      rw [map_add]; ring
    rw [e]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hi : X i - mvpolyPolyDef_926 t (X i) ∈ Ideal.span {zmodZmodDef_22 t} := by
      match i with
      | 0 => simp [polynomial_rings_eq_lem_6878]
      | 1 => simp [polynomial_rings_eq_lem_6878]
      | 2 =>
        have e : X (2 : Fin 3) - mvpolyPolyDef_926 t (X 2) = zmodZmodDef_22 t := by
          rw [polynomial_rings_eq_lem_6878]; simp only [↓reduceIte, zmodZmodDef_22]; ring
        rw [e]
        exact Ideal.mem_span_singleton_self _
    have e : p * X i - mvpolyPolyDef_926 t (p * X i) =
        (p - mvpolyPolyDef_926 t p) * X i + mvpolyPolyDef_926 t p * (X i - mvpolyPolyDef_926 t (X i)) := by
      rw [map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hi)

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_230 (t : L) {A : MvPolynomial (Fin 3) L} {m : ℕ}
    (hA : A.IsHomogeneous m) : (mvpolyPolyDef_926 t A).IsHomogeneous m := by
  have := hA.aeval (fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i) (n := 1)
    (fun i => by
      split_ifs
      · exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).neg
      · exact isHomogeneous_X _ _)
  simpa [mvpolyPolyDef_926] using this

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1050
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
  have artin_galois_eq_lem_5610 : (C (t ^ 2) * X 0 + C t * X 1 + X 2 : MvPolynomial (Fin 3) L) = zmodZmodDef_22 t := rfl
  rw [artin_galois_eq_lem_5610] at h hg
  have val_fld_1682 : (zmodZmodDef_22 t).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_X _ _)
  have h_ne_zero_hyp_608 : zmodZmodDef_22 t ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp [zmodZmodDef_22] at this
  have h_exists_hyp_268 : ∀ p, ∃ k, p = mvpolyPolyDef_926 t p + zmodZmodDef_22 t * k := by
    intro p
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (ideal_mem_of_mvpoly_poly_lem_76 t p)
    exact ⟨k, by rw [← hk]; ring⟩
  have heval : ∀ p x, eval x (zmodZmodDef_22 t) = 0 → eval x p = eval x (mvpolyPolyDef_926 t p) := by
    intro p x hx
    obtain ⟨k, hk⟩ := h_exists_hyp_268 p
    conv_lhs => rw [hk]
    simp [hx]
  have h_ne_zero_hyp_1832 : mvpolyPolyDef_926 t A ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxB⟩ := hz one_pos hm val_fld_1682 hB
    exact hx (h x hxl (by rw [heval A x hxl, h0, map_zero]) hxB)
  have h_ne_zero_hyp_612 : mvpolyPolyDef_926 t B ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxA⟩ := hz one_pos hm val_fld_1682 hA
    exact hx (h x hxl hxA (by rw [heval B x hxl, h0, map_zero]))
  have hrel : IsRelPrime (mvpolyPolyDef_926 t A) (mvpolyPolyDef_926 t B) :=
    hcop (polynomial_rings_prop_of_mvpoly_poly_lem_230 t hA) (polynomial_rings_prop_of_mvpoly_poly_lem_230 t hB) val_fld_1682 one_pos h_ne_zero_hyp_1832
      (fun x hxA hxB hxl => h x hxl (by rw [heval A x hxl, hxA]) (by rw [heval B x hxl, hxB]))
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, hb⟩ := Ideal.mem_span_pair.mp hg
  have hσ : mvpolyPolyDef_926 t mvpoly_poly_eq_lem_1986 * mvpolyPolyDef_926 t A + mvpolyPolyDef_926 t polynomial_rings_eq_lem_4406 * mvpolyPolyDef_926 t B = 0 := by
    have := congrArg (mvpolyPolyDef_926 t) hb
    rwa [map_add, map_mul, map_mul, map_mul, mvpoly_poly_eq_zero_lem_18, zero_mul] at this
  obtain ⟨c0, hc0⟩ := hrel.symm.dvd_of_dvd_mul_right
    (⟨-mvpolyPolyDef_926 t polynomial_rings_eq_lem_4406, by linear_combination hσ⟩ : mvpolyPolyDef_926 t B ∣ mvpolyPolyDef_926 t mvpoly_poly_eq_lem_1986 * mvpolyPolyDef_926 t A)
  have hb1 : mvpolyPolyDef_926 t mvpoly_poly_eq_lem_1986 = mvpolyPolyDef_926 t B * mvpolyPolyDef_926 t c0 := by
    have := congrArg (mvpolyPolyDef_926 t) hc0
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_48, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_48] at this
  have hb2 : mvpolyPolyDef_926 t polynomial_rings_eq_lem_4406 = -(mvpolyPolyDef_926 t c0 * mvpolyPolyDef_926 t A) := by
    have e : mvpolyPolyDef_926 t B * (mvpolyPolyDef_926 t polynomial_rings_eq_lem_4406 + mvpolyPolyDef_926 t c0 * mvpolyPolyDef_926 t A) = 0 := by
      rw [hb1] at hσ; linear_combination hσ
    linear_combination (mul_eq_zero.mp e).resolve_left h_ne_zero_hyp_612
  have hc : mvpolyPolyDef_926 t (mvpolyPolyDef_926 t c0) = mvpolyPolyDef_926 t c0 := polynomial_rings_eq_of_mvpoly_poly_lem_48 t c0
  have hu : mvpolyPolyDef_926 t (mvpoly_poly_eq_lem_1986 - mvpolyPolyDef_926 t c0 * B) = 0 := by
    rw [map_sub, map_mul, hc, hb1]; ring
  have core_arithmetic_eq_lem_15176 : mvpolyPolyDef_926 t (polynomial_rings_eq_lem_4406 + mvpolyPolyDef_926 t c0 * A) = 0 := by
    rw [map_add, map_mul, hc, hb2]; ring
  obtain ⟨u, hu'⟩ := h_exists_hyp_268 (mvpoly_poly_eq_lem_1986 - mvpolyPolyDef_926 t c0 * B)
  obtain ⟨v, hv'⟩ := h_exists_hyp_268 (polynomial_rings_eq_lem_4406 + mvpolyPolyDef_926 t c0 * A)
  rw [hu, zero_add] at hu'
  rw [core_arithmetic_eq_lem_15176, zero_add] at hv'
  have hg' : zmodZmodDef_22 t * g = zmodZmodDef_22 t * (u * A + v * B) := by
    rw [← hb]
    linear_combination A * hu' + B * hv'
  rw [mul_left_cancel₀ h_ne_zero_hyp_608 hg']
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs1274
