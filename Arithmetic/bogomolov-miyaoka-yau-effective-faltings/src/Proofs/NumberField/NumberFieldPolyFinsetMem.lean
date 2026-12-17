module
public import Proofs.NumberField.NumberFieldPolyAlgHom

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial
open scoped Polynomial.Bivariate

namespace AuxNs4991

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {u v w : K}
include hG

private theorem finset_sum_mem_lem_75 {d : ℕ} {a : ℕ → K} (hd : d ≤ G^[i] b)
    (ha : ∀ j, AuxNs4991 F J x y (G^[i] b) (a j)) (aux_sym_6589 : AuxNs4991 F J x y (G^[i] b) v) :
    AuxNs4991 F J x y (G^[i + 3] b) (∑ j ∈ Finset.range (d + 1), a j * v ^ j) := by
  have hcard : (Finset.range (d + 1)).card ≤ G^[i + 2] b := by
    rw [Finset.card_range]
    have h₁ := hG.aux_le_lem_9459 1 (G^[i] b)
    rw [← Function.iterate_add_apply] at h₁
    exact hG.up (i := 1 + i) (by omega) (by omega)
  refine AuxNs4991.aux_sym_39 hG (i := i + 2) hcard fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact AuxNs4991.mul hG (i := i + 1) (AuxNs4991.up hG (ha j) (Nat.le_succ i))
    (AuxNs4991.pow hG aux_sym_6589 (hj'.trans hd))

theorem aeval {p : F[X]} (h : AuxNs4991 F J x y (G^[i] b) w) (hp : (auxDef_6454 F J).aux_decl_80.size p ≤ G^[i] b) :
    AuxNs4991 F J x y (G^[i + 5] b) (Polynomial.aeval w p) := by
  rw [aeval_def, eval₂_eq_sum_range]
  refine AuxNs4991.up hG (finset_sum_mem_lem_75 hG (i := i + 1) ?_ ?_ ?_) (by omega)
  · exact hG.up ((auxDef_6454 F J).poly_le_lem_3 hG hp) (Nat.le_succ i)
  · exact fun j => const ((auxDef_6454 F J).aux_le_lem_10105 hG hp j)
  · exact AuxNs4991.up hG h (Nat.le_succ i)

theorem poly_lem_2 {P : F[X][Y]} (hu : AuxNs4991 F J x y (G^[i] b) u)
    (aux_sym_6589 : AuxNs4991 F J x y (G^[i] b) v) (hP : (auxDef_6454 F J).aux_sym_3472.size P ≤ G^[i] b) :
    AuxNs4991 F J x y (G^[i + 10] b) (Polynomial.aevalAeval u v P) := by
  have e : Polynomial.aevalAeval u v P =
      ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.aeval u (P.coeff j) * v ^ j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  rw [e]
  refine AuxNs4991.up hG (finset_sum_mem_lem_75 hG (i := i + 6) ?_ ?_ ?_) (by omega)
  · exact hG.up ((auxDef_6454 F J).aux_decl_80.poly_le_lem_3 hG hP) (by omega)
  · exact fun j => AuxNs4991.aeval hG (i := i + 1) (AuxNs4991.up hG hu (Nat.le_succ i))
      ((auxDef_6454 F J).aux_decl_80.aux_le_lem_10105 hG hP j)
  · exact AuxNs4991.up hG aux_sym_6589 (by omega)

theorem trans (h : AuxNs4991 F J u v (G^[i] b) w) (hu : AuxNs4991 F J x y (G^[i] b) u)
    (aux_sym_6589 : AuxNs4991 F J x y (G^[i] b) v) : AuxNs4991 F J x y (G^[i + 11] b) w := by
  obtain ⟨P, Q, hP, hQ, h_step_17208, e⟩ := h
  have hw : w = Polynomial.aevalAeval u v P / Polynomial.aevalAeval u v Q := by
    rw [← e, mul_div_cancel_right₀ _ h_step_17208]
  rw [hw]
  exact AuxNs4991.aux_decl_448 hG (i := i + 10) (AuxNs4991.poly_lem_2 hG hu aux_sym_6589 hP)
    (AuxNs4991.poly_lem_2 hG hu aux_sym_6589 hQ)

theorem aux_lem_13370 {α : Type*} [Finite α] {f : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hf : ∀ a, AuxNs4991 F J x y (G^[i] b) (f a)) :
    ∃ (P : α → F[X][Y]) (Q : F[X][Y]), (∀ a, (auxDef_6454 F J).aux_sym_3472.size (P a) ≤ G^[i + 2] b) ∧
      (auxDef_6454 F J).aux_sym_3472.size Q ≤ G^[i + 2] b ∧ Polynomial.aevalAeval x y Q ≠ 0 ∧
      ∀ a, f a * Polynomial.aevalAeval x y Q = Polynomial.aevalAeval x y (P a) := by
  classical
  have := Fintype.ofFinite α
  unfold AuxNs4991 at hf
  choose P Q hP hQ h_step_17208 e using hf
  have hcard : (Finset.univ : Finset α).card ≤ G^[i] b := by
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have h_step_24792 : ∀ a, (Finset.univ.erase a).card ≤ G^[i] b := fun a => Finset.card_erase_le.trans hcard
  refine ⟨fun a => P a * ∏ c ∈ Finset.univ.erase a, Q c, ∏ c, Q c, fun a => ?_, ?_, ?_, fun a => ?_⟩
  · exact (auxDef_6454 F J).aux_sym_3472.aux_sym_351 hG (hG.up (hP a) (Nat.le_succ i))
      ((auxDef_6454 F J).aux_sym_3472.aux_le_lem_9 hG (h_step_24792 a) fun c _ => hQ c)
  · exact hG.up ((auxDef_6454 F J).aux_sym_3472.aux_le_lem_9 hG hcard fun c _ => hQ c) (Nat.le_succ _)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun c _ => h_step_17208 c
  · rw [map_mul, map_prod, map_prod,
      ← Finset.mul_prod_erase Finset.univ (fun c => Polynomial.aevalAeval x y (Q c)) (Finset.mem_univ a),
      ← mul_assoc, e a]

end AuxNs4991

end aux_sym_5167.aux_sym_3096
