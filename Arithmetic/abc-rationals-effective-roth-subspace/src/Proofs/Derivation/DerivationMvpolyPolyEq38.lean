import Proofs.MvPolynomial.MvpolyPolyAlgHom53

noncomputable section
namespace aux_sym_4781.AuxNs1710.aux_sym_7744
open aux_sym_5167
open D Polynomial

variable {F : Type} [Field F]

private theorem mvpoly_coeff_eq_lem_25 (i : Fin 2) (G : (AuxStruct153 F)[X]) (n : ℕ) :
    (aux_sym_3308 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  by_cases h : G.coeff n = 0 <;> simp [aux_sym_3308, Polynomial.coeff_monomial, h]

private theorem aux_lem_16951 (i : Fin 2) (G H : (AuxStruct153 F)[X]) : aux_sym_3308 i (G + H) = aux_sym_3308 i G + aux_sym_3308 i H := by
  ext1 n
  simp [mvpoly_coeff_eq_lem_25]

private theorem aux_lem_28156 (i : Fin 2) (G H : (AuxStruct153 F)[X]) : aux_sym_3308 i (G * H) = aux_sym_3308 i G * H + G * aux_sym_3308 i H := by
  ext1 n
  simp only [mvpoly_coeff_eq_lem_25, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, Derivation.leibniz,
      smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem aux_lem_13682 (i : Fin 2) (a : AuxStruct153 F) : aux_sym_3308 i (Polynomial.C a) =
    Polynomial.C (MvPolynomial.pderiv i a) := by
  ext1 n
  by_cases hn : n = 0 <;> simp [mvpoly_coeff_eq_lem_25, Polynomial.coeff_C, hn]

private theorem aux_lem_24532 (i : Fin 2) : aux_sym_3308 i (Polynomial.X : (AuxStruct153 F)[X]) = 0 := by
  ext1 n
  by_cases hn : n = 1 <;> simp [mvpoly_coeff_eq_lem_25, Polynomial.coeff_X, hn, eq_comm]

private theorem aux_decl_49 (u v : F) (δ : (AuxStruct153 F)[X] → (AuxStruct153 F)[X]) (aux_sym_1264 : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hC : ∀ c : F, δ (Polynomial.C (MvPolynomial.C c)) = 0)
    (Q : MvPolynomial (Fin 3) F) :
    δ (aux_sym_7565 u v Q) =
      ∑ j, aux_sym_7565 u v (MvPolynomial.pderiv j Q) * δ (aux_sym_7565 u v (MvPolynomial.X j)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp only [map_add, aux_sym_1264, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, hmul, hp]
    fin_cases n <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

private theorem mvpoly_poly_lem_19 (u v : F) :
    aux_sym_7565 u v (MvPolynomial.X 0) =
      Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X := by
  simp [aux_sym_7565]

private theorem mvpoly_poly_eq_lem_13 (u v : F) : aux_sym_7565 u v (MvPolynomial.X 1) = Polynomial.X := by
  simp [aux_sym_7565]

private theorem mvpoly_poly_lem_10 (u v : F) :
    aux_sym_7565 u v (MvPolynomial.X 2) =
      Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X := by
  simp [aux_sym_7565]

private theorem mvpoly_eq_lem_201 (u v : F) (Q : MvPolynomial (Fin 3) F) :
    aux_sym_3308 0 (aux_sym_7565 u v Q) = aux_sym_7565 u v (MvPolynomial.pderiv 0 Q) := by
  rw [aux_decl_49 u v (aux_sym_3308 0) (aux_lem_16951 0) (aux_lem_28156 0) (fun c => by simp [aux_lem_13682]),
    Fin.sum_univ_three, mvpoly_poly_lem_19, mvpoly_poly_eq_lem_13, mvpoly_poly_lem_10]
  simp [aux_lem_16951, aux_lem_28156, aux_lem_13682, aux_lem_24532, MvPolynomial.pderiv_X]

private theorem mvpoly_eq_lem_238 (u v : F) (Q : MvPolynomial (Fin 3) F) :
    aux_sym_3308 1 (aux_sym_7565 u v Q) = aux_sym_7565 u v (MvPolynomial.pderiv 2 Q) := by
  rw [aux_decl_49 u v (aux_sym_3308 1) (aux_lem_16951 1) (aux_lem_28156 1) (fun c => by simp [aux_lem_13682]),
    Fin.sum_univ_three, mvpoly_poly_lem_19, mvpoly_poly_eq_lem_13, mvpoly_poly_lem_10]
  simp [aux_lem_16951, aux_lem_28156, aux_lem_13682, aux_lem_24532, MvPolynomial.pderiv_X]

private theorem mvpoly_poly_eq_lem_48 (u v : F) (Q : MvPolynomial (Fin 3) F) :
    derivative (aux_sym_7565 u v Q) = Polynomial.C (MvPolynomial.C u) * aux_sym_7565 u v
        (MvPolynomial.pderiv 0 Q) +
      aux_sym_7565 u v (MvPolynomial.pderiv 1 Q) + Polynomial.C (MvPolynomial.C v) * aux_sym_7565 u v
          (MvPolynomial.pderiv 2 Q) := by
  rw [aux_decl_49 u v derivative (fun a b => derivative_add) (fun a b => derivative_mul)
      (fun c => derivative_C),
    Fin.sum_univ_three, mvpoly_poly_lem_19, mvpoly_poly_eq_lem_13, mvpoly_poly_lem_10]
  simp
  ring

private theorem mvpoly_alg_hom_lem_28 (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    aux_sym_42 (lift L (aux_sym_7565 u v P)) x y z =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  unfold aux_sym_42 lift
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_7565, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [aux_sym_7565]

private theorem mvpoly_poly_lem_21 (L : Type) [Field L] [Algebra F L] (k : F) (H : (AuxStruct153 F)[X])
    (x y z : L) :
    aux_sym_42 (lift L (Polynomial.C (MvPolynomial.C k) * H)) x y z =
        algebraMap F L k * aux_sym_42 (lift L H) x y z := by
  unfold aux_sym_42 lift
  simp [Polynomial.map_mul, Polynomial.eval₂_mul]

private theorem aux_eq_lem_8559 (L : Type) [Field L] [Algebra F L] (A B : (AuxStruct153 F)[X]) (x y z : L) :
    aux_sym_42 (lift L (A + B)) x y z = aux_sym_42 (lift L A) x y z + aux_sym_42 (lift L B) x y z := by
  unfold aux_sym_42 lift
  simp [Polynomial.map_add, Polynomial.eval₂_add]

theorem ne_zero_of_mvpoly_eval_lem {N : ℕ} {G : MvPolynomial (Fin 3) F} (hS : auxDef_101 N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) {x y z : AlgebraicClosure F}
    (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    aux_sym_42 (lift _ (aux_sym_3308 0 (aux_sym_864 G u v))) x y z ≠ 0 ∨ aux_sym_42 (lift _ (aux_sym_3308 1 (aux_sym_864 G u v))) x y z ≠ 0 ∨
      aux_sym_42 (lift _ (derivative (aux_sym_864 G u v))) x y z ≠ 0 := by
  obtain ⟨P, h_step_45036⟩ : ∃ P : Fin 3 → AlgebraicClosure F,
      P = ![x + algebraMap F _ u * y, y, z + algebraMap F _ v * y] := ⟨_, rfl⟩
  have hk : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G)⁻¹ ≠ 0 := by
    rw [map_inv₀]
    exact inv_ne_zero ((_root_.map_ne_zero _).2 hc)
  have h_step_37899 : ∀ i : Fin 2, aux_sym_3308 i (aux_sym_864 G u v) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * aux_sym_3308 i (aux_sym_7565 u v G) := by
    intro i
    rw [aux_sym_864, aux_lem_28156, aux_lem_13682, MvPolynomial.pderiv_C]
    simp
  have hP : P ≠ 0 := by
    intro h
    have hy : y = 0 := by simpa [h_step_45036] using congrFun h 1
    have hx : x = 0 := by simpa [h_step_45036, hy] using congrFun h 0
    have hz : z = 0 := by simpa [h_step_45036, hy] using congrFun h 2
    rcases hp with hp | hp | hp
    exacts [hp hx, hp hy, hp hz]
  obtain ⟨i, hi⟩ := hS.2 P hP
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hi
  by_contra aux_sym_8036
  simp only [not_or, not_not] at aux_sym_8036
  obtain ⟨e0, e1, e2⟩ := aux_sym_8036
  rw [h_step_37899, mvpoly_poly_lem_21, mvpoly_eq_lem_201, mvpoly_alg_hom_lem_28, ← h_step_45036, mul_eq_zero,
      or_iff_right hk] at e0
  rw [h_step_37899, mvpoly_poly_lem_21, mvpoly_eq_lem_238, mvpoly_alg_hom_lem_28, ← h_step_45036, mul_eq_zero,
      or_iff_right hk] at e1
  rw [aux_sym_864, derivative_mul, derivative_C, zero_mul, zero_add, mvpoly_poly_lem_21, mvpoly_poly_eq_lem_48,
    aux_eq_lem_8559, aux_eq_lem_8559, mvpoly_poly_lem_21, mvpoly_poly_lem_21, mvpoly_alg_hom_lem_28,
        mvpoly_alg_hom_lem_28,
    mvpoly_alg_hom_lem_28, ← h_step_45036, mul_eq_zero, or_iff_right hk, e0, e1] at e2
  simp only [mul_zero, add_zero, zero_add] at e2
  have aux_sym_3246 : ∀ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j G) = 0 := by
    intro j
    fin_cases j
    exacts [e0, e2, e1]
  exact hi (aux_sym_3246 i)

end aux_sym_4781.AuxNs1710.aux_sym_7744
