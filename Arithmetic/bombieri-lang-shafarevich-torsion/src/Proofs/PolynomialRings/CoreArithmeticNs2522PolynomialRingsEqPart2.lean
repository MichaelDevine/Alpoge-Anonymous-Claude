import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs2794
import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 MvPolynomial

variable {g N k n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F G : V (Fin g) → ℂ}

theorem AbelianHeightsNs520.polynomial_rings_eq_lem_572 (h : MatrixLinearNs1282 Ω) (hF : AbelianHeightsNs520 N Ω k F) (hG : AbelianHeightsNs520 N Ω k G) (a : V (Fin g)) :
    AbelianHeightsNs520 N Ω (k + k) fun x => F (x + a) * G (x - a) := by
  have e (x) : F (x + a) * G (x - a) = mvpoly_poly_eq_lem_4 k a F x * mvpoly_poly_eq_lem_4 k (-a) G x := by
    rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, mul_mul_mul_comm, ← artin_galois_eq_lem_10166, ← neg_one_smul ℝ a, matrix_linear_eq_lem_5380, neg_one_smul, ← sub_eq_add_neg]
    simp [torus_fourier_ne_zero_lem]
  refine ⟨?_, fun l => _root_.funext fun x => ?_⟩
  · obtain ⟨p, hp, tensor_liouville_eq_lem⟩ := hF.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h a
    obtain ⟨q, hq, eq⟩ := hG.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h (-a)
    refine ⟨p * q, hp.mul hq, fun x => (e x).trans ?_⟩
    rw [tensor_liouville_eq_lem, eq, mul_mul_mul_comm, ← artin_galois_eq_lem_10166]
    push_cast
    rw [add_mul, Pi.mul_apply]
  · rw [← congrFun (hF.period l) (x + a), ← congrFun (hG.period l) (x - a), mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, mul_mul_mul_comm, ← artin_galois_eq_lem_10166,
      add_right_comm, add_sub_right_comm, sub_eq_add_neg x a, ← neg_one_smul ℝ a, matrix_linear_eq_lem_9632, matrix_linear_eq_lem_9632,
      matrix_linear_eq_lem_7888]
    congr 2
    push_cast
    ring

theorem AbelianHeightsNs520.polynomial_rings_eq_zero_lem_510 (h : MatrixLinearNs1282 Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : AbelianHeightsNs520 N Ω k F) (k₀ : k ≠ 0)
    {a : V (Fin g)} (z : ∀ j < ((k + k) * N ^ 2) ^ g, F (j • a) = 0) (j : ℕ) : F (j • a) = 0 := by
  induction j using Nat.strong_induction_on with
  | _ J ih =>
  by_contra ne
  choose b hb using fun s : Fin (J + 1) =>
    Function.ne_iff.1 (abs_ne_zero_lem_314 h hN N₀ ((J - s.1) • a - s.1 • a))
  have := AbelianHeightsNs520.card_le_of_matrix_lem_2 h hN N₀ (k := k + k) (by omega) (α := Fin (J + 1)) (fun s =>
    hF.polynomial_rings_eq_lem_572 h (mul_one k ▸ (witt_subspace_eq_lem_2652 h hN (b s)).pow k) (s.1 • a))
    (Fintype.linearIndependent_iff.2 fun c hc s => by
      induction s using WellFoundedGT.induction with
      | ind s up =>
      have e := congrFun hc ((J - s.1) • a)
      rw [Finset.sum_apply, Finset.sum_eq_single s (fun u _ us => by
        rcases us.lt_or_gt with lt | gt
        · have : u.1 < s.1 := lt
          simp only [Pi.smul_apply, ← add_smul, ih (J - s + u) (by omega), zero_mul, smul_zero]
        · rw [up u gt, zero_smul, Pi.zero_apply]) (by simp)] at e
      simp only [Pi.smul_apply, ← add_smul, Nat.sub_add_cancel s.is_le] at e
      exact (mul_eq_zero.1 e).resolve_right (mul_ne_zero ne (pow_ne_zero k (hb s))))
  simp only [Fintype.card_fin] at this
  exact ne (z J this)

def IsMvpolyPolyNeZeroPred (g N k : ℕ) : ℕ := ((k + k) * N ^ 2) ^ g + 1

theorem ArtinGaloisNs2794.artin_galois_eq_zero_of_mvpoly_poly_lem_94 {L : Type} [Field L] (o : ArtinGaloisNs2794 g N L) (hN : Even N) (N₀ : N ≠ 0)
    {Q : MvPolynomial (MatrixLinearNs1568 (Fin g) N) ℂ} (hQ : Q.IsHomogeneous n) (hn : n ≤ k)
    (z : ∀ j < IsMvpolyPolyNeZeroPred g N k, eval (core_arithmetic_nonempty_lem N o.Ω (j • o.a)) Q = 0) (x) : eval (core_arithmetic_nonempty_lem N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.dense Q n hQ ((artin_galois_lt_lem_900 o.absDef_314 hN id hQ).polynomial_rings_eq_zero_lem_510 o.absDef_314 hN N₀ n₀ fun j hj =>
      z j (hj.trans_le (le_add_right (by gcongr)))) x

end CoreArithmeticNs2522
