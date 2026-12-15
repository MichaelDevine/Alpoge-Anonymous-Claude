import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.PolynomialRings.PolynomialRingsNs1080AbsLe828

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1080
open Set PolynomialRingsNs274
variable {K : Type} [Field K] {R k : ℕ}
theorem poly_abs_le_lem_6 [CharZero K] (R : ℕ) : {z : K | PolynomialRingsNs410 R z}.Finite := by
  classical
  refine (Polynomial.bUnion_roots_finite (algebraMap ℤ K) R (finite_Icc (-R : ℤ) R)).subset fun z ⟨P, o, d, c, e⟩ => ?_
  exact mem_biUnion (show P ∈ {f : Polynomial ℤ | _ ∧ ∀ i, _} from ⟨d, fun i => abs_le.1 (c i)⟩) (Multiset.mem_toFinset.2
    (Polynomial.mem_aroots.2 ⟨o, e⟩))
theorem abs_le_lem_1670 (h : 2 ≤ R) : PolynomialRingsNs1974 fun c => {z : K | PolynomialRingsNs410 (tensorPower^[4 * c] R) z} := by
  have i : ∀ c, ∀ z : ℤ, |z| ≤ 1 → PolynomialRingsNs410 (tensorPower^[c] R) (z : K) := fun c z a =>
    have := h.trans (polynomial_rings_le_lem_384 c R); polynomial_rings_le_of_abs_lem_8 (a.trans (by omega)) (by omega)
  refine ⟨⟨by simpa using i 0 0 (by simp), by simpa using i 0 1 (by simp)⟩, fun c a p => ?_⟩
  simp only [mul_add, add_comm (4 * c), mul_one, Function.iterate_add_apply, mem_setOf_eq]
  exact ⟨polynomial_rings_le_lem_1476 p (polynomial_rings_le_lem_384 4 _), by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using card_sum_le_lem_134 (i _ (-1) (by simp)) p (h.trans (polynomial_rings_le_lem_384 _ R)),
    fun b q => ⟨polynomial_rings_le_lem_932 p q (h.trans (polynomial_rings_le_lem_384 _ R)), card_sum_le_lem_134 p q (h.trans (polynomial_rings_le_lem_384 _ R))⟩⟩
variable {T : CoreArithmeticNs1748 K} {α β : Type} [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] {w w' : T.W} {a a' : α}
theorem abs_le_lem_1372 {R' : ℕ} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' := fun P Q p q => h P Q (polynomial_rings_eq_lem_1320 p l) (polynomial_rings_eq_lem_1320 q l)
theorem polynomial_rings_prop_of_abs_lem_30 (c : diff_deriv_eq_lem K α ≤ 2 * R) (h : ConvexMeasureSitesNs2 (T.r w) (T.r w') (core_arithmetic_eq_lem_154 ((ack 4)^[5] R) (complexAnalyticDef_130 {z | PolynomialRingsNs410 R z} (MatrixLinearNs44.e a) (MatrixLinearNs44.e a')))) :
    Eqv T R w a w' a' := fun P Q p q => by
  have l : R + diff_deriv_eq_lem K α + 1 + (R + 1) ^ diff_deriv_eq_lem K α ≤ ack 4 (ack 4 (ack 4 (ack 4 (ack 4 R)))) := by
    have b := polynomial_rings_le_lem_12 (le_refl R)
    have := (Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self R)) (diff_deriv_eq_lem K α)).trans ((pow_mul 2 _ _).ge.trans
      (polynomial_rings_le_lem_2 (polynomial_rings_le_lem_16 (y := ack 4 R) (by omega) (by omega))))
    have := polynomial_rings_le_lem_12 (polynomial_rings_le_lem_12 (polynomial_rings_le_lem_12 b))
    have := polynomial_rings_le_lem_12 (le_refl (ack 4 (ack 4 (ack 4 (ack 4 R)))))
    simp only [Nat.succ_eq_add_one] at *
    omega
  exact h _ (up (matrix_linear_mem_of_coeff_lem _ _ p.1 p.2) l) _ (up (matrix_linear_mem_of_coeff_lem _ _ q.1 q.2) l)
variable (ρ : ∀ w, PolynomialRingsNs756 (T.r w))
include ρ
theorem matrix_linear_prop_of_card_sum_lem_2 (o : 2 ≤ R) (l : R ≤ k) (c : diff_deriv_eq_lem K α ≤ k) (h : Eqv T ((ack 4)^[9] k) w a w' a') :
    ConvexMeasureSitesNs2 (T.r w) (T.r w') (core_arithmetic_eq_lem_154 k (complexAnalyticDef_130 {z | PolynomialRingsNs410 R z} (MatrixLinearNs44.e a) (MatrixLinearNs44.e a'))) := by
  have b := polynomial_rings_le_lem_12 (le_refl k)
  have e := polynomial_rings_le_lem_2 (polynomial_rings_le_lem_16 (x := 2 * k + 2 + 1) (z := diff_deriv_eq_lem K α + 2) b (by omega))
  have t : ∀ P : MvPolynomial (MatrixLinearNs44.ι K α) K, P.totalDegree ≤ 2 ^ (2 * k + 2) ∧ (∀ m, PolynomialRingsNs410 (tensorPower^[4 * 2 ^ ((2 * k + 2 + 1) * (diff_deriv_eq_lem K α + 2))] R)
      (P.coeff m)) → PolynomialRingsNs8 ((ack 4)^[9] k) P := fun P p => ⟨p.1.trans (polynomial_rings_le_lem_1128 (polynomial_rings_le_lem_2 (y := ack 4 k) (by omega)) 7), fun m => polynomial_rings_le_lem_1476 (p.2 m)
        ((polynomial_rings_le_lem_240 _ R).trans (ack_mono_right 4 (le_trans (by
          have : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 k))) := polynomial_rings_le_lem_1128 l 4
          omega) (polynomial_rings_le_lem_12 (polynomial_rings_le_lem_12 (polynomial_rings_le_lem_12 (polynomial_rings_le_lem_12 (le_refl (ack 4 (ack 4 (ack 4 (ack 4 k))))))))))))⟩
  refine polynomial_rings_prop_of_mvpoly_poly_lem_578 _ _ (ρ w) (ρ w') (abs_le_lem_1670 o) ?_
  rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
  exact h P Q (t P p) (t Q q)
variable [CharZero K] (c : ∀ w w', Core (T.r w) (T.r w'))
include c
theorem polynomial_rings_exists_lem_746 (o : 2 ≤ R) (p : diff_deriv_eq_lem K α ≤ R) (q : diff_deriv_eq_lem K β ≤ R) (h : Eqv T ((ack 4)^[7 * diff_deriv_eq_lem K β + 14] R) w a w' a') (b : β) :
    ∃ b', Eqv T R w (a, b) w' (a', b') := by
  rw [show 7 * diff_deriv_eq_lem K β + 14 = 9 + (7 * diff_deriv_eq_lem K β + 5) by omega, Function.iterate_add_apply] at h
  have := matrix_linear_prop_of_card_sum_lem_2 ρ o (polynomial_rings_le_lem_1128 le_rfl _) (polynomial_rings_le_lem_1128 p _) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := IsAbsExistsPred4 (ρ w) (ρ w') (c w w') (((poly_abs_le_lem_6 R).image _).union (finite_range _)) (MatrixLinearNs44.e b) Finset.univ _ this
  refine ⟨MatrixLinearNs44.e.symm b', polynomial_rings_prop_of_abs_lem_30 ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (matrix_linear_subset_lem_88 ?_))⟩
  rintro _ (m | ⟨i | i, rfl⟩)
  exacts [.inl (.inl m), .inl (.inr ⟨i, rfl⟩), .inr ⟨i, by simp, Prod.ext rfl (congrFun (MatrixLinearNs44.e.apply_symm_apply b').symm i)⟩]
theorem artin_galois_le_lem_1664 : PureShimuraBounds.K.MatrixLinearNs502 T := fun _ _ _ _ R o p q _ _ _ _ h =>
  have : 65536 ≤ R := o
  polynomial_rings_exists_lem_746 ρ c (by omega) p q (abs_le_lem_1372 h (polynomial_rings_exists_lem_148 (by omega) (by omega)))
end PureShimuraBounds.PolynomialRingsNs1080
