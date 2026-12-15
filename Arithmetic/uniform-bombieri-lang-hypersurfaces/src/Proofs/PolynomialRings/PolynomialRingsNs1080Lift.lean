import Proofs.CoreArithmetic.PolynomialRingsNs1080CoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs1080MvpolyPolyLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1080
open Set PolynomialRingsNs274 MvPolynomial
attribute [local irreducible] tensorPower
variable {K : Type} [Field K] [CharZero K] {R : ℕ} {T : CoreArithmeticNs1748 K} {α β : Type} [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] {w : T.W} (a : α)
variable (ρ : ∀ w, PolynomialRingsNs756 (T.r w)) (c : ∀ w w', Core (T.r w) (T.r w'))
include ρ c
theorem lift (o : 2 ≤ R) (p : diff_deriv_eq_lem K α ≤ R) (q : diff_deriv_eq_lem K β ≤ R) (b : β) (j) {z : K}
    (h : Eqv T ((ack 4)^[7 * diff_deriv_eq_lem K β + 14] R) w (a, MatrixLinearNs44.e (K := K) b j) w (a, z)) : ∃ b' : β, Eqv T R w (a, b) w (a, b') ∧
      MatrixLinearNs44.e b' j = z ∧ ∀ i, MatrixLinearNs44.e (K := K) b i ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem (PolynomialRingsNs1632 R a) → MatrixLinearNs44.e (K := K) b' i ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem (PolynomialRingsNs1632 R a) := by
  have l : diff_deriv_eq_lem K (α × K) ≤ 2 * R := Fintype.card_sum.trans_le ((add_le_add p (show diff_deriv_eq_lem K K ≤ R from
    Fintype.card_unit.trans_le (by omega))).trans (two_mul R).ge)
  rw [show 7 * diff_deriv_eq_lem K β + 14 = 9 + (7 * diff_deriv_eq_lem K β + 5) by omega, Function.iterate_add_apply] at h
  have := matrix_linear_prop_of_card_sum_lem_2 ρ o (polynomial_rings_le_lem_1128 le_rfl _) (polynomial_rings_le_lem_1128 (y := ack 4 R) (l.trans (le_trans (by omega) (polynomial_rings_le_lem_12 le_rfl))) (7 * diff_deriv_eq_lem K β + 4)) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := IsAbsExistsPred4 (ρ w) (ρ w) (c w w) (((poly_abs_le_lem_6 R).image _).union (finite_range _)) (MatrixLinearNs44.e b) Finset.univ _ this
  obtain ⟨b', rfl⟩ := (MatrixLinearNs44.e (K := K) (α := β)).surjective b'
  refine ⟨b', polynomial_rings_prop_of_abs_lem_30 ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (matrix_linear_subset_lem_88 ?_)), sub_eq_zero.1
    ((t.z (ρ w) (ρ w) coeff_eq_lem_2 _ (up (core_arithmetic_prop_lem_12 (k := 0) (ArtinGaloisStruct12 (.inr ⟨j, by simp, rfl⟩)) (ArtinGaloisStruct12 (.inl (.inr ⟨.inr (), rfl⟩)))) (polynomial_rings_le_lem_1128 o _))).1 (sub_self _)),
    fun i ⟨_, ⟨P, u, e⟩, v, s⟩ => ⟨_, ⟨P, u, e⟩, v, ?_⟩⟩
  · rintro _ (m | ⟨i | i, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩]
  have g : Eqv T R w (a, MatrixLinearNs44.e (K := K) b i) w (a, MatrixLinearNs44.e (K := K) b' i) := polynomial_rings_prop_of_abs_lem_30 l (t.mono (matrix_linear_subset_lem_88 (by
    rintro _ (m | ⟨i | _, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩])))
  have z := mvpoly_poly_le_lem_318 (σ := MatrixLinearNs44.ι K (α × K)) (polynomial_rings_le_lem_102 (K := K) (show 1 ≤ R by omega))
  have := (g P _ u z).and (g _ P z u)
  simp only [PureShimuraBounds.ev, eval_C, ← (ρ w).zero] at this
  rw [← e, polynomial_rings_le_of_mvpoly_poly_lem_10] at s ⊢
  exact this.1 s
theorem polynomial_rings_le_lem_1462 (o : ∀ w, One (T.r w)) : PureShimuraBounds.K.IsNcardAbsExistsPred22 T := fun α β _ _ R l p q S d w a b h => by
  classical
  replace l : 65536 ≤ R := l
  have on := fun R' (u : R ≤ R') => mvpoly_poly_eq_lem (x := (ack 4)^[7 * diff_deriv_eq_lem K β + 14] R') a (o w) (polynomial_rings_le_lem_1128 (by omega) _)
    (polynomial_rings_le_lem_1128 (x := diff_deriv_eq_lem K α + 1) (y := ack 4 R') (le_trans (by omega) (polynomial_rings_le_lem_12 u)) (7 * diff_deriv_eq_lem K β + 13))
  have e' : ∀ k R', ack 4 (ack 4 ((ack 4)^[k] R')) = (ack 4)^[k + 2] R' := fun k R' =>
    (Function.iterate_add_apply _ 2 k R').symm.trans (by rw [add_comm])
  have e : ∀ R', ack 4 (ack 4 ((ack 4)^[7 * diff_deriv_eq_lem K β + 14] R')) = (ack 4)^[7 * diff_deriv_eq_lem K β + 16] R' := e' _
  have rr := Nat.le_mul_self R
  have n : ∀ k, k ≤ 99 * (R * R) → (ack 4)^[k] R ≤ A 2 R := fun k u =>
    have := (polynomial_rings_le_lem_16 (le_refl R) le_rfl).trans (polynomial_rings_exists_lem_148 (R := R) (c := 2) (by omega) (by omega))
    have := lt_ack_right 6 R
    ((ack_mono_right 4).iterate k this.le).trans (polynomial_rings_exists_lem_148 (by omega) (by omega))
  simp only [e] at on
  refine ⟨?_, fun f => ?_⟩
  · suffices ∀ s : Finset (MatrixLinearNs44.ι K β), ∃ b', S w (a, b') ∧ ∀ j ∈ s, MatrixLinearNs44.e (K := K) b' j ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem (PolynomialRingsNs1632 ((ack 4)^[(7 * diff_deriv_eq_lem K β + 16) * s.card] R) a)
      from (this .univ).imp fun b' t => ⟨t.1, polynomial_rings_eq_lem_2100 a fun j => polynomial_rings_subset_lem_16 (n _ ((Nat.mul_le_mul (show _ ≤ 99 * R by omega) q).trans
        (mul_assoc _ _ _).le)) (t.2 j (by simp))⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨b, h, by simp⟩
    | insert j s m t =>
      obtain ⟨b, h, t⟩ := t
      obtain ⟨z, u, v⟩ := (on _ (polynomial_rings_le_lem_1128 le_rfl ((7 * diff_deriv_eq_lem K β + 16) * s.card)) (MatrixLinearNs44.e b j)).2
      obtain ⟨b', v1, rfl, v3⟩ := lift a ρ c (polynomial_rings_le_lem_1128 (by omega) _) (polynomial_rings_le_lem_1128 p _) (polynomial_rings_le_lem_1128 q _) b j v
      rw [Finset.card_insert_of_notMem m, mul_add_one, add_comm (_ * _), Function.iterate_add_apply]
      exact ⟨b', d _ _ _ _ (abs_le_lem_1372 v1 (polynomial_rings_le_lem_1128 le_rfl _)) h, Finset.forall_mem_insert _ _ _ |>.2
        ⟨u, fun i r => polynomial_rings_subset_lem_16 (polynomial_rings_le_lem_1128 le_rfl _) (v3 i (t i r))⟩⟩
  have t : ∀ b ∈ {b' | S w (a, b')}, ∀ j, MatrixLinearNs44.e (K := K) b j ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem (PolynomialRingsNs1632 ((ack 4)^[7 * diff_deriv_eq_lem K β + 16] R) a) := fun b h j =>
    (on R le_rfl _).1.resolve_right (not_not.2 ((f.image fun b => MatrixLinearNs44.e (K := K) b j).mono fun z v =>
      (lift a ρ c (by omega) p q b j v).imp fun b' v => ⟨d _ _ _ _ v.1 h, v.2.1⟩))
  obtain ⟨u, v⟩ := ncard_le_lem_56 (K := K) a (polynomial_rings_le_lem_1128 p (7 * diff_deriv_eq_lem K β + 16))
  have g := polynomial_rings_le_lem_1128 l (7 * diff_deriv_eq_lem K β + 16)
  exact ⟨polynomial_rings_eq_lem_2100 a fun j => polynomial_rings_subset_lem_16 (n _ (by omega)) (t b h j), (card_le_of_mvpoly_poly_lem_20 (card_ncard_nat_deg_le_lem u).1 _ t (MatrixLinearNs44.e (K := K) (α := β)).injective.injOn).2.trans
    ((artin_galois_le_of_nat_deg_lem (v.trans (Nat.le_add_right _ 2)) ((polynomial_rings_le_lem_1128 q _).trans ((polynomial_rings_le_lem_384 5 _).trans (Nat.le_add_right _ 2)))).trans ((polynomial_rings_le_lem_240 6 _).trans
      ((ack_mono_right 4 (le_trans (by omega) (polynomial_rings_le_lem_12 (le_refl ((ack 4)^[7 * diff_deriv_eq_lem K β + 16] R))))).trans
        ((e' _ R).trans_le (n _ (by omega))))))⟩
omit ρ c in
theorem polynomial_rings_eq_lem_1386 : PureShimuraBounds.K.IsPolynomialRingsEqPred660 := polynomial_rings_le_lem_1462 (T := artinGaloisDef_1422) (fun _ => core_arithmetic_eq_lem_17026) (fun _ _ => core_arithmetic_le_lem_2446) fun _ => combinatorics_graph_eq_lem_964
end PureShimuraBounds.PolynomialRingsNs1080
