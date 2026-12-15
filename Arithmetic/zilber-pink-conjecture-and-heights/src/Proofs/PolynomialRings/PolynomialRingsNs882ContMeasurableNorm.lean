import Proofs.AbelianHeights.ZCardStruct40
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.AbelianHeights.MatrixLinearNs206Mono

set_option autoImplicit false
namespace PureShimuraBounds.Z.PolynomialRingsNs882
open MatrixLinearNs2372.CurveReduction MvPolynomial ArtinGaloisNs298.MatrixLinearNs206
open CoreArithmeticNs1418 (absDef_436)

theorem cont_measurable_norm_eq_lem {x : ℕ} (h : 5 ≤ x) : x + x * x ≤ 2 ^ x := by
  induction x, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem IsAbelianHeightsLePred24 {σ F : Type} [Field F] [CharZero F] {t : σ → F} {f : MvPolynomial σ ℤ} {c : ℤ} (d : f = C c) (e : aeval t f = 0) :
    f = 0 := by
  subst d
  rw [show c = 0 by simpa using e, map_zero]
theorem polynomial_rings_le_lem_772 : CardStruct40 := fun ι _ x f s b g => by
  classical
  have up : ∀ n, f^[n] s ≤ f^[n + 1] s := fun n => by
    rw [Function.iterate_succ_apply']; exact (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 3 _).trans (g _)
  have abs_lt_lem_418 : ∀ n, 5 ≤ f^[n] s := fun n => le_trans (le_trans (by norm_num) b) (monotone_nat_of_le_succ up n.zero_le)
  have l1 : ∀ n, 1 ≤ f^[n] s := fun n => le_trans (by norm_num) (abs_lt_lem_418 n)
  obtain ⟨i, l, st⟩ : ∃ i ≤ 2 ^ Fintype.card ι, Stab (f^[i] s) (f^[i + 1] s) x := by
    by_contra hn
    obtain ⟨B, mem⟩ : ∃ B : ℕ → Finset (Set ι), ∀ n t, t ∈ B n ↔ Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s) :=
      ⟨fun n => Finset.univ.filter fun t => Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s), fun n t => by
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
    have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (B n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
      induction n with
      | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
      | succ n ih =>
        intro h
        have : (B (n + 1)).card < (B n).card := Finset.card_lt_card ⟨fun t u => (mem _ _).2 (inj_eq_lem_34 ((mem _ _).1 u) (up n)),
          fun sub => hn ⟨n, by omega, matrix_linear_eq_lem_11074 (l1 n) fun t u => (mem _ _).1 (sub ((mem _ _).2 u))⟩⟩
        have := ih (by omega)
        omega
    have := key _ le_rfl
    omega
  obtain ⟨I, a, IsMatrixLinearLePred76⟩ := Set.exists_max_image {I : Finset ι | Indep (x ∘ (Subtype.val : I → ι)) (f^[i] s)} Finset.card
    (Set.toFinite _) ⟨∅, fun q _ => IsAbelianHeightsLePred24 (eq_C_of_isEmpty q)⟩
  obtain ⟨P, c⟩ := matrix_linear_exists_lem_412 st (l1 i) a fun j h => by
    choose e he using fun a : Finset.univ.map ⟨_, inj_eq_lem_24 h (l1 i)⟩ => Finset.mem_map.1 a.2
    have := IsMatrixLinearLePred76 _ (tensor_liouville_eq_lem_104 (matrix_linear_eq_of_inj_lem_56 h (e := e) fun u v z => Subtype.ext ((he u).2.symm.trans (z ▸ (he v).2)))
      fun a => congrArg x (he a).2.symm)
    simp at this
  refine ⟨i, l, I, P, c.ind, fun j => (c.sz j).mono (cont_measurable_norm_eq_lem (abs_lt_lem_418 i)), fun j => ?_, c.free, by simp⟩
  rw [show (fun o : Option I => o.elim (x j) fun i => x i) = x ∘ polynomial_rings_exists_lem_684 Subtype.val j from funext fun o => by cases o <;> rfl]
  exact ⟨c.root j, c.sep j⟩
theorem abs_le_lem_734 (k R : ℕ) : absDef_436 k (R + 1) ≤ PolynomialRingsNs274.tensorPower^[k + 1] R := by
  induction k with
  | zero => exact (pow_one (R + 1)).ge.trans (PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (x := R) (by omega) (by omega))
  | succ k ih => rw [Function.iterate_succ_apply']; exact PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (Nat.le_add_left _ _) (ih.trans (Nat.le_add_right _ _))
theorem core_arithmetic_eq_lem_4152 : IsAbelianHeightsEqPred770 := fun k _ s R w z b l ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ => by
  rw [← show (fun o : Option (Fin s) => o.elim z w) ∘ polynomial_rings_exists_lem_684 some none = fun o => o.elim z w from
    funext fun o => by cases o <;> rfl] at core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
  have c : CoreArithmeticNs812 (R + 1) 0 (fun o : Option (Fin s) => o.elim z w) some fun o => o.elim Q fun a => X none - X (some a) :=
    ⟨fun f p => IsAbelianHeightsLePred24 (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (ArtinGaloisNs678.submoduleAbsDef_2 _ _ _ _ p).1)),
      Option.rec (CoreArithmeticNs3798.mono witt_subspace_eq_lem_336 R.le_succ) fun a => (val_iff_lem_398 none (some a)).mono (by omega),
      Option.rec core_arithmetic_exists_lem_182 fun a => by simp [polynomial_rings_exists_lem_684], Option.rec matrix_linear_ne_zero_lem_334 fun a => by simp, fun _ => rfl⟩
  have := (OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796.artin_galois_le_lem_400 _ none).trans ((c.ht (le_trans b R.le_succ) (by simpa) (by simp; omega)).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((abs_le_lem_734 12 R).trans (PolynomialRingsNs274.mvpoly_poly_le_lem_174 b))) (add_nonneg (matrix_linear_exists_lem_1318 _) zero_le_one)))
  rw [OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796.absSumDef_22, div_le_iff₀ finrank_le_lem_6, OptimalSubvarieties.MatrixLinearNs1842.ht, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ finrank_le_lem_6.ne'] at this
  exact this

end PureShimuraBounds.Z.PolynomialRingsNs882
