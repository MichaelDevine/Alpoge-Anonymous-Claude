import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs274
open MvPolynomial

theorem matrix_linear_le_lem_576 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem mono_eq_lem_126 {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R :=
  Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem core_arithmetic_le_lem_2860 (k l R : ℕ) : A k (A l R) = A (k + l) R := (Function.iterate_add_apply _ k l R).symm
theorem artin_galois_prop_of_mvpoly_poly_lem_46 {K σ τ : Type} [CommRing K] {R : ℕ} {P : MvPolynomial σ K} {f : σ → τ} (i : Function.Injective f) (h : PolynomialRingsNs8 R P) :
    PolynomialRingsNs8 R (rename f P) := ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
  by_cases c : ∃ u : σ →₀ ℕ, u.mapDomain f = m
  · obtain ⟨u, rfl⟩ := c
    rw [coeff_rename_mapDomain f i]; exact h.2 u
  · rw [coeff_rename_eq_zero f P m fun u e => (c ⟨u, e⟩).elim]; exact polynomial_rings_le_lem_102 (abs_le_lem_52 (h.2 0))⟩
theorem matrix_linear_prop_lem_2128 {K α β : Type} [Field K] [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] {T : CoreArithmeticNs1748 K} {R : ℕ} {w w' : T.W} {a a' : α × β}
    (h : Eqv T R w a w' a') : Eqv T R w a.2 w' a'.2 := fun P Q p q => by
  have e : ∀ (a : α × β) (P : MvPolynomial (MatrixLinearNs44.ι K β) K), ev a.2 P = ev (K := K) a (rename Sum.inr P) := fun a P =>
    (eval_rename (Sum.inr : MatrixLinearNs44.ι K β → MatrixLinearNs44.ι K α ⊕ MatrixLinearNs44.ι K β) (MatrixLinearNs44.e (K := K) a) P).symm
  rw [e, e, e a', e a']
  exact h _ _ (artin_galois_prop_of_mvpoly_poly_lem_46 Sum.inr_injective p) (artin_galois_prop_of_mvpoly_poly_lem_46 Sum.inr_injective q)
theorem matrix_linear_eq_lem_11728 {σ : Type} [Fintype σ] {R : ℕ} {w w' : artinGaloisDef_1422.W} {a a' : σ → ℂ} (h : Eqv artinGaloisDef_1422 R w a w' a') {c : ℂ} (k : PolynomialRingsNs410 R c) {i : σ}
    (e : a i = c) : a' i = c :=
  ((eval_X (f := MatrixLinearNs44.e (K := ℂ) a') (i, ())).symm.trans ((h (X (i, ())) (C c) (mvpoly_poly_eq_lem_2430 (abs_le_lem_52 k) _) (mvpoly_poly_le_lem_318 k)).1
    (((eval_X (f := MatrixLinearNs44.e (K := ℂ) a) (i, ())).trans e).trans (eval_C c).symm))).trans (eval_C c)

theorem matrix_det_exists_of_lin_indep_lem_2 (cont_eq_lem_72 : K.IsPolynomialRingsEqPred660) (IsMvpolyPolyCoeffNeZeroPred : K.IsPolynomialRingsEqPred330) : K.SubmoduleCardAbsStruct6 := fun σ _ R U b n d => by
  classical
  have r1 : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have n0 : ∀ R, diff_deriv_eq_lem ℂ Unit ≤ R := fun R => (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  have n1 : diff_deriv_eq_lem ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun x m => m.1)
  generalize e : (Finset.univ.filter fun j => x j ≠ 0) = s
  induction s using Finset.strongInduction generalizing x with | _ s ih
  by_cases z : x = 0
  · exact z ▸ zero_mem _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩, IsWittSubspaceLtPred50⟩ := (cont_eq_lem_72 Unit (σ → ℂ) R b (n0 R) n1 (fun _ p => p.2 ∈ U ∧ p.2 i = 1 ∧ ∀ j, x j = 0 → p.2 j = 0)
    (fun w a w' a' q h => ⟨d w _ w' _ (matrix_linear_prop_lem_2128 q) h.1,
      matrix_linear_eq_lem_11728 (matrix_linear_prop_lem_2128 q) (by simpa using polynomial_rings_le_of_abs_lem_8 (K := ℂ) (c := 1) (by simpa using r1) r1) h.2.1,
      fun j k => matrix_linear_eq_lem_11728 (matrix_linear_prop_lem_2128 q) (polynomial_rings_le_lem_102 r1) (h.2.2 j k)⟩) () () ((x i)⁻¹ • x)
    ⟨U.smul_mem _ m, inv_mul_cancel₀ hi, fun j k => mul_eq_zero_of_right _ k⟩).1
  have y2 : y i = 1 := y2
  have h_val_hyp_172 : ∀ j, x j = 0 → y j = 0 := h_val_hyp_172
  have h_eventually_hyp_96 : IsArtinGaloisEqPred1018 ℂ (A 5 R) y := fun j => polynomial_rings_le_lem_1476 (IsMvpolyPolyCoeffNeZeroPred.1 Unit (σ → ℂ) (A 2 R) (le_trans b (matrix_linear_le_lem_576 2 R)) (n0 _) (n1.trans (matrix_linear_le_lem_576 2 R)) () y
    (fun j => Empty.elim j) IsWittSubspaceLtPred50 j) ((core_arithmetic_le_lem_2860 1 2 R).trans_le (mono_eq_lem_126 (by omega) R))
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ ?_ _ (sub_mem m (U.smul_mem _ core_arithmetic_le_lem_1694)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨core_arithmetic_le_lem_1694, h_eventually_hyp_96⟩))
  subst e
  refine (Finset.ssubset_iff_of_subset fun j k => ?_).2 ⟨i, by simpa using hi, by simp [y2]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at k ⊢
  exact fun c => k (by simp [c, h_val_hyp_172 j c])

end PureShimuraBounds.PolynomialRingsNs274
