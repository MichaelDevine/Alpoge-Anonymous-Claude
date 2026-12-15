import Proofs.ArtinGalois.CoreArithmeticNs3718PolynomialRingsNs852
import Proofs.PolynomialRings.PolynomialRingsNs758MvpolyPolyCard
import Proofs.PolynomialRings.HPolynomialRingsNs988
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.PolynomialRings.PolynomialRingsNs1080MvpolyPolyLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3718.MatrixLinearNs1050
open PureShimura MvPolynomial TensorLiouvilleNs194 PureShimuraBounds.MatrixLinearNs1644 PureShimuraBounds.K ArtinGaloisNs2270
variable {σ τ : Type} [Fintype σ] [Fintype τ] {N : ℕ}

theorem prime_exists_of_ideal_lem_2 (b : ContainsSpecialLinear N) (c : Fintype.card τ ≤ N) (c' : Fintype.card σ ≤ N) {P : σ → MvPolynomial τ ℂ} (p : ∀ i, PolynomialRingsNs8 N (P i))
    {H : MvPolynomial σ ℂ} (h : PolynomialRingsNs8 N H) : ∃ Q, PolynomialRingsNs8 (A 1 N) Q ∧ ∀ x, eval x Q = eval (MatrixLinearNs98 P x) H := by
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (CoreArithmeticNs186.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ _ _ N b ((Q.H.ideal_prime_card_le_lem _).trans_le c) ((Q.H.ideal_prime_card_le_lem _).trans_le c')).2.2.2.2.1 _ _ _ (AbelianHeightsNs516.PolynomialRingsNs758.mvpoly_poly_card_le_lem_56 p)
    (AbelianHeightsNs516.PolynomialRingsNs758.mvpoly_poly_card_le_lem_56 (a := fun _ : Unit => H) fun _ => h) ((), ())
  exact ⟨rename (Prod.fst : τ × Unit → τ) Q, PolynomialRingsNs274.artin_galois_prop_of_mvpoly_poly_lem_46 (fun _ _ e => Prod.ext e rfl) witt_subspace_eq_lem_336, fun x =>
    (eval_rename (Prod.fst : τ × Unit → τ) x Q).trans (core_arithmetic_exists_lem_182 x).symm⟩
theorem mvpoly_poly_det_exists_lem_2 (p v : σ → ℂ) (g : MvPolynomial σ ℂ) : HasDerivAt (fun t : ℂ => eval (p + t • v) g) (∑ i, eval p (pderiv i g) * v i) 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add f g a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X f j a =>
    convert a.fun_mul (((hasDerivAt_id' (0 : ℂ)).mul_const (v j)).const_add (p j)) using 1
    · simp
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, zero_smul, add_zero, zero_mul,
      one_mul, Finset.sum_mul]
    rw [add_comm, Finset.sum_eq_single j (f := fun i => eval p f * eval p (pderiv i (X j)) * v i) (fun i _ n => by simp [pderiv_X_of_ne n.symm])
      (by simp), pderiv_X_self, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by ring)

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem artin_galois_eq_lem_6500 : IsArtinGaloisExistsPred38 := by
  rintro B ι κ _ _ Y Z Θ b abs_lt_lem_418 c d core_arithmetic_iff_lem_206 _ ⟨y₀, u₀, s₀, s0, rfl⟩
  classical
  have c' : Fintype.card (κ ⊕ ι) ≤ b := Fintype.card_sum.trans_le (by omega)
  have I := by
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 abs_lt_lem_418) (Fintype.card κ) 0 := ⟨le_add_self.trans c⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 abs_lt_lem_418) (Fintype.card ι) 0 := ⟨le_self_add.trans c⟩
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 abs_lt_lem_418) d).comp
    exact ((CoreArithmeticNs186.polyIdealPrimeDef Unit (κ ⊕ ι) (A 1 b) (fun p => ∃ z : ι → ℂ, IsPolynomialRingsExistsPred280 Y Θ Z (fun k => p.2 (.inl k), z) ∧ ∑ i, p.2 (.inr i) * z i = 0) () (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418)
      (Nat.zero_le _) (IsIdealAbsExistsPred c') (polynomial_rings_prop_of_abs_lem_6 abs_lt_lem_418)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  rw [core_arithmetic_le_lem_2860] at I
  generalize hT : {x : κ ⊕ ι → ℂ | _} = T at I
  have matrix_linear_ne_zero_lem_350 : ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → ∀ w : ι → ℂ, ∑ i, w i * Z y i = 0 → Sum.elim (s • Θ y) w ∈ T := fun y u s z w e =>
    hT.le ⟨Z y, ⟨y, u, s, 1, z, one_ne_zero, Prod.ext rfl (one_smul _ _).symm⟩, e⟩
  obtain ⟨-, t, e, P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_iff_lem_206 y₀ u₀
  have m₀ := matrix_linear_ne_zero_lem_350 y₀ u₀ s₀ s0 0 (by simp)
  obtain ⟨g, ⟨g1, g2⟩, coreArithmeticDef_2204⟩ : ∃ g ∈ {f ∈ vanishingIdeal ℂ T | PolynomialRingsNs8 (A (9 + 1) b) f}, eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) g) ≠ 0 := by
    by_contra! k
    have f : rename .inl (P t) * ∑ i, rename .inl (P i) * X (.inr i) ∈ vanishingIdeal ℂ T := by
      rw [← hT]
      rintro x ⟨_, ⟨y, u, s, s', -, s1, q⟩, w⟩
      obtain ⟨witt_subspace_eq_lem_336, rfl⟩ := Prod.mk.inj q
      have r : ∀ i, eval x (rename .inl (P i)) = s ^ e * eval (Θ y) (P i) := fun i =>
        (eval_rename _ _ _).trans ((congrArg (eval · _) witt_subspace_eq_lem_336).trans (OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (p1 i) s _))
      change eval x _ = 0
      simp only [map_mul, map_sum, r, eval_X]
      by_cases z : eval (Θ y) (P t) = 0
      · rw [z, mul_zero, zero_mul]
      refine mul_eq_zero_of_right _ (mul_left_cancel₀ (mul_ne_zero s1 ((core_arithmetic_ne_zero_lem_70 y u).2 z)) ?_)
      rw [mul_zero, Finset.mul_sum, ← mul_zero (s ^ e * eval (Θ y) (P t)), ← w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.smul_apply, smul_eq_mul]; linear_combination -(s' * s ^ e * x (.inr i)) * (core_arithmetic_ne_zero_lem_70 y u).1 i
    rw [I] at f
    have := (Submodule.span_induction (p := fun f _ => eval (Sum.elim (s₀ • Θ y₀) 0) f = 0 ∧
      eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) f) = 0) (fun f m => ⟨m.1 _ m₀, k f m⟩) (by simp)
      (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a]) f).2
    have r : eval (Sum.elim (s₀ • Θ y₀) (0 : ι → ℂ)) (rename .inl (P t)) ≠ 0 :=
      ((eval_rename Sum.inl (Sum.elim (s₀ • Θ y₀) 0) _).trans (OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (p1 t) s₀ _)).trans_ne (mul_ne_zero (pow_ne_zero _ s0) p2)
    simp [Pi.single_apply, apply_ite, r] at this
  have mvpoly_poly_eq_lem_1986 := matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 11) abs_lt_lem_418
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun i => prime_exists_of_ideal_lem_2 mvpoly_poly_eq_lem_1986 (IsIdealAbsExistsPred (le_add_self.trans c)) (IsIdealAbsExistsPred c') (P := Sum.elim X 0) (H := pderiv (.inr i) g)
    (Sum.rec (PolynomialRingsNs274.mvpoly_poly_eq_lem_2430 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))) fun _ => ⟨Nat.zero_le _, fun _ => PolynomialRingsNs274.polynomial_rings_le_lem_102 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))⟩)
    (mvpoly_poly_inj_le_lem (PolynomialRingsNs1080.deriv_supp_mem_of_mvpoly_poly_lem_2 g2 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) _) ((PolynomialRingsNs274.mvpoly_poly_le_lem_174 (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418)).trans core_arithmetic_le_lem_2860.le))
  have matrix_linear_ne_zero_lem_334 : ∀ x i, MatrixLinearNs98 Q x i = eval (Sum.elim x 0) (pderiv (.inr i) g) := fun x i =>
    (core_arithmetic_exists_lem_182 i x).trans (congrArg (eval · _) (funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
  refine ⟨Q, fun i => mvpoly_poly_inj_le_lem (witt_subspace_eq_lem_336 i) (core_arithmetic_le_lem_2860.le.trans (core_arithmetic_le_lem_5182 (by decide))), fun z => coreArithmeticDef_2204 ((matrix_linear_ne_zero_lem_334 _ t).symm.trans (congrFun z t)), fun y u s z => ?_⟩
  obtain ⟨-, t', _, _, -, o, o'⟩ := core_arithmetic_iff_lem_206 y u
  have n := (o' y u).2 o
  refine ⟨MatrixLinearNs98 Q (s • Θ y) t' / Z y t', funext fun i => ?_⟩
  have := (mvpoly_poly_det_exists_lem_2 (Sum.elim (s • Θ y) 0) (Sum.elim 0 (Pi.single i (Z y t') - Pi.single t' (Z y i))) g).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun a => Eq.trans
      (congrArg (eval · g) (funext (Sum.rec (fun _ => by simp) fun _ => by simp)))
      (g1 _ (matrix_linear_ne_zero_lem_350 y u s z (a • (Pi.single i (Z y t') - Pi.single t' (Z y i))) (by simp [mul_sub, sub_mul, Pi.single_apply]; ring)))))
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, matrix_linear_ne_zero_lem_334, matrix_linear_ne_zero_lem_334]
  simpa [mul_sub, Pi.single_apply, sub_eq_zero] using this
end PureShimuraBounds.CoreArithmeticNs3718.MatrixLinearNs1050
