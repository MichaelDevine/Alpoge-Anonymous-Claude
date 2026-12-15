import Proofs.MatrixLinear.PolynomialRingsNs804SumLe616

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.PolynomialRingsNs804
open MvPolynomial Finset PolynomialRingsNs274 Filter Topology
open MatrixLinearNs2372.CurveReduction (PolynomialRingsNs244 BinaryPolynomial MatrixLinearNs1854)
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2 IsAbsExistsPred170)
theorem mvpoly_poly_eq_lem_90 {σ A : Type} [CommRing A] [Algebra ℤ A] (w : σ → A) (z : A) (Q : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim z w) Q = (optionEquivLeft ℤ σ Q).eval₂ (aeval w : MvPolynomial σ ℤ →ₐ[ℤ] A) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C, aeval_C]; exact (aeval_C _ _).symm
  | add p q a b => rw [map_add, map_add, Polynomial.eval₂_add, a, b]
  | mul_X p i a => cases i <;> simp [a, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]
theorem hat {σ : Type} (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (MvPolynomial.map (algebraMap ℤ ℂ) P) = aeval x P := by
  rw [eval_map, aeval_def]
theorem shift {s : ℕ} {w : Fin s → ℂ} (h : AlgebraicIndependent ℚ w) (t : Fin s → ℤ) {ε : ℚ} (e : ε ≠ 0) :
    AlgebraicIndependent ℚ fun i => t i + ε * w i := by
  have := h.aeval_of_algebraicIndependent (f := fun i => C (t i : ℚ) + C ε * X i) (AlgebraicIndependent.of_aeval
    (x := fun i => (C ε⁻¹ * (X i - C (t i : ℚ)) : MvPolynomial (Fin s) ℚ)) (by
      convert algebraicIndependent_X (Fin s) ℚ using 2 with i
      rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, algebraMap_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ e, C_1, one_mul,
        add_sub_cancel]))
  simpa using this
theorem sum_ne_zero_of_abs_lem {s R : ℕ} {κ : Type} [Fintype κ] (n : Fintype.card κ ≤ R) (c : κ → MvPolynomial (Fin s) ℤ) (z : ∀ j, c j ≠ 0)
    (d : ∀ j, (c j).totalDegree ≤ R) (w : Fin s → ℂ) : ∃ (t : Fin s → ℤ) (ε : ℚ), ε ≠ 0 ∧ (∀ i, ‖t i + ε * w i‖ ≤ (R * R + 1 : ℕ)) ∧
      ∀ j, 2⁻¹ ≤ ‖aeval (fun i => t i + ε * w i) (c j)‖ := by
  obtain ⟨t, h⟩ := not_forall.1 (mt (eq_zero_of_eval_zero_at_prod_finset (∏ j, c j) (fun _ => Finset.Icc 0 ((R * R : ℕ) : ℤ)) fun i =>
    ((degreeOf_le_totalDegree _ i).trans ((totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ R fun j _ => d j).trans
      (Nat.mul_le_mul_right R n)))).trans_lt (by rw [Int.card_Icc]; omega)) (prod_ne_zero_iff.2 fun j _ => z j))
  obtain ⟨t1, t2⟩ := Classical.not_imp.1 h
  rw [map_prod] at t2
  have g : Tendsto (fun m : ℕ => fun i => (t i : ℂ) + 1 / (m + 1) * w i) atTop (𝓝 fun i => t i) := tendsto_pi_nhds.2 fun i => by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (w i)).const_add (t i : ℂ)
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := ((eventually_all.2 fun i => (tendsto_pi_nhds.1 g i).norm.eventually_le_const (u := ((R * R + 1 : ℕ) : ℝ)) (by
    have := mem_Icc.1 (t1 i)
    rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast this.1)]
    exact_mod_cast Int.lt_add_one_iff.2 this.2)).and (eventually_all.2 fun j =>
      (((continuous_eval (MvPolynomial.map (algebraMap ℤ ℂ) (c j))).tendsto _).comp g).norm.eventually_const_le (u := (2⁻¹ : ℝ)) (by
    rw [hat, show aeval (fun i => (t i : ℂ)) (c j) = ((eval t (c j) : ℤ) : ℂ) from aeval_algebraMap_apply ℂ t (c j), Complex.norm_intCast]
    exact lt_of_lt_of_le (by norm_num) (show (1 : ℝ) ≤ _ by exact_mod_cast Int.one_le_abs (prod_ne_zero_iff.1 t2 j (mem_univ j)))))).exists
  refine ⟨t, 1 / (m + 1), by positivity, by simpa using m1, fun j => ?_⟩
  have := log_sum_prod_exists_lem j
  rw [Function.comp_apply, hat] at this
  simpa using this
theorem polynomial_rings_le_of_mvpoly_poly_lem_26 {s : ℕ} {κ : Type} (I : Fin s → κ) (Q : κ → MvPolynomial (Option (Fin s)) ℤ) (z : ∀ j, Q j ≠ 0) {q p : Ideal (MvPolynomial κ ℂ)}
    [q.IsPrime] (l : q ≤ p) (m : ∀ j, MvPolynomial.map (algebraMap ℤ ℂ) (rename (fun o : Option (Fin s) => o.elim j I) (Q j)) ∈ q)
    (i : ∀ g, rename I g ∈ p → g = 0) :
    p ≤ q := fun f h => by_contra fun n => by
  let _ : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ q) := ((Ideal.Quotient.mk q).comp (rename I).toRingHom).toAlgebra
  have e : ∀ g, algebraMap (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ q) g = Ideal.Quotient.mk q (rename I g) := fun _ => rfl
  have a : ∀ f, IsAlgebraic (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk q f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => exact (rename_C I c ▸ e (C c)) ▸ isAlgebraic_algebraMap _
    | add p q a b => rw [map_add]; exact a.add b
    | mul_X p j a =>
      rw [map_mul]
      refine a.mul ⟨(optionEquivLeft ℤ _ (Q j)).map (MvPolynomial.map (algebraMap ℤ ℂ)), (Polynomial.map_ne_zero_iff
        (map_injective _ (algebraMap ℤ ℂ).injective_int)).2 ((map_ne_zero_iff _ (optionEquivLeft ℤ _).injective).2 (z j)), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← Ideal.Quotient.eq_zero_iff_mem.2 (m j)]
      refine ((congrArg (Polynomial.eval₂ · _ _) (ringHom_ext' (Subsingleton.elim _ _) fun b => by simp [e])).trans
        (mvpoly_poly_eq_lem_90 (fun b => Ideal.Quotient.mk q (X (I b))) _ _).symm).trans (RingHom.congr_fun (f := (aeval _ : _ →ₐ[ℤ] _).toRingHom)
          (g := (Ideal.Quotient.mk q).comp ((MvPolynomial.map _).comp (rename _).toRingHom)) (ringHom_ext' (Subsingleton.elim _ _) fun o => ?_) _)
      cases o <;> simp
  refine Ideal.under_ne_bot_of_algebraic_mem (I := p.map (Ideal.Quotient.mk q)) (mt Ideal.Quotient.eq_zero_iff_mem.1 n)
    (Ideal.mem_map_of_mem _ h) (a f) (eq_bot_iff.2 fun g t => i g ?_)
  rwa [Ideal.mem_comap, e, Ideal.mem_quotient_iff_mem l] at t
theorem matrix_linear_eq_lem_120 (a2 : IsAbsExistsPred170) {s : ℕ} {w : Fin s → ℂ} (h : AlgebraicIndependent ℚ w) (t : Fin s → ℤ) {ε : ℚ} (e : ε ≠ 0) :
    ∃ τ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbers, τ a = a) ∧ ∀ i, τ (w i) = t i + ε * w i :=
  (a2 AlgebraicNumbers ((Algebraic.countable ℚ ℂ).mono fun _ m => mem_algebraicClosure_iff.1 m).to_subtype).1 s _ _ h.algebraicClosure
    (shift h t e).algebraicClosure
theorem core_arithmetic_lt_lem_330 (a2 : IsAbsExistsPred170) (p1 : PolynomialRingsNs244) (p2 : BinaryPolynomial) : MvpolyPolyTotDegStruct32 := fun s κ _ η I R matrix_linear_mem_of_mvpoly_poly_lem_134 n pre => by
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using pre.2
  have matrix_linear_prop_lem_1956 : 65536 ≤ R := matrix_linear_mem_of_mvpoly_poly_lem_134
  have zmodDef_400 : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective I pre.1.injective.of_comp).trans n)
  have supp_coeff_eq_lem_16 : ∀ j i, ((optionEquivLeft ℤ _ (Q j)).coeff i).totalDegree ≤ R := fun j i =>
    (totalDegree_coeff_optionEquivLeft_le ℤ _ _ i).trans (p1 _ _ _ _ (witt_subspace_eq_lem_336 j)).1
  obtain ⟨t, ε, e, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := sum_ne_zero_of_abs_lem n (fun j => (optionEquivLeft ℤ _ (Q j)).leadingCoeff) (fun j => mt Polynomial.leadingCoeff_eq_zero.1
    ((map_ne_zero_iff _ (optionEquivLeft ℤ _).injective).2 fun z => matrix_linear_ne_zero_lem_334 j (by rw [z, map_zero, map_zero]))) (fun j => supp_coeff_eq_lem_16 j _) (η ∘ I)
  obtain ⟨τ, t1, t2⟩ := matrix_linear_eq_lem_120 a2 pre.1 t e
  refine ⟨τ, t1, fun j => ?_⟩
  have z := congrArg τ.toRingHom.toIntAlgHom (core_arithmetic_exists_lem_182 j)
  rw [comp_aeval_apply, map_zero, show (fun o : Option (Fin s) => τ.toRingHom.toIntAlgHom (o.elim (η j) (η ∘ I))) =
    fun o => o.elim (τ (η j)) fun i => t i + ε * (η ∘ I) i from funext fun o => by cases o; exacts [rfl, t2 _], mvpoly_poly_eq_lem_90,
    Polynomial.eval₂_eq_sum_range] at z
  have := matrix_linear_exists_of_poly_lem (v := NormedField.toAbsoluteValue ℂ) one_le_two (fun p q => (norm_add_le p q).trans (by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))) (R := R) ((natDegree_optionEquivLeft ℤ _).trans_le
      ((degreeOf_le_totalDegree _ _).trans (p1 _ _ _ _ (witt_subspace_eq_lem_336 j)).1)) z fun i => p2 _ _ R (2 ^ R) (supp_coeff_eq_lem_16 j i) (fun μ => by
        rw [optionEquivLeft_coeff_coeff]; exact (p1 _ _ _ _ (witt_subspace_eq_lem_336 j)).2 _) _ _ (by exact_mod_cast Nat.le_add_left 1 _) mvpoly_poly_eq_lem_1986
  rw [map_mul, Fintype.card_fin] at this
  have k := (mul_le_mul_of_nonneg_right (polynomial_rings_eq_lem_4406 j) (norm_nonneg (τ (η j)))).trans this
  have u : ∀ {a}, a ≤ tensorPower R → a ≤ tensorPower (tensorPower R) := fun h => h.trans (matrix_linear_exists_lem_1464 _)
  have : 2 ^ (R + 1) * (R + 1) ^ s * (2 ^ R * (R * R + 1) ^ R) ≤ A 1 R := (tensor_liouville_le_lem_8 (tensor_liouville_le_lem_8 (u (artin_galois_le_of_nat_deg_lem (by omega) (by omega)))
    (u (artin_galois_le_of_nat_deg_lem (by omega) (by omega)))) (tensor_liouville_le_lem_8 (u (artin_galois_le_of_nat_deg_lem (by omega) (by omega))) (artin_galois_le_of_nat_deg_lem (by nlinarith [sqrt_norm_sum_le_lem R])
      ((matrix_linear_exists_lem_1464 R).trans (by omega))))).trans (mvpoly_poly_le_lem_174 (k := 4) matrix_linear_mem_of_mvpoly_poly_lem_134)
  refine le_trans ?_ (Nat.cast_le.2 this)
  push_cast at k ⊢
  rw [pow_succ]
  linarith
theorem polynomial_rings_le_lem_306 (polyIdealPrimeDef : PureShimuraBounds.K.CardStruct106) (f1 : MatrixLinearNs2372.F.PolynomialRingsNs244) (a2 : IsAbsExistsPred170) (p1 : PolynomialRingsNs244) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) : IsIdealAbsMemPred := fun s κ _ η I R matrix_linear_mem_of_mvpoly_poly_lem_134 n pre => by
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using pre.2
  have matrix_linear_prop_lem_1956 : 65536 ≤ R := matrix_linear_mem_of_mvpoly_poly_lem_134
  have l1 : A 1 R ≤ A 2 R := (lt_ack_right 6 _).le
  have convexMeasureDef_642 : R ≤ A 2 R := (mvpoly_poly_le_lem_174 (k := 0) matrix_linear_mem_of_mvpoly_poly_lem_134).trans l1
  have pr := (f1 κ AlgebraicNumbers η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  let G : MvPolynomial (Option (Fin s)) ℤ → κ → MvPolynomial κ ℂ := fun P j =>
    MvPolynomial.map (algebraMap ℤ ℂ) (rename (fun o : Option (Fin s) => o.elim j I) P)
  have h_le_hyp_10430 : ∀ P j (x : κ → ℂ), eval x (G P j) = aeval (fun o : Option (Fin s) => o.elim (x j) (x ∘ I)) P := fun P j x =>
    (hat x _).trans ((aeval_rename _ _ _).trans (congrArg (aeval · P) (funext fun o => by cases o <;> rfl)))
  have cG : ∀ P j, G P j = MvPolynomial.map (algebraMap ℤ ℂ) (rename (fun o : Option (Fin s) => o.elim j I) P) := fun _ _ => rfl
  have V : ∀ τ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbers, τ a = a) → ∀ P ∈ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η, eval (τ ∘ η) P = 0 := fun τ h =>
    (Ideal.span_le (I := RingHom.ker (eval (τ ∘ η)))).2 fun P m => show eval (τ ∘ η) P = 0 by
      simpa [eval_eq', h _ (m.1 _)] using congrArg τ m.2
  have := (polyIdealPrimeDef Unit κ (A 2 R) (fun x => ∀ j, eval x.2 (G (Q j) j) = 0 ∧ eval x.2 (G (pderiv none (Q j)) j) ≠ 0) () (matrix_linear_prop_lem_1956.trans convexMeasureDef_642)
    (Nat.zero_le _) (n.trans convexMeasureDef_642) fun _ x _ y h a j => ?_).2 (IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η) (.inr ⟨⟨pr, fun f m => ?_⟩, fun q m l => ?_⟩)
  · exact this.2 fun j => j.elim
  · have k : ∀ P, MatrixLinearNs466 (R + R) P → (eval x.2 (G P j) = 0 ↔ eval y.2 (G P j) = 0) := fun P b => by
      have c := p1 _ _ _ _ (b.core_arithmetic_eq_lem_22754 fun o => (.inr (o.elim j I, ()) : MatrixLinearNs44.ι ℂ (Unit × (κ → ℂ))))
      have w : tensorPower (R + R) ≤ A 2 R := (submodule_abs_le_lem_32 (show R + R ≤ tensorPower R by nlinarith [sqrt_norm_sum_le_lem R])).trans ((mvpoly_poly_le_lem_174 (k := 2) matrix_linear_mem_of_mvpoly_poly_lem_134).trans l1)
      have := h (MvPolynomial.map (algebraMap ℤ ℂ) _) 0 (polynomial_rings_eq_lem_1320 ⟨(Finset.sup_mono (support_map_subset _ _)).trans (c.1.trans (matrix_linear_exists_lem_1464 _)),
        fun μ => by
          rw [coeff_map, eq_intCast]
          exact polynomial_rings_le_lem_1476 (polynomial_rings_le_of_abs_lem_8 (R := 2 ^ (R + R)) (by exact_mod_cast c.2 μ) Nat.one_le_two_pow) (artin_galois_le_of_nat_deg_lem (by omega) (by omega))⟩ w)
        ⟨by simp, fun _ => polynomial_rings_le_lem_102 (by omega)⟩
      simp only [artinGaloisDef_1422, ev, hat, aeval_rename, map_zero] at this
      rw [cG, hat, hat, aeval_rename, aeval_rename]
      exact this
    exact ⟨(k _ (MatrixLinearNs466.up (witt_subspace_eq_lem_336 j) (by omega) (by omega))).1 (a j).1, mt (k _ (MatrixLinearNs466.deriv_sum_eq_of_coeff_lem core_arithmetic_ne_zero_lem_70 (witt_subspace_eq_lem_336 j) none)).2 (a j).2⟩
  · refine (pr.mem_or_mem (y := ∏ j, G (pderiv none (Q j)) j) (pr.isRadical ((vanishingIdeal_zeroLocus_eq_radical (K := ℂ) _).le
      fun x u => ?_))).resolve_right fun u => ?_
    · rw [map_mul, map_prod, mul_eq_zero, or_iff_not_imp_right]
      exact fun z => m x fun j => ⟨u _ (Ideal.subset_span ⟨fun μ => by rw [cG, coeff_map, eq_intCast]; exact intCast_mem AlgebraicNumbers _,
        (h_le_hyp_10430 _ _ _).trans (core_arithmetic_exists_lem_182 j)⟩), prod_ne_zero_iff.1 z j (mem_univ j)⟩
    · have := V (.refl ℂ) (fun _ _ => rfl) _ u
      rw [map_prod] at this
      exact prod_ne_zero_iff.2 (fun j _ => (h_le_hyp_10430 _ j η).trans_ne (matrix_linear_ne_zero_lem_334 j)) this
  · have := m.1
    refine polynomial_rings_le_of_mvpoly_poly_lem_26 I Q (fun j z => matrix_linear_ne_zero_lem_334 j (by rw [z, map_zero, map_zero])) l (fun j => m.2 fun x u => (u j).1) fun g u =>
      funext_set (fun i => Set.range fun t : ℤ => (t : ℂ) + (1 : ℚ) * (η ∘ I) i) (fun i => Set.infinite_range_of_injective
        fun a b e => Int.cast_injective (add_right_cancel e)) fun x b => ?_
    choose t ht using fun i => b i trivial
    obtain ⟨τ, t1, t2⟩ := matrix_linear_eq_lem_120 a2 pre.1 t one_ne_zero
    have := V τ t1 _ u
    rwa [eval_rename, show (τ ∘ η) ∘ I = x from funext fun i => (t2 i).trans (ht i), ← map_zero (eval x)] at this
end PureShimuraBounds.Z.PolynomialRingsNs804
