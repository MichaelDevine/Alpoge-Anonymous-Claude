import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, aeval_X, hP, Function.comp_apply]

theorem witt_subspace_eq_lem_1560 (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i * ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem sum_mem_lem_1172 {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem coeff_eq_zero_of_witt_prime_lem {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem witt_subspace_prop_of_prime_lem_34 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    absDef_464 (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) = threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl l) := rfl

theorem witt_subspace_prop_of_prime_lem_40 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    absDef_464 (ι := ι) (φ := φ) (s := s) p K n coreArithmeticDef_1746 = 1 + IsWittLtPred4 p K n := rfl

theorem witt_subspace_prop_of_prime_lem_82 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    absDef_464 (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem witt_subspace_eq_of_mvpoly_poly_lem_170 {R : Type*} [CommRing R] (w : ι → ℕ) (U : MvPolynomial ι ℤ) (pt : PolynomialRingsStruct44 ι φ s → R)
    (b : ℕ → R) (hb : ∀ k, b k * pt coreArithmeticDef_1746 ^ k = 1) :
    aeval (fun l => pt (Sum.inl l) * b (w l)) U = b (mvpolyPolySuppDef_14 w U) * aeval pt (hom (s := s) w (mvpolyPolySuppDef_14 w U) U) := by
  classical
  have h1 : pt coreArithmeticDef_1746 * b 1 = 1 := by rw [mul_comm, ← pow_one (pt coreArithmeticDef_1746), hb]
  have hu : IsUnit (pt coreArithmeticDef_1746) := ⟨⟨pt coreArithmeticDef_1746, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ mvpolyPolySuppDef_14 w U := Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hm : ∀ i, b (w i) ^ (a i) * pt coreArithmeticDef_1746 ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt coreArithmeticDef_1746 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b (mvpolyPolySuppDef_14 w U) * pt coreArithmeticDef_1746 ^ (mvpolyPolySuppDef_14 w U - Finsupp.weight w a) * pt coreArithmeticDef_1746 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b (mvpolyPolySuppDef_14 w U) * pt coreArithmeticDef_1746 ^ (mvpolyPolySuppDef_14 w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X, aeval_monomial,
    aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem witt_subspace_prop_lem_218 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    polynomial_rings_eq_of_mvpoly_poly_lem_1040 (ι := ι) (φ := φ) (s := s) K n hn (X (absDef_12 n hn)) = 1 := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1040]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem witt_subspace_eq_lem_3512 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n))
    (core_arithmetic_eq_lem_15176 : v ≠ absDef_12 n hn) : polynomial_rings_eq_of_mvpoly_poly_lem_1040 K n hn (X v) = X v := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1040]
  refine (aeval_X _ _).trans ?_
  exact if_neg core_arithmetic_eq_lem_15176

theorem witt_subspace_prop_of_prime_lem_18 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [IsWittLtPred4]

theorem witt_prop_of_prime_lem_18 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (IsCoreArithmeticLePred110 : ℕ) :
    WittVector.truncate n (wittSumDef_2 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n IsCoreArithmeticLePred110) *
      WittVector.truncate n (1 + IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n) ^ IsCoreArithmeticLePred110 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1)) with h_step_hyp_57466
  have hN : N ^ (m + 1) = 0 := by
    rw [h_step_hyp_57466, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeff_eq_zero_of_witt_prime_lem _ (witt_subspace_prop_of_prime_lem_18 p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ IsCoreArithmeticLePred110, WittVector.truncate (m + 1) (wittSumDef_2 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) IsCoreArithmeticLePred110) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((IsCoreArithmeticLePred110 + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro IsCoreArithmeticLePred110
    simp only [wittSumDef_2, map_sum, map_mul, map_intCast, map_pow, h_step_hyp_57466]
  rw [map_add, map_one, ← h_step_hyp_57466]
  induction IsCoreArithmeticLePred110 with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ IsCoreArithmeticLePred110 ih =>
    rw [hB] at ih ⊢
    have step := sum_mem_lem_1172 N m hN (fun i => (-1 : ℤ) ^ i * ((IsCoreArithmeticLePred110 + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((IsCoreArithmeticLePred110 + i - 1).choose i : ℤ)) (by simp) (fun i => witt_subspace_eq_lem_1560 IsCoreArithmeticLePred110 i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ IsCoreArithmeticLePred110), ← mul_assoc, step, ih]

end

theorem witt_coeff_eq_lem_54 : WittMvpolyPolyStruct10 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ i j hj
  constructor
  · have matrix_linear_mem_lem_1702 : ∀ x y : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι φ s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply matrix_linear_mem_lem_1702
    have h_eq_hyp_9734 : ∀ l : ι, WittVector.truncate n (WittVector.map (wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom
        (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l)) =
        WittVector.truncate n (absDef_464 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl l)) *
          WittVector.truncate n (wittSumDef_2 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n (ackermannBound n k τ l)) := by
      intro l
      rw [← map_mul, witt_subspace_prop_of_prime_lem_34]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [threeSiteGhzOrWittVar, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, wittSubspaceDef_96, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom
          (mvpolyPolyMvpolyDef_216 p n ρ i))
        = aeval (fun l => WittVector.truncate n (absDef_464 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl l)) *
            WittVector.truncate n (wittSumDef_2 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n (ackermannBound n k τ l))) (ρ i) := by
          rw [show mvpolyPolyMvpolyDef_216 p n ρ i = aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i) from rfl,
            polynomial_rings_eq_of_mvpoly_poly_lem_142, polynomial_rings_eq_of_mvpoly_poly_lem_142]
          simp only [Function.comp_def, h_eq_hyp_9734]
      _ = WittVector.truncate n (wittSumDef_2 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i))) *
            aeval (⇑(WittVector.truncate n) ∘ absDef_464 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n)
              (hom (s := s) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i)) (ρ i)) :=
          witt_subspace_eq_of_mvpoly_poly_lem_170 (ackermannBound n k τ) (ρ i) (⇑(WittVector.truncate n) ∘ absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) n)
            (fun IsCoreArithmeticLePred110 => WittVector.truncate n (wittSumDef_2 p (MatrixLinearNs370.AlgClosureLoc6 p) n IsCoreArithmeticLePred110))
            (fun IsCoreArithmeticLePred110 => by
              simp only [Function.comp_apply, witt_subspace_prop_of_prime_lem_40]
              exact witt_prop_of_prime_lem_18 p n hn IsCoreArithmeticLePred110)
      _ = _ := by rw [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_142]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι φ s => n))).coeff m = 0 := by
      intro m h
      first
        | exact WittVector.one_coeff_eq_of_pos m h
        | exact WittVector.one_coeff_eq_of_pos p _ m h
        | exact WittVector.one_coeff_eq_of_pos _ _ m h
    have hd : ∀ m, (1 : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι φ s => n))).coeff m = 0 ∨
        (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (witt_subspace_prop_of_prime_lem_18 p _ n)
      · exact Or.inl (h1 m h)
    have mvpoly_poly_coeff_eq_lem_106 : ∀ l : PolynomialRingsStruct44 ι φ s, WittVector.map (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) n hn).toRingHom
        (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) l) = absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [witt_subspace_prop_of_prime_lem_34]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact witt_subspace_eq_lem_3512 _ n hn _ (fun h => by
            have := congrArg (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) => v.1.1) h
            simp [coreArithmeticDef_1746, absDef_12] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + IsWittLtPred4 p (MatrixLinearNs370.AlgClosureLoc6 p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [threeSiteGhzOrWittVar, IsWittLtPred4, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact witt_subspace_prop_lem_218 _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact witt_subspace_eq_lem_3512 _ n hn _ (fun h => by
              have := congrArg (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) => v.1.2) h
              simp [absDef_12] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [witt_subspace_prop_of_prime_lem_82]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact witt_subspace_eq_lem_3512 _ n hn _ (fun h => by
            have := congrArg (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) => v.1.1) h
            simp [coreArithmeticDef_1746, absDef_12] at this)
        · rw [dif_neg hm, map_zero]
    have hr : mvpolyPolyDef_494 (s := s) p n k τ ρ u (Sum.inl i) = aeval (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p))
        (hom (s := s) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i)) (ρ i)) := rfl
    have hc : polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) n hn ((aeval (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p))
        (hom (s := s) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i)) (ρ i))).coeff j) =
        (WittVector.map (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) n hn).toRingHom (aeval (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p))
          (hom (s := s) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i)) (ρ i)))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hr, hc, polynomial_rings_eq_of_mvpoly_poly_lem_142]
    simp only [Function.comp_def, mvpoly_poly_coeff_eq_lem_106]

end Arithmetic2.E.WittSubspaceNs908
