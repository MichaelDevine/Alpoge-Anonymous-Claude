import Proofs.WittSubspace.PolynomialRingsNs340SuppLePred2

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]
  {n : ℕ} (k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (x : σ → A) (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P :=
  comp_aeval_apply x g.toIntAlgHom P

private theorem witt_subspace_eq_lem_1650 (m i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((m + 1 + (i + 1) - 1).choose (i + 1) : ℤ) +
        (-1) ^ i * ((m + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((m + (i + 1) - 1).choose (i + 1) : ℤ) := by
  rw [show m + 1 + (i + 1) - 1 = m + i + 1 by omega, show m + 1 + i - 1 = m + i by omega,
    show m + (i + 1) - 1 = m + i by omega, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

private theorem sum_mem_lem_1172 {R : Type*} [CommRing R] (x : R) (d : ℕ)
    (hx : x ^ (d + 1) = 0) (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (d + 1), (b i : R) * x ^ i := by
  have e : (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range d, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem coeff_eq_zero_of_witt_prime_lem {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have e : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, WittVector.eq_iterate_verschiebung ih, e, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_88 (K : Type) [CommRing K] :
    (IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [IsWittLtPred2]

private theorem witt_prop_lem_28 (hn : 0 < n) (m : ℕ) :
    WittVector.truncate n (wittSumDef (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n m) *
      WittVector.truncate n (1 + IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n) ^ m =
        1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (d + 1)
    (IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) (d + 1)) with hN
  have val_fld_4070 : N ^ (d + 1) = 0 := by
    rw [hN, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeff_eq_zero_of_witt_prime_lem _ (witt_subspace_prop_lem_88 _) (d + 1) i i.isLt]
    simp
  have hB : ∀ m, WittVector.truncate (d + 1)
      (wittSumDef (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) (d + 1) m) =
      ∑ i ∈ Finset.range (d + 1),
        (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : TruncatedWittVector p (d + 1) _) *
          N ^ i := by
    intro m
    rw [wittSumDef, map_sum]
    simp only [map_mul, map_intCast, map_pow, hN]
  rw [map_add, map_one, ← hN]
  induction m with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ m ih =>
    rw [hB] at ih ⊢
    have step := sum_mem_lem_1172 N d val_fld_4070
      (fun i => (-1 : ℤ) ^ i * ((m + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ)) (by simp) (witt_subspace_eq_lem_1650 m)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ m), ← mul_assoc, step, ih]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_120 {R : Type*} [CommRing R] (w : ι → ℕ)
    (U : MvPolynomial ι ℤ) (x : PolynomialRingsStruct210 ι φ s → R) (b : ℕ → R)
    (hb : ∀ m, b m * x polynomialRingsDef_282 ^ m = 1) :
    aeval (fun l => x (Sum.inl l) * b (w l)) U =
      b (mvpolyPolySuppDef_94 w U) * aeval x (mvpolyPolyDef_10 (s := s) w (mvpolyPolySuppDef_94 w U) U) := by
  classical
  have h1 : x polynomialRingsDef_282 * b 1 = 1 := by rw [mul_comm, ← pow_one (x polynomialRingsDef_282), hb]
  have hu : IsUnit (x polynomialRingsDef_282) := IsUnit.of_mul_eq_one _ h1
  conv_lhs => rw [U.as_sum]
  rw [mvpolyPolyDef_10, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ mvpolyPolySuppDef_94 w U :=
    Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hL : (a.prod fun i e => b (w i) ^ e) * x polynomialRingsDef_282 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hR : b (mvpolyPolySuppDef_94 w U) * x polynomialRingsDef_282 ^ (mvpolyPolySuppDef_94 w U - Finsupp.weight w a) *
      x polynomialRingsDef_282 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i e => b (w i) ^ e) =
      b (mvpolyPolySuppDef_94 w U) * x polynomialRingsDef_282 ^ (mvpolyPolySuppDef_94 w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X,
    aeval_monomial, aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

private theorem witt_subspace_prop_lem_994 (K : Type) [Field K] (hn : 0 < n) :
    mvpolyPolyDef_462 (ι := ι) (φ := φ) (s := s) K n hn (X (wittSubspaceDef_796 n hn)) = 1 := by
  rw [mvpolyPolyDef_462, aeval_X, ite_eq_left rfl]

private theorem witt_subspace_eq_lem_1240 (K : Type) [Field K] (hn : 0 < n)
    {v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n)} (core_arithmetic_eq_lem_15176 : v ≠ wittSubspaceDef_796 n hn) :
    mvpolyPolyDef_462 K n hn (X v) = X v := by
  rw [mvpolyPolyDef_462, aeval_X, ite_eq_right core_arithmetic_eq_lem_15176]

private theorem witt_eq_lem_252 (hn : 0 < n) (l : PolynomialRingsStruct210 ι φ s) :
    WittVector.map (mvpolyPolyDef_462 (MatrixLinearNs370.AlgClosureLoc6 p) n hn).toRingHom
      (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) l) =
        absDef_486 p (MatrixLinearNs370.AlgClosureLoc6 p) n l := by
  have coeff_ne_zero_of_val_lem : ∀ {l : PolynomialRingsStruct210 ι φ s} {m : ℕ} (h : m < n), l ≠ polynomialRingsDef_282 ∨ m ≠ 0 →
      (⟨(l, m), h⟩ : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n)) ≠ wittSubspaceDef_796 n hn := by
    rintro l m h hl he
    simp only [wittSubspaceDef_796, Subtype.mk.injEq, Prod.mk.injEq] at he
    tauto
  have huni : ∀ l, l ≠ polynomialRingsDef_282 → WittVector.map (mvpolyPolyDef_462 (MatrixLinearNs370.AlgClosureLoc6 p) n hn).toRingHom
      (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) l) =
        threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) l := by
    intro l hl
    refine WittVector.ext fun m => ?_
    rw [WittVector.map_coeff]
    dsimp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    by_cases hm : m < n
    · rw [dite_eq_left hm]
      exact witt_subspace_eq_lem_1240 _ hn (coeff_ne_zero_of_val_lem hm (Or.inl hl))
    · rw [dite_eq_right hm]
      exact map_zero _
  rcases l with l | (_ | q)
  · exact huni _ Sum.inl_ne_inr
  · refine WittVector.ext fun m => ?_
    have hd : ∀ m,
        (1 : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct210 ι φ s => n))).coeff m = 0 ∨
        (IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n).coeff m = 0 := by
      rintro (_ | m)
      · exact Or.inr (witt_subspace_prop_lem_88 _)
      · exact Or.inl (by simp)
    rw [WittVector.map_coeff, show absDef_486 p (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inr (Sum.inl ())) =
      1 + IsWittLtPred2 p _ n from rfl, WittVector.coeff_add_of_disjoint (h := hd)]
    dsimp only [threeSiteGhzOrWittVar, IsWittLtPred2, WittVector.coeff_mk]
    rcases m with _ | m
    · rw [dite_eq_left hn, WittVector.one_coeff_zero, dite_eq_right (by omega), add_zero]
      exact witt_subspace_prop_lem_994 _ hn
    · rw [WittVector.one_coeff_eq_of_pos p _ _ m.succ_pos, zero_add]
      by_cases hm : m + 1 < n
      · rw [dite_eq_left hm, dite_eq_left ⟨m.succ_pos, hm⟩]
        exact witt_subspace_eq_lem_1240 _ hn (coeff_ne_zero_of_val_lem hm (Or.inr m.succ_ne_zero))
      · rw [dite_eq_right hm, dite_eq_right fun h => hm h.2]
        exact map_zero _
  · exact huni _ (by simp [polynomialRingsDef_282])

theorem witt_prop_lem_14 (i : κ) {j : ℕ} (hj : j < n) :
    (WittVector.map (mvpolyPolyDef_1212 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom
        (mvpolyPolyDef_948 p n ρ i)).coeff j =
      (wittSumDef p (MatrixLinearNs370.AlgClosureLoc6 p) n (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (ρ i)) *
        aeval (absDef_486 p (MatrixLinearNs370.AlgClosureLoc6 p) n)
          (mvpolyPolyDef_10 (s := s) (mvpolyPolyDef_696 n k τ) (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (ρ i))
            (ρ i))).coeff j := by
  have hn : 0 < n := by omega
  suffices h : WittVector.truncate n (WittVector.map
      (mvpolyPolyDef_1212 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom
        (mvpolyPolyDef_948 p n ρ i)) =
      WittVector.truncate n
        (wittSumDef p (MatrixLinearNs370.AlgClosureLoc6 p) n (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (ρ i)) *
          aeval (absDef_486 p (MatrixLinearNs370.AlgClosureLoc6 p) n)
            (mvpolyPolyDef_10 (s := s) (mvpolyPolyDef_696 n k τ) (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (ρ i))
              (ρ i))) by
    have hc := congrArg (·.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at hc
  have hx : ∀ l : ι, WittVector.truncate n (WittVector.map
      (mvpolyPolyDef_1212 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom
        (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l)) =
      WittVector.truncate n (absDef_486 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl l)) *
        WittVector.truncate n (wittSumDef p (MatrixLinearNs370.AlgClosureLoc6 p) n (mvpolyPolyDef_696 n k τ l)) := by
    intro l
    rw [← map_mul]
    refine TruncatedWittVector.ext fun m => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    have hm : (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
      simp [threeSiteGhzOrWittVar, m.isLt]
    rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvpolyPolyDef_1212, ev]
    exact aeval_X _ _
  calc _ = aeval (fun l => WittVector.truncate n
          (absDef_486 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl l)) *
          WittVector.truncate n (wittSumDef p (MatrixLinearNs370.AlgClosureLoc6 p) n (mvpolyPolyDef_696 n k τ l)))
          (ρ i) := by
        rw [mvpolyPolyDef_948, polynomial_rings_eq_of_mvpoly_poly_lem_142, polynomial_rings_eq_of_mvpoly_poly_lem_142]
        exact congrArg (fun x => aeval x (ρ i)) (funext hx)
    _ = _ := by
        refine (witt_subspace_eq_of_mvpoly_poly_lem_120 (mvpolyPolyDef_696 n k τ) (ρ i)
          (⇑(WittVector.truncate n) ∘ absDef_486 p (MatrixLinearNs370.AlgClosureLoc6 p) n)
          (fun m => WittVector.truncate n (wittSumDef p (MatrixLinearNs370.AlgClosureLoc6 p) n m))
          (fun m => witt_prop_lem_28 hn m)).trans ?_
        rw [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_142]

theorem witt_subspace_prop_of_mvpoly_poly_lem_210 (hn : 0 < n) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ)
    {j : ℕ} (hj : j < n) :
    mvpolyPolyDef_462 (MatrixLinearNs370.AlgClosureLoc6 p) n hn ((mvpolyPolyDef_568 (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
      (aeval (absDef_486 p (MatrixLinearNs370.AlgClosureLoc6 p) n)
        (mvpolyPolyDef_10 (s := s) (mvpolyPolyDef_696 n k τ) (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (ρ i))
          (ρ i))).coeff j := by
  rw [mvpolyPolyDef_568, mvpolyPolyAbsDef_20]
  refine (WittVector.map_coeff (mvpolyPolyDef_462 (MatrixLinearNs370.AlgClosureLoc6 p) n hn).toRingHom _ j).symm.trans ?_
  have h : ⇑(WittVector.map (mvpolyPolyDef_462 (MatrixLinearNs370.AlgClosureLoc6 p) n hn).toRingHom) ∘
      threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) = absDef_486 p (MatrixLinearNs370.AlgClosureLoc6 p) n :=
    funext (witt_eq_lem_252 hn)
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, h]

end ExplicitBounds.PolynomialRingsNs340
