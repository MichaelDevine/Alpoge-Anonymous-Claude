import Proofs.WittSubspace.KMvpolyPoly42

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.K
open Matrix MvPolynomial W W.PolynomialRingsNs1122 A Filter Topology

variable {D : PolynomialRingsNs280} {M w r Δ Y : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ}
  {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
theorem matrix_linear_eq_of_mvpoly_poly_lem (E : CoreArithmeticNs40 D M w z Δ) (k : ℕ) : ∃ ρ ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ deriv_eq_zero_lem D, ∃ x : IsPolynomialRingsEqPred490 D.n ℝ → Fin ρ → ℂ,
    (∀ i, D.ArtinGaloisNs1316 M k (x · i)) ∧ ∀ f, D.ArtinGaloisNs1316 M k f → ∃ a : Fin ρ → ℂ, ∀ y ∈ D.X, f y = ∑ i, a i * x y i := by
  obtain ⟨ρ, h, I, ⟨J, matrix_eq_zero_lem_168⟩, h1⟩ := sum_eq_of_lin_indep_lem_2 (fun (y : D.X) (f : {f // D.ArtinGaloisNs1316 M k f}) => f.1 y) _
    fun n J => E.dim M k n _ E.pos.2.1 fun i => (J i).2
  exact ⟨ρ, h, fun y i => (J i).1 y, fun i => (J i).2, fun f hf => (h1 J matrix_eq_zero_lem_168 ⟨f, hf⟩).imp fun a ha y hy => ha ⟨y, hy⟩⟩
variable (c : MatrixLinearNs1998 D β cd) (E : CoreArithmeticNs40 D M w z Δ)
include c E
theorem MatrixLinearNs1998.IsMatrixLinearPropPred [Fintype σ] (bs : IsConvexMeasureEqPred2) (deriv_norm_integral_le_lem_2 : MvpolyPolyIdealStruct6) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (sd : IsDiffOnDiffDerivNeZeroPred) (S : PolynomialRingsNs2078 M w z wt u ι) (hd : PolynomialRingsLemmasNs D.X wt u (deriv_eq_zero_lem D) Y)
    (polynomial_rings_lt_lem_158 : ∀ o, 0 < wt o) {lam : ℂ} (convexMeasureDef_642 : lam ≠ 0) (G : (Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ) → MvPolynomial σ ℂ)
    (hG : ∀ A, IsWeightedHomogeneous wt (G A) (w * (deriv_eq_zero_lem D + 1) + 1) ∧ ∀ y ∈ D.X, eval (u y) (G A) = lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) y ^ w)
    (N : ℕ) (hN : ∑ o, Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D * (Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D * (w * (deriv_eq_zero_lem D + 1) + 1)) * wt o < N)
    (hm : w * (deriv_eq_zero_lem D + 1) + 1 ≤ N) (hy : y ∈ D.X) : ∃ q : MvPolynomial (Fin (deriv_eq_zero_lem D + 1) × Fin r) ℂ, q ≠ 0 ∧
      q.totalDegree ≤ Y * (N + 1) ^ deriv_eq_zero_lem D * (w * (deriv_eq_zero_lem D + 1) + 2) ∧ ∀ A : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ, eval A.uncurry q ≠ 0 →
        ∀ v ∈ MatrixLinearNs332 D.X wt u, (∀ j, ∑ i, A j i * v (ι i) = coreArithmeticDef_2880 z A y j) → eval v (G A) = 0 → ∀ i, v (ι i) = 0 := by
  obtain ⟨A, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := c.witt_subspace_exists_lem_70 E pr sd hy
  have h0 := witt_subspace_mem_lem_432 E E.pos.2.1 S a1
  let g : (Fin (deriv_eq_zero_lem D + 1) × Fin r → ℂ) → Option (Fin (deriv_eq_zero_lem D + 1)) → MvPolynomial σ ℂ := fun a o => o.elim (G a.curry) fun j =>
    C (coreArithmeticDef_2880 z a.curry y 0) * mvpolyPolyDef_42 ι (a.curry j) - C (coreArithmeticDef_2880 z a.curry y j) * mvpolyPolyDef_42 ι (a.curry 0)
  have hg : ∀ a o, IsWeightedHomogeneous wt (g a o) (core_arithmetic_eq_lem_20546 (w * (deriv_eq_zero_lem D + 1) + 1) o) := fun a o => by
    cases o
    exacts [(hG _).1, ((S.mvpolyPolyDef_42 _).C_mul _).sub ((S.mvpolyPolyDef_42 _).C_mul _)]
  have hk : ∀ o : Option (Fin (deriv_eq_zero_lem D + 1)), core_arithmetic_eq_lem_20546 (w * (deriv_eq_zero_lem D + 1) + 1) o ≤ N := fun o => by
    cases o
    exacts [hm, le_trans (Nat.le_add_left _ _) hm]
  have logHeightFinrankDef_2 := fun (j : Fin (deriv_eq_zero_lem D + 1)) (x : Fin r → ℂ) => mvpoly_poly_weighted_homog_eq_lem_14 (Prod.mk j) x
  obtain ⟨n, n1, H, h1, h2, -, h3⟩ := c.witt_subspace_eq_lem_6 E S hd h0 (hG A).1
  have hp : eval (fun o : Option _ => o.elim 0 (Fin.cons 1 0 : Fin (deriv_eq_zero_lem D + 1) → ℂ)) H ≠ 0 := fun hp => by
    obtain ⟨v, v1, v2, v3⟩ := h3 _ hp
    obtain ⟨x, hx, l, rfl⟩ := c.val_iff_lem_392 bs deriv_norm_integral_le_lem_2 E S (S.mvpolyPolyDef_42 (A 0)) (by simpa only [sum_exists_lem_62, S.eq] using a3) v1
      (by rw [sum_exists_lem_62, v3]; exact one_ne_zero)
    have matrix_linear_le_lem_1238 : ∀ j, l * coreArithmeticDef_2880 z A x j = (Fin.cons 1 0 : Fin (deriv_eq_zero_lem D + 1) → ℂ) j := fun j => by
      simpa only [S.one, S.eq, pow_one, Finset.mul_sum, mul_left_comm l, Option.elim_some] using v3 j
    have primeSpectrumIdealPrimeDef_4 := mul_ne_zero_iff.1 ((matrix_linear_le_lem_1238 0).trans_ne one_ne_zero)
    refine mul_ne_zero (pow_ne_zero _ primeSpectrumIdealPrimeDef_4.1) ?_ ((ArtinGaloisNs3004.tensorLiouvilleDef_6 (RingHom.id ℂ) (hG A).1 l (u x)).symm.trans v2)
    exact ((hG A).2 x hx).trans_ne (mul_ne_zero convexMeasureDef_642 (pow_ne_zero _ (polynomial_rings_le_lem_1128 x hx (fun j =>
      (mul_eq_zero.1 (matrix_linear_le_lem_1238 j.succ)).resolve_left primeSpectrumIdealPrimeDef_4.1) primeSpectrumIdealPrimeDef_4.2)))
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := val_lt_lem_294 hd g _ hg (w * (deriv_eq_zero_lem D + 1) + 2) (fun x hx o => by
    cases o with
    | none =>
      refine ⟨C lam * (∑ J : Fin (deriv_eq_zero_lem D + 1) → Fin r, C (deriv_dvd_lem D β (fun x => z x ∘ J) x) * ∏ j, X (j, J j)) ^ w,
        (((IsHomogeneous.sum _ _ (∑ _j : Fin (deriv_eq_zero_lem D + 1), 1) fun J _ => (IsHomogeneous.prod _ _ _ fun j _ =>
          isHomogeneous_X ℂ _).C_mul _).pow w).C_mul _).totalDegree_le.trans (by simp [mul_comm]), fun a => ?_⟩
      rw [show eval (u x) (g a none) = _ from (hG _).2 x hx, c.prod_eq_of_sum_lem_24 (fun i => (E.polynomial_rings_iff_lem_218 i).1.1) _ hx]
      simp [mul_comm]
    | some j => exact ⟨_, (((logHeightFinrankDef_2 0 (z y)).mul (logHeightFinrankDef_2 j (z x))).sub ((logHeightFinrankDef_2 j (z y)).mul (logHeightFinrankDef_2 0 (z x)))).totalDegree_le.trans (by omega),
        fun a => by simp [g, sum_exists_lem_62, S.eq, mul_comm]⟩) N hk A.uncurry (sum_le_of_card_lem_18 _ _ N (fun o => by
    obtain ⟨n', polynomial_rings_not_lem_24, H', h4, h5, -⟩ := c.witt_subspace_eq_lem_6 E S hd h0 (isWeightedHomogeneous_X ℂ wt o)
    have := witt_subspace_exists_lem_2 (Ideal.span (Set.range fun p => ConvexMeasureNs736 D.X wt u (g A.uncurry p))) h1 (matrix_linear_eq_zero_of_mvpoly_poly_lem_64 _ ((h2 H).2 dvd_rfl))
      (Ideal.subset_span ⟨none, rfl⟩) (fun j => Ideal.subset_span ⟨some j.succ, by
        show ConvexMeasureNs736 D.X wt u (C (coreArithmeticDef_2880 z A y 0) * mvpolyPolyDef_42 ι (A j.succ) - C (coreArithmeticDef_2880 z A y j.succ) * mvpolyPolyDef_42 ι (A 0)) = _
        rw [a2]; simp⟩) hp
      (h4.tensorPower (polynomial_rings_lt_lem_158 o) _ _ (matrix_linear_eq_zero_of_mvpoly_poly_lem_64 _ ((h5 H').2 dvd_rfl)))
    rw [← pow_mul] at this
    exact Ideal.pow_mem_of_pow_mem _ this (Nat.mul_le_mul polynomial_rings_not_lem_24 (Nat.mul_le_mul_right _ n1))) hN)
  refine ⟨q, fun e => witt_subspace_eq_lem_336 (by rw [e, map_zero]), core_arithmetic_exists_lem_182, fun B hB v v1 v2 v3 i => ?_⟩
  have h4 : IsWeightedHomogeneous wt (X (ι i) ^ N : MvPolynomial σ ℂ) N := by simpa using (S.x i).pow N
  obtain ⟨a, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := comp (hg _) h4 hk (matrix_linear_ne_zero_lem_334 _ hB _ h4)
  have h5 := matrix_linear_eq_zero_of_mvpoly_poly_lem_90 (h4.sub (IsWeightedHomogeneous.sum Finset.univ _ _ fun p _ => Nat.sub_add_cancel (hk p) ▸
    (mvpoly_poly_eq_lem_1986 p).mul (hg B.uncurry p))) (fun x hx => by rw [map_sub, polynomial_rings_eq_lem_4406 x hx]; simp) v1
  rw [map_sub, map_sum, Finset.sum_eq_zero fun p _ => ?_, sub_zero, map_pow, eval_X] at h5
  · exact eq_zero_of_pow_eq_zero h5
  · rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    cases p
    · exact v3
    · show eval v (C _ * mvpolyPolyDef_42 ι (B _) - C _ * mvpolyPolyDef_42 ι (B 0)) = 0
      rw [map_sub, map_mul, map_mul, eval_C, eval_C, sum_exists_lem_62, sum_exists_lem_62, v2, v2]
      exact sub_eq_zero.2 (mul_comm _ _)
theorem MatrixLinearNs1998.artin_galois_ne_zero_lem_200 {A : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ} (h : IsNcardAbsEqZeroPred z A) (hy : y ∈ D.X) : coreArithmeticDef_2880 z A y ≠ 0 := by
  refine fun e => prod_ne_zero_lem_6 E hy (funext fun i => ?_)
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.witt_subspace_eq_lem_6 E (witt_subspace_eq_lem_2858 E) (deg_ne_lem E E.pos.2.1 E.pos.2.2.2.1 (witt_subspace_eq_lem_2858 E).polynomial_rings_iff_lem_218 le_rfl)
    (witt_subspace_mem_lem_432 E E.pos.2.1 (witt_subspace_eq_lem_2858 E) h) ((witt_subspace_eq_lem_2858 E).x i)
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h1.tensorPower one_pos _ _ ((h2 _ H h1.hom).2 dvd_rfl y hy))
  rw [e, eval_X] at ha
  exact eq_zero_of_pow_eq_zero (ha.symm.trans (by simp))
def derivDef_10 {R : Type} [Semiring R] (e : ℕ) (Y : R) : R :=
  Y * ((Y + Y * Y) * (Y * (e + 1) ^ e * (Y * (e + 1) ^ e * Y)) + Y + 1) ^ e * (Y + 1)
set_option maxHeartbeats 800000 in
theorem MatrixLinearNs1998.matrixDef (bs : IsConvexMeasureEqPred2) (deriv_norm_integral_le_lem_2 : MvpolyPolyIdealStruct6) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (sd : IsDiffOnDiffDerivNeZeroPred) {lam : ℂ} (convexMeasureDef_642 : lam ≠ 0) (core_arithmetic_le_lem_1694 : Δ * M ^ D.n ^ 2 * w ^ deriv_eq_zero_lem D ≤ Y)
    (y2 : w * (deriv_eq_zero_lem D + 1) + 1 ≤ Y) (h_val_hyp_172 : r ≤ Y) (IsWittSubspaceLtPred50 : Δ * M ^ D.n ^ 2 * (w * (w * (deriv_eq_zero_lem D + 1) + 1) + 1) ^ deriv_eq_zero_lem D ≤ Y)
    (Ξ : Finset (IsPolynomialRingsEqPred490 D.n ℝ)) (h_step_hyp_60028 : ↑Ξ ⊆ D.X) : ∃ A : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℕ, (∀ j i, A j i ≤ (Ξ.card + 1) * derivDef_10 (deriv_eq_zero_lem D) Y) ∧
      IsNcardAbsEqZeroPred z (fun j i => A j i) ∧ ∃ n ≤ Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D, ∃ H, CoreArithmeticNs2062 (w * (deriv_eq_zero_lem D + 1) + 1) n H ∧
      (∀ j F, IsWeightedHomogeneous (core_arithmetic_eq_lem_20546 (w * (deriv_eq_zero_lem D + 1) + 1)) F j → ((∀ y ∈ D.X, eval (fun o : Option _ =>
        o.elim (lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z fun j i => A j i) y ^ w) (coreArithmeticDef_2880 z (fun j i => A j i) y)) F = 0) ↔ H ∣ F)) ∧
      ∀ y ∈ Ξ, eval (fun o : Option _ => o.elim 0 (coreArithmeticDef_2880 z (fun j i => A j i) y)) H ≠ 0 := by
  obtain ⟨ρ, r1, x, x1, core_arithmetic_le_lem_5742⟩ := matrix_linear_eq_of_mvpoly_poly_lem E (w * (w * (deriv_eq_zero_lem D + 1) + 1))
  have S : PolynomialRingsNs2078 M w z (Sum.elim 1 fun _ => w * (deriv_eq_zero_lem D + 1) + 1) (fun y => Sum.elim (z y) (x y)) .inl :=
    ⟨fun o => by cases o; exacts [(witt_subspace_eq_lem_2858 E).polynomial_rings_iff_lem_218 _, x1 _], fun _ => rfl, fun _ _ => rfl⟩
  have hd := deg_ne_lem E E.pos.2.1 E.pos.2.2.2.1 S.polynomial_rings_iff_lem_218 core_arithmetic_le_lem_1694
  choose a ha using fun A => core_arithmetic_le_lem_5742 _ (sum_mem_lem_1720 lam (mvpoly_poly_weighted_homog_eq_lem_16 (witt_subspace_prop_lem_530 pr E c.bs A) w))
  have hG : ∀ A, IsWeightedHomogeneous (Sum.elim 1 fun _ => w * (deriv_eq_zero_lem D + 1) + 1) (mvpolyPolyDef_42 (Sum.inr : _ → Fin r ⊕ _) (a A))
      (w * (deriv_eq_zero_lem D + 1) + 1) ∧ ∀ y ∈ D.X, eval (Sum.elim (z y) (x y)) (mvpolyPolyDef_42 .inr (a A)) = lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) y ^ w := fun A =>
    ⟨IsWeightedHomogeneous.sum _ _ _ fun i _ => (isWeightedHomogeneous_X ℂ _ (Sum.inr i)).C_mul _,
      fun y hy => (sum_exists_lem_62 _ _).trans (ha A y hy).symm⟩
  generalize hn : Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D = n₀
  have e1 : derivDef_10 (deriv_eq_zero_lem D) Y = Y * ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y + 1) ^ deriv_eq_zero_lem D * (Y + 1) := by rw [← hn]; rfl
  have IsPolynomialRingsExistsPred146 : 0 < Y := by omega
  choose! q q0 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun y hy => c.IsMatrixLinearPropPred E bs deriv_norm_integral_le_lem_2 pr sd S hd (fun o => by cases o <;> simp) convexMeasureDef_642 _ hG
    ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y) (by
      rw [← Finset.mul_sum, hn, mul_comm]
      refine lt_add_of_le_of_pos (Nat.mul_le_mul ?_ (by gcongr)) IsPolynomialRingsExistsPred146
      simpa using add_le_add h_val_hyp_172 (Nat.mul_le_mul (r1.trans IsWittSubspaceLtPred50) y2)) (by omega) (y := y) hy
  obtain ⟨A₀, h0⟩ := c.witt_subspace_exists_lem_176 E
  obtain ⟨p, p0, p1, p2⟩ := c.witt_subspace_ne_zero_of_mvpoly_poly_lem_8 E core_arithmetic_le_lem_1694 h0
  obtain ⟨A, a1, a2⟩ := measurableDef_6 _ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun y hy => q0 y (h_step_hyp_60028 hy))
    fun e : p = 0 => p0 (by rw [e, map_zero]))
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at a2
  have artin_galois_mem_lem_526 := p2 (fun j i => A (j, i)) a2.2
  obtain ⟨n, n1, H, h1, -, h2, h3⟩ := c.witt_subspace_eq_lem_6 E S hd (witt_subspace_mem_lem_432 E E.pos.2.1 S artin_galois_mem_lem_526) (hG fun j i => A (j, i)).1
  refine ⟨A.curry, fun j i => (a1 _).trans ((totalDegree_mul _ _).trans ?_), artin_galois_mem_lem_526, n, hn ▸ n1, H, h1, fun j F hF =>
    Iff.trans (forall₂_congr fun y hy => by rw [(hG _).2 y hy]; rfl) (h2 j F hF), fun y hy h => ?_⟩
  · rw [add_mul, one_mul, e1]
    refine add_le_add ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun y hy => (witt_subspace_eq_lem_336 y (h_step_hyp_60028 hy)).trans
      (Nat.mul_le_mul_left _ (by omega)))) (p1.trans ?_)
    rw [hn]
    have := Nat.mul_le_mul (h_val_hyp_172.trans (Nat.le_add_right Y (Y * Y)))
      ((Nat.le_mul_self n₀).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ IsPolynomialRingsExistsPred146)))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
  · obtain ⟨v, v1, v2, v3⟩ := h3 _ h
    have hy' : y ∈ D.X := h_step_hyp_60028 (Finset.mem_coe.2 hy)
    have matrix_linear_le_lem_1238 : ∀ j, ∑ i, (A (j, i) : ℂ) * v (Sum.inl i) = coreArithmeticDef_2880 z (fun j i => (A (j, i) : ℂ)) y j := v3
    have h4 := core_arithmetic_exists_lem_182 y hy' (fun j i => (A (j, i) : ℂ)) (a2.1 y hy) v v1 matrix_linear_le_lem_1238 v2
    have h5 := c.artin_galois_ne_zero_lem_200 E artin_galois_mem_lem_526 hy'
    exact h5 (funext fun j => (matrix_linear_le_lem_1238 j).symm.trans (Finset.sum_eq_zero fun i _ => by rw [h4 i, mul_zero]))
def core_arithmetic_le_lem_4402 (e : ℕ) (Y L B : ℝ) : ℝ := (Y + 1) * polynomial_rings_exists_lem_690 e (Y * (e + 1) ^ e) Y (Y * ((e + 1) * (L + 2 * derivDef_10 e Y * Y) + B)) +
  (L + 2 * derivDef_10 e Y * Y) + Y * (e + 1) ^ e * Y
theorem MatrixLinearNs1998.artin_galois_eq_lem_7100 (bs : IsConvexMeasureEqPred2) (deriv_norm_integral_le_lem_2 : MvpolyPolyIdealStruct6) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (sd : IsDiffOnDiffDerivNeZeroPred) (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) {lam : ℂ} {Q : ℕ} {B : ℝ} (constantZero : 0 ≤ B)
    (hL : MatrixLinearNs596 D M w z β lam Q B) (core_arithmetic_le_lem_1694 : Δ * M ^ D.n ^ 2 * w ^ deriv_eq_zero_lem D ≤ Y) (y2 : w * (deriv_eq_zero_lem D + 1) + 1 ≤ Y) (h_val_hyp_172 : r ≤ Y)
    (IsWittSubspaceLtPred50 : Δ * M ^ D.n ^ 2 * (w * (w * (deriv_eq_zero_lem D + 1) + 1) + 1) ^ deriv_eq_zero_lem D ≤ Y) (hQ : Y * (Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D * Y) ≤ Q)
    (Ξ : Finset (IsPolynomialRingsEqPred490 D.n ℝ)) (h_step_hyp_60028 : ↑Ξ ⊆ D.X) {B' : ℝ} (hB : core_arithmetic_le_lem_4402 (deriv_eq_zero_lem D) Y (Real.log (1 + Ξ.card)) B ≤ B') :
    ∃ s 𝔇, ComplexAnalyticNs64 D z Ξ B' s 𝔇 ∧ (∃ h, ArtinGaloisNs2734 D β M w s 𝔇 h) ∧ ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 B' d ∧
      CombinatoricsGraphNs12 D.X B' (w * (deriv_eq_zero_lem D + 1) + 1) (fun y => d * (lam * deriv_dvd_lem D β s y ^ w)) s := by
  classical
  obtain ⟨-, convexMeasureDef_642, S, s1, s2⟩ := hL
  obtain ⟨A, a1, artin_galois_mem_lem_526, n, n1, H, h1, h2, h3⟩ := c.matrixDef E bs deriv_norm_integral_le_lem_2 pr sd convexMeasureDef_642 core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50 (insert D.y₀ Ξ)
    (by rw [Finset.coe_insert]; exact Set.insert_subset CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 h_step_hyp_60028)
  have polynomial_rings_lt_lem_158 := E.pos.2.2.2.1
  have h_step_hyp_28614 : w ≤ Y := (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_of_succ_le y2)
  have MatrixLinearNs1718 : (1 : ℝ) ≤ Y := by exact_mod_cast polynomial_rings_lt_lem_158.trans_le h_step_hyp_28614
  have h_eq_hyp_7516 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  rw [core_arithmetic_le_lem_4402, show derivDef_10 (deriv_eq_zero_lem D) (Y : ℝ) = (derivDef_10 (deriv_eq_zero_lem D) Y : ℕ) by simp [derivDef_10], show (Y : ℝ) * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D =
    (Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D : ℕ) by simp] at hB
  generalize derivDef_10 (deriv_eq_zero_lem D) Y = δ at a1 hB
  generalize hB1 : Real.log (1 + Ξ.card) + 2 * δ * Y = B₁ at hB
  have mvpoly_poly_eq_lem_1986 : 0 ≤ B₁ := by rw [← hB1]; positivity
  have a2 : ∀ j, ∑ i, |((A j i : ℤ) : ℝ)| ≤ Real.exp B₁ := fun j => by
    have : ∑ i, A j i ≤ (1 + Ξ.card) * (2 * δ * Y) :=
      calc _ ≤ r * (2 * (1 + Ξ.card) * δ) := (Finset.sum_le_card_nsmul _ _ (2 * (1 + Ξ.card) * δ) fun i _ => (a1 j i).trans
            (Nat.mul_le_mul_right _             (by have := Finset.card_insert_le D.y₀ Ξ; omega))).trans (by simp)
        _ ≤ Y * (2 * (1 + Ξ.card) * δ) := Nat.mul_le_mul_right _ h_val_hyp_172
        _ = _ := by ring
    rw [← hB1, Real.exp_add, Real.exp_log (by positivity)]
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact le_trans (by exact_mod_cast this) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp (2 * δ * Y))) (by positivity))
  generalize val_fld_2436 : (Y : ℝ) * ((deriv_eq_zero_lem D + 1) * B₁ + B) = B₂ at hB
  have polynomial_rings_eq_lem_4406 : B₁ + B ≤ B₂ := by
    have : 0 ≤ deriv_eq_zero_lem D * B₁ := by positivity
    rw [← val_fld_2436]
    exact le_trans (by linarith) (le_mul_of_one_le_left (by positivity) MatrixLinearNs1718)
  set s := coreArithmeticDef_2880 z fun j i => (A j i : ℂ) with hs
  have fs : ∀ j, D.ArtinGaloisNs1316 M w (s · j) := witt_subspace_eq_lem_2006 E _
  have IsProdLePred14 : D.ArtinGaloisNs1316 M (w * (deriv_eq_zero_lem D + 1) + 1) (deriv_dvd_lem D β s) := witt_subspace_prop_lem_530 pr E c.bs _
  have mvpolyPolyAbsDef_50 := sum_mem_lem_1720 lam (mvpoly_poly_weighted_homog_eq_lem_16 IsProdLePred14 w)
  have matrix_linear_le_lem_2338 : ∀ k a, D.ArtinGaloisNs1316 M (w * k) a → (∀ y ∈ S, ∀ l, (∀ i, CombinatoricsGraphNs186 B (l * z y i)) → (∀ J, CombinatoricsGraphNs186 B (l ^ (w * (deriv_eq_zero_lem D + 1) + 1) *
      (lam * deriv_dvd_lem D β (fun x => z x ∘ J) y ^ w))) → CombinatoricsGraphNs186 B₂ (l ^ k * a y)) → CoreArithmeticNs3798 D.X (core_arithmetic_eq_lem_20546 k) (fun y o => o.elim (a y) (s y)) (deriv_eq_zero_lem D) Y
        (Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D * Y) B₂ := fun k a ha h => by
    refine c.matrix_linear_le_lem_2338 E E.pos.2.1 polynomial_rings_lt_lem_158 (fun o => ?_) s1 ((Nat.mul_le_mul_right _ h_step_hyp_28614).trans hQ) (fun y hy => ?_) core_arithmetic_le_lem_1694
    · cases o
      exacts [ha, (mul_one w).symm ▸ fs _]
    · obtain ⟨l, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := s2 y hy
      refine ⟨l, l1, fun o => ?_⟩
      cases o with
      | none => exact h y hy l sqrtNormIntegralDef core_arithmetic_le_lem_1308
      | some j =>
        have := MatrixLinearNs852.mono (MatrixLinearNs852.matrix_linear_prop_of_mvpoly_poly_lem_16 Finset.univ (fun i => (A j i : ℤ)) _ (fun i _ => sqrtNormIntegralDef i) (a2 j)) polynomial_rings_eq_lem_4406
        simpa [hs, Finset.mul_sum, mul_left_comm] using this
  obtain ⟨d, d0, d1, d2, d3⟩ := artin_galois_eq_lem_2332 (matrix_linear_le_lem_2338 _ _ mvpolyPolyAbsDef_50 fun y hy l _ core_arithmetic_le_lem_1308 => by
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (l ^ (w * (deriv_eq_zero_lem D + 1) + 1) * lam) polynomial_rings_lt_lem_158
    have := MatrixLinearNs852.pow (MatrixLinearNs852.matrix_linear_prop_of_mvpoly_poly_lem_16 (B' := (deriv_eq_zero_lem D + 1 : ℕ) * B₁) Finset.univ (fun J : Fin (deriv_eq_zero_lem D + 1) → Fin r => ∏ j, (A j (J j) : ℤ))
      (fun J => ζ * deriv_dvd_lem D β (fun x => z x ∘ J) y) (fun J _ => polynomial_rings_prop_of_mvpoly_poly_lem_1076 polynomial_rings_lt_lem_158 constantZero (by rw [mul_pow, hζ, mul_assoc]; exact core_arithmetic_le_lem_1308 J)) (by
        simp only [Int.cast_prod, Finset.abs_prod]
        rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun j i => |((A j i : ℤ) : ℝ)|, Real.exp_nat_mul]
        exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => a2 j).trans (by simp))) w
    rw [← mul_assoc, ← hζ, ← mul_pow, hs, c.prod_eq_of_sum_lem_24 (fun i => (E.polynomial_rings_iff_lem_218 i).1.1) _ (s1.1 hy), Finset.mul_sum]
    refine MatrixLinearNs852.mono (by simpa [mul_left_comm] using this) ?_
    rw [← val_fld_2436]
    gcongr) (by linarith) h1 n1 y2 le_rfl h2
  have hz : ∀ i, ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 (polynomial_rings_exists_lem_690 (deriv_eq_zero_lem D) (Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D : ℕ) Y B₂) d ∧
      CombinatoricsGraphNs12 D.X (polynomial_rings_exists_lem_690 (deriv_eq_zero_lem D) (Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D : ℕ) Y B₂) 1 (fun y => d * z y i) s := fun i => by
    obtain ⟨n', polynomial_rings_not_lem_24, H', h4, -, h5, -⟩ := c.witt_subspace_eq_lem_6 E (witt_subspace_eq_lem_2858 E) (deg_ne_lem E E.pos.2.1 polynomial_rings_lt_lem_158 (witt_subspace_eq_lem_2858 E).polynomial_rings_iff_lem_218 core_arithmetic_le_lem_1694) (witt_subspace_mem_lem_432 E E.pos.2.1 (witt_subspace_eq_lem_2858 E) artin_galois_mem_lem_526)
      ((witt_subspace_eq_lem_2858 E).x i)
    simp only [eval_X] at h5
    obtain ⟨d, a, b, e, -⟩ := artin_galois_eq_lem_2332 (matrix_linear_le_lem_2338 1 _ ((witt_subspace_eq_lem_2858 E).polynomial_rings_iff_lem_218 i) fun y _ l sqrtNormIntegralDef _ => MatrixLinearNs852.mono (by simpa using sqrtNormIntegralDef i) (by linarith))
      (by linarith) h4 polynomial_rings_not_lem_24 (polynomial_rings_lt_lem_158.trans_le h_step_hyp_28614) le_rfl h5
    exact ⟨d, a, b, e⟩
  choose t t0 t1 t2 using hz
  have polynomial_rings_not_lem_24 : ((n * (w * (deriv_eq_zero_lem D + 1) + 1) : ℕ) : ℝ) ≤ (Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D : ℕ) * Y := by exact_mod_cast Nat.mul_le_mul n1 y2
  have polynomial_rings_eq_lem_3516 : 0 ≤ polynomial_rings_exists_lem_690 (deriv_eq_zero_lem D) (Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D : ℕ) Y B₂ := by
    have : 0 ≤ B₂ := by linarith
    rw [polynomial_rings_exists_lem_690]; positivity
  generalize polynomial_rings_exists_lem_690 (deriv_eq_zero_lem D) (Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D : ℕ) Y B₂ = B₄ at hB d1 d2 d3 t1 t2 polynomial_rings_eq_lem_3516
  have convexMeasureDef_106 := (Nat.cast_nonneg _).trans polynomial_rings_not_lem_24
  have core_arithmetic_le_lem_4402 : 0 ≤ Y * B₄ := by positivity
  have matrix_linear_le_lem_2088 : ∀ U : Finset (Fin r), CombinatoricsGraphNs186 (Y * B₄) (∏ i ∈ U, t i) := fun U => MatrixLinearNs852.mono (MatrixLinearNs852.sum_prod_mem_of_mvpoly_poly_lem U t _ fun i _ => t1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (U.card_le_univ.trans (by simpa using h_val_hyp_172))) polynomial_rings_eq_lem_3516)
  have matrix_linear_lt_lem_352 : ∀ i, CombinatoricsGraphNs12 D.X B' 1 (fun y => (∏ i, t i) * z y i) s := fun i => by
    simp only [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact matrix_linear_le_lem_2452 (witt_subspace_eq_lem_1110 (t2 i) (matrix_linear_le_lem_2088 _)) (by linarith)
  have matrix_linear_eq_lem_12402 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => t0 i
  have ev : ∀ x, eval x (C d * (optionEquivLeft ℂ _ H).coeff 0) ≠ 0 ↔ eval (fun o : Option _ => o.elim 0 x) H ≠ 0 := fun x => by
    rw [map_mul, eval_C, coeff_eq_of_mvpoly_poly_lem_272, mul_ne_zero_iff_left d0]
  have hh := (h1.co 0).C_mul d
  have mvpolyPolyIdealDef_142 := hh.totalDegree fun e => (ev _).2 (h3 _ (Finset.mem_insert_self _ _)) (by rw [e, map_zero])
  have h4 := (h2 _ H h1.hom).2 dvd_rfl
  refine ⟨s, C d * (optionEquivLeft ℂ _ H).coeff 0, ⟨⟨fun j i => A j i, fun j i => (Finset.single_le_sum (f := fun i =>
    |((A j i : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ((a2 j).trans (Real.exp_le_exp.2 (by linarith))),
    fun y => funext fun j => Finset.sum_congr rfl fun i _ => congrArg (· * _) (Int.cast_natCast _).symm⟩, ⟨_, matrix_linear_eq_lem_12402, MatrixLinearNs852.mono (matrix_linear_le_lem_2088 _) (by linarith), matrix_linear_lt_lem_352⟩,
    by rw [mvpolyPolyIdealDef_142]; exact polynomial_rings_not_lem_24.trans (by linarith), mvpolyPolyIdealDef_142.symm ▸ hh, fun μ => ?_, fun y hy => (ev _).2 (h3 y (Finset.mem_insert_of_mem hy)),
    ?_⟩, ?_, d, d0, MatrixLinearNs852.mono d1 (by linarith), matrix_linear_le_lem_2452 d2 (by linarith)⟩
  · rw [coeff_C_mul, optionEquivLeft_coeff_coeff]
    exact MatrixLinearNs852.mono (d3 _) (by linarith)
  · simp only [ev]
    refine c.SchemesCurvesNs32 polynomial_rings_iff_lem_290 E fs (by omega) mvpolyPolyAbsDef_50 (c.sum_eq_lem_982 E _ lam) (fun y _ h => by simp [h, polynomial_rings_lt_lem_158.ne']) H (fun y hy l => ?_)
      (C := Real.exp B' / ‖∏ i, t i‖) (by positivity) fun y hy => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    · refine Eq.trans (congrArg (fun x => eval x H) (funext fun o => ?_))
        ((ArtinGaloisNs3004.tensorLiouvilleDef_6 (RingHom.id ℂ) h1.hom l _).trans (mul_eq_zero_of_right _ (h4 y hy)))
      cases o <;> simp
    · obtain ⟨P, -, -, p1, p2⟩ := matrix_linear_lt_lem_352 i
      rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 matrix_linear_eq_lem_12402), ← norm_mul, ← pow_one ‖s y‖]
      exact p2 (RingEquiv.refl ℂ) _ _ (p1 y hy)
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero polynomial_rings_lt_lem_158.ne'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.pos.ne'
    refine ⟨_, c.bs, ⟨_, witt_subspace_eq_lem_688 (sum_mem_lem_1720 (-d * lam) (mvpoly_poly_weighted_homog_eq_lem_16 IsProdLePred14 w)) (sum_mem_lem_544 (k := (w + 1) * (n * ((w + 1) * (deriv_eq_zero_lem D + 1) + 1)))
      (Finset.range (n + 1))
      (F := fun i y => eval (s y) ((optionEquivLeft ℂ _ H).coeff (i + 1)) * (lam * deriv_dvd_lem D β s y ^ (w + 1)) ^ i) fun i hi => ?_),
      ?_⟩, fun y hy => ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      convert witt_subspace_eq_lem_688 (witt_subspace_eq_of_mvpoly_poly_lem_6 (wt := 1) (fun j => (mul_one (w + 1)).symm ▸ fs j) (h1.co (i + 1))) (mvpoly_poly_weighted_homog_eq_lem_16 mvpolyPolyAbsDef_50 i) using 1
      rw [show i + j + 1 - (i + 1) = j by omega]
      ring
    · rw [mvpolyPolyIdealDef_142, Nat.sub_zero]
      ring
    · have h5 := (opt (s y) _ H).trans (h4 y hy)
      rw [Polynomial.eval₂_eq_sum_range, h1.deg, Finset.sum_range_succ', pow_zero, mul_one] at h5
      rw [map_mul, eval_C, show eval (s y) _ = _ from eq_neg_of_add_eq_zero_right h5]
      simp only [pow_succ (lam * _), ← mul_assoc, ← Finset.sum_mul]
      show _ * -((∑ i ∈ _, eval (s y) _ * _) * _ * _) = _
      ring

def polynomialRingsDef_766 {R : Type} [Semiring R] (n : ℕ) (x : R) : R := x * x ^ n ^ 2 * (x * (x * (n + 1) + 1) + 1) ^ n + (x * (n + 1) + 1)
omit c in
theorem witt_subspace_le_lem_192 {n : ℕ} (hn : D.n ≤ n) (hM : M ≤ Δ) : deriv_eq_zero_lem D ≤ n ∧ Δ * M ^ D.n ^ 2 * w ^ deriv_eq_zero_lem D ≤ polynomialRingsDef_766 n Δ ∧ w * (deriv_eq_zero_lem D + 1) + 1 ≤ polynomialRingsDef_766 n Δ ∧
    r ≤ polynomialRingsDef_766 n Δ ∧ Δ * M ^ D.n ^ 2 * (w * (w * (deriv_eq_zero_lem D + 1) + 1) + 1) ^ deriv_eq_zero_lem D ≤ polynomialRingsDef_766 n Δ := by
  have h1 : deriv_eq_zero_lem D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_width _).trans hn)
  obtain ⟨-, M0, -, polynomial_rings_lt_lem_158, h2⟩ := E.pos
  have h3 : w ≤ Δ := by omega
  have h4 : Δ * M ^ D.n ^ 2 * (w * (w * (deriv_eq_zero_lem D + 1) + 1) + 1) ^ deriv_eq_zero_lem D ≤ polynomialRingsDef_766 n Δ := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hn _))))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (by simp only [Nat.cast_id]; gcongr) _))) (Nat.le_add_right _ _)
  have h5 : Δ * (n + 1) + 1 ≤ polynomialRingsDef_766 n Δ := Nat.le_add_left _ _
  have core_arithmetic_eq_lem_23628 : Δ ≤ Δ * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨h1, le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_succ _)) _)) h4,
    le_trans (by gcongr) h5, by omega, h4⟩
omit c E in
theorem artin_galois_eq_lem_7100 : IsPolynomialRingsEqPred384 := by
  intro bs polynomial_rings_prop_lem_342 pr deriv_norm_integral_le_lem_2 polynomial_rings_iff_lem_290 sd n
  obtain ⟨k, hk⟩ := deriv_norm_eventually_lem (P := fun e c => (∀ x : ℝ, x ≥ 0 → |polynomialRingsDef_766 n x * (polynomialRingsDef_766 n x * (e + 1) ^ e * polynomialRingsDef_766 n x)| ≤ (x + 2) ^ c) ∧
      ∀ x : ℝ, x ≥ 0 → |core_arithmetic_le_lem_4402 e (polynomialRingsDef_766 n x) x x| ≤ (x + 2) ^ c) (fun e => by
    refine Eventually.and (show CoreArithmeticNs226 _ from ?_) (show CoreArithmeticNs226 _ from ?_) <;> simp only [core_arithmetic_le_lem_4402, polynomial_rings_exists_lem_690, derivDef_10, polynomialRingsDef_766] <;>
      with_reducible_and_instances repeat' first | exact CoreArithmeticNs226.polynomial_rings_eq_lem_6 | exact CoreArithmeticNs226.const _ | apply CoreArithmeticNs226.add | apply CoreArithmeticNs226.mul | apply CoreArithmeticNs226.pow) n
  refine ⟨k, fun D r M w z Δ hn hM E β lam B constantZero hL Ξ h_step_hyp_60028 => ?_⟩
  obtain ⟨cd, c⟩ := ex polynomial_rings_prop_lem_342 hL.1
  obtain ⟨sumDef_200, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := witt_subspace_le_lem_192 E hn hM
  have e1 : ((polynomialRingsDef_766 n Δ : ℕ) : ℝ) = polynomialRingsDef_766 n (Δ : ℝ) := by simp [polynomialRingsDef_766]
  have h_eq_hyp_7516 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  have CoreArithmeticNs646 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  refine c.artin_galois_eq_lem_7100 E bs deriv_norm_integral_le_lem_2 pr sd polynomial_rings_iff_lem_290 constantZero hL core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50 ?_ Ξ h_step_hyp_60028 (le_trans ?_ ((le_abs_self _).trans ((hk _ sumDef_200).2 _ (by positivity))))
  · have := (le_abs_self _).trans ((hk _ sumDef_200).1 _ CoreArithmeticNs646)
    rw [← e1] at this
    exact_mod_cast this
  · have h1 : polynomialRingsDef_766 n (Δ : ℝ) ≤ polynomialRingsDef_766 n (Δ + B + Real.log (1 + Ξ.card)) := by
      simp only [polynomialRingsDef_766]
      gcongr <;> linarith
    have h2 : 0 ≤ polynomialRingsDef_766 n (Δ : ℝ) := e1 ▸ Nat.cast_nonneg _
    rw [e1]
    generalize polynomialRingsDef_766 n (Δ : ℝ) = a, polynomialRingsDef_766 n (Δ + B + Real.log (1 + Ξ.card)) = b at h1 h2
    have h3 := h2.trans h1
    simp only [core_arithmetic_le_lem_4402, polynomial_rings_exists_lem_690, derivDef_10]
    gcongr <;> linarith

end PureShimura.PolynomialRingsNs1568.K
