import Proofs.PolynomialRings.KCoreArithmeticEq
import Proofs.WittSubspace.KCoeffEqMvpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.K
open Matrix MvPolynomial W W.PolynomialRingsNs1122 A Filter Topology

variable {D : PolynomialRingsNs280} {M w r Δ Y : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ}
  {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
  {A A' : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ}
def mvpolyPolyDef_42 (ι : Fin r → σ) (a : Fin r → ℂ) : MvPolynomial σ ℂ := ∑ i, C (a i) * X (ι i)
abbrev coreArithmeticDef_2880 (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (A : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (j : Fin (deriv_eq_zero_lem D + 1)) : ℂ := ∑ i, A j i * z x i
def IsNcardAbsEqZeroPred (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (A : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ) : Prop := ∀ i, Int D.X Set.univ 1 (z · i) (coreArithmeticDef_2880 z A)
theorem sum_exists_lem_62 (a : Fin r → ℂ) (v : σ → ℂ) : eval v (mvpolyPolyDef_42 ι a) = ∑ i, a i * v (ι i) := by
  simp [mvpolyPolyDef_42]
theorem mvpoly_poly_weighted_homog_eq_lem_14 (ι : Fin r → σ) (a : Fin r → ℂ) : (mvpolyPolyDef_42 ι a).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ 1 fun i _ => (isHomogeneous_X ℂ _).C_mul _
theorem PolynomialRingsNs2078.x (S : PolynomialRingsNs2078 M w z wt u ι) (i : Fin r) : IsWeightedHomogeneous wt (X (ι i) : MvPolynomial σ ℂ) 1 := by
  exact S.one i ▸ isWeightedHomogeneous_X ℂ wt (ι i)
theorem PolynomialRingsNs2078.mvpolyPolyDef_42 (S : PolynomialRingsNs2078 M w z wt u ι) (a : Fin r → ℂ) : IsWeightedHomogeneous wt (mvpolyPolyDef_42 ι a) 1 := by
  exact IsWeightedHomogeneous.sum _ _ _ fun i _ => (S.x i).C_mul _
theorem witt_subspace_eq_lem_2858 (E : CoreArithmeticNs40 D M w z Δ) : PolynomialRingsNs2078 M w z 1 z id := by
  exact ⟨fun i => (mul_one w).symm ▸ E.polynomial_rings_iff_lem_218 i, fun _ => rfl, fun _ _ => rfl⟩
theorem witt_subspace_eq_lem_2006 (E : CoreArithmeticNs40 D M w z Δ) (A : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ) (j : Fin (deriv_eq_zero_lem D + 1)) : D.ArtinGaloisNs1316 M w (coreArithmeticDef_2880 z A · j) := by
  exact sum_mem_lem_544 _ fun i _ => sum_mem_lem_1720 _ (E.polynomial_rings_iff_lem_218 i)
theorem witt_subspace_prop_lem_530 (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (E : CoreArithmeticNs40 D M w z Δ) (hβ : ComplexAnalyticNs18 D β) (A : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ) :
    D.ArtinGaloisNs1316 M (w * (deriv_eq_zero_lem D + 1) + 1) (deriv_dvd_lem D β (coreArithmeticDef_2880 z A)) := by
  exact (pr D M w _ (coreArithmeticDef_2880 z A) β id E.pos.2.1 E.pos.2.2.1 (witt_subspace_eq_lem_2006 E A) hβ).1
theorem witt_subspace_mem_lem_432 {M' : ℕ} (E : CoreArithmeticNs40 D M w z Δ) (M0 : 0 < M') (S : PolynomialRingsNs2078 M' w z wt u ι) (h : IsNcardAbsEqZeroPred z A) (T : Subalgebra ℂ (PolynomialRingsNs1660 D.X wt u))
    (hT : ConvexMeasureGenNs T) (hs : ∀ j, ConvexMeasureNs736 D.X wt u (mvpolyPolyDef_42 ι (A j)) ∈ T) : ∀ x, x ∈ T := by
  refine gen T fun o => matrix_linear_mem_of_mvpoly_poly_lem_196 (a := 1) (k := wt o) S.x ((one_mul (wt o)).symm ▸ isWeightedHomogeneous_X ℂ wt o) ?_ hT fun i =>
    matrix_linear_mem_of_mvpoly_poly_lem_196 (a := 1) (k := 1) (fun j => S.mvpolyPolyDef_42 (A j)) (S.x i) ?_ hT hs
  · simpa only [eval_X, S.eq] using E.int M' _ _ M0 (S.polynomial_rings_iff_lem_218 o)
  · simpa only [eval_X, S.eq, sum_exists_lem_62] using h i
variable (c : MatrixLinearNs1998 D β cd) (E : CoreArithmeticNs40 D M w z Δ)
include c E
theorem MatrixLinearNs1998.witt_subspace_eq_lem_6 {M' : ℕ} (S : PolynomialRingsNs2078 M' w z wt u ι) (hd : PolynomialRingsLemmasNs D.X wt u (deriv_eq_zero_lem D) Y)
    (h : ∀ T, ConvexMeasureGenNs T → (∀ j, ConvexMeasureNs736 D.X wt u (mvpolyPolyDef_42 ι (A j)) ∈ T) → ∀ x, x ∈ T) {f : MvPolynomial σ ℂ} {k : ℕ}
    (hf : IsWeightedHomogeneous wt f k) : ∃ n ≤ Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D, ∃ H, CoreArithmeticNs2062 k n H ∧
      (∀ F, ConvexMeasureNs736 D.X wt u (aeval (fun o : Option _ => o.elim f fun j => mvpolyPolyDef_42 ι (A j)) F) = 0 ↔ H ∣ F) ∧
      (∀ j F, IsWeightedHomogeneous (core_arithmetic_eq_lem_20546 k) F j →
        ((∀ y ∈ D.X, eval (fun o : Option _ => o.elim (eval (u y) f) (coreArithmeticDef_2880 z A y)) F = 0) ↔ H ∣ F)) ∧
      ∀ p, eval p H = 0 → ∃ v ∈ MatrixLinearNs332 D.X wt u, eval v f = p none ∧ ∀ j, ∑ i, A j i * v (ι i) = p (some j) := by
  have := c.matrix_linear_prop_of_mvpoly_poly_lem_2 S.polynomial_rings_iff_lem_218
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := E.core_arithmetic_eq_lem_19028 β c.bs _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  have hg : ∀ o : Option (Fin (deriv_eq_zero_lem D + 1)), IsWeightedHomogeneous wt (o.elim f fun j => mvpolyPolyDef_42 ι (A j)) (core_arithmetic_eq_lem_20546 k o) := fun o => by
    cases o
    exacts [hf, S.mvpolyPolyDef_42 _]
  obtain ⟨-, n, n1, H, h1, h2⟩ := PolynomialRingsNs1568.A.witt_subspace_eq_lem_6 hd _ ((ideal_iff_of_mvpoly_poly_lem_4 fun j => S.x (J j)).2 (by
    simpa only [eval_X, S.eq] using c.propIndicator (fun j => (E.polynomial_rings_iff_lem_218 (J j)).1.1) CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 matrix_eq_zero_lem_168)) k _ hg h
  refine ⟨n, n1, H, h1, h2, fun j F hF => ?_, fun p hp => ?_⟩
  · rw [← h2, mvpoly_poly_weighted_homog_iff_lem_2 (ArtinGaloisNs3004.matrix_linear_eq_of_matrix_lem hg hF)]
    refine forall₂_congr fun y _ => Eq.congr_left ((congrArg (fun x => eval x F) (funext fun o => ?_)).trans (sum_exists_of_mvpoly_poly_lem_4 _ _ F).symm)
    cases o <;> simp only [Option.elim, sum_exists_lem_62, S.eq]
  · obtain ⟨v, v1, v2⟩ := up _ (fun T hT hs => h T hT fun j => hs (some j)) p fun F hF => by
      obtain ⟨G, rfl⟩ := (h2 F).1 hF
      rw [map_mul, hp, zero_mul]
    exact ⟨v, v1, v2 none, fun j => (sum_exists_lem_62 _ _).symm.trans (v2 (some j))⟩
theorem MatrixLinearNs1998.artin_galois_mem_lem_526 (h : ∀ T, ConvexMeasureGenNs T → (∀ j, ConvexMeasureNs736 D.X 1 z (mvpolyPolyDef_42 id (A j)) ∈ T) → ∀ x, x ∈ T) : IsNcardAbsEqZeroPred z A := by
  intro i
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.witt_subspace_eq_lem_6 E (witt_subspace_eq_lem_2858 E) (deg_ne_lem E E.pos.2.1 E.pos.2.2.2.1 (witt_subspace_eq_lem_2858 E).polynomial_rings_iff_lem_218 le_rfl) h ((witt_subspace_eq_lem_2858 E).x i)
  exact h1.int (by simpa using (h2 _ H h1.hom).2 dvd_rfl)
theorem MatrixLinearNs1998.witt_subspace_exists_lem_176 : ∃ A, IsNcardAbsEqZeroPred z A := by
  have := c.matrix_linear_prop_of_mvpoly_poly_lem_2 (witt_subspace_eq_lem_2858 E).polynomial_rings_iff_lem_218
  have e : ∀ (N : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℤ) j, ConvexMeasureNs736 D.X 1 z (mvpolyPolyDef_42 id fun i => N j i) = mvpoly_poly_le_of_submodule_lem N (fun i => ConvexMeasureNs736 D.X 1 z (X i)) j :=
    fun N j => by simp [mvpolyPolyDef_42, mvpoly_poly_le_of_submodule_lem]
  obtain ⟨N, -, h⟩ := proj (τ := Fin (deriv_eq_zero_lem D + 1)) (fun i => ConvexMeasureNs736 D.X 1 z (X i)) _ (fun N i => by
    obtain ⟨F, linear_recurrence_eq_lem_96, f1, -, f2⟩ := count_2 (deg_ne_lem E E.pos.2.1 E.pos.2.2.2.1 (witt_subspace_eq_lem_2858 E).polynomial_rings_iff_lem_218 le_rfl) 1
      (fun o => o.elim (X i) fun j => mvpolyPolyDef_42 id fun i => N j i) fun o => by
        cases o
        exacts [(witt_subspace_eq_lem_2858 E).x i, (witt_subspace_eq_lem_2858 E).mvpolyPolyDef_42 _]
    rw [show (fun o : Option (Fin (deriv_eq_zero_lem D + 1)) => o.elim 1 fun _ => 1) = 1 from funext fun o => by cases o <;> rfl] at f1
    exact ⟨F, linear_recurrence_eq_lem_96, f1, by simpa only [e] using matrix_linear_eq_zero_of_mvpoly_poly_lem_64 _ (surj_iff_of_mvpoly_poly_lem.2 f2)⟩) Finset.univ
  exact ⟨fun j i => N j i, c.artin_galois_mem_lem_526 E fun T hT hs => gen T fun i => h T hT (fun j => e N j ▸ hs j) i (Finset.mem_univ i)⟩
theorem MatrixLinearNs1998.witt_subspace_ne_zero_of_mvpoly_poly_lem_8 (hY : Δ * M ^ D.n ^ 2 * w ^ deriv_eq_zero_lem D ≤ Y) (h : IsNcardAbsEqZeroPred z A) : ∃ q : MvPolynomial (Fin (deriv_eq_zero_lem D + 1) × Fin r) ℂ,
    eval A.uncurry q ≠ 0 ∧ q.totalDegree ≤ Y * (r * (Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D) + 1 + 1) ^ deriv_eq_zero_lem D * 1 ∧
      ∀ A' : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ, eval A'.uncurry q ≠ 0 → IsNcardAbsEqZeroPred z A' := by
  have := c.matrix_linear_prop_of_mvpoly_poly_lem_2 (witt_subspace_eq_lem_2858 E).polynomial_rings_iff_lem_218
  have hd := deg_ne_lem E E.pos.2.1 E.pos.2.2.2.1 (witt_subspace_eq_lem_2858 E).polynomial_rings_iff_lem_218 hY
  have h1 : ∀ i, ConvexMeasureNs736 D.X 1 z (X i) ^ (Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D) ∈ Ideal.span (Set.range fun j => ConvexMeasureNs736 D.X 1 z (mvpolyPolyDef_42 id (A j))) := fun i => by
    obtain ⟨n, n1, H, h1, h2, -⟩ := c.witt_subspace_eq_lem_6 E (witt_subspace_eq_lem_2858 E) hd (witt_subspace_mem_lem_432 E E.pos.2.1 (witt_subspace_eq_lem_2858 E) h) ((witt_subspace_eq_lem_2858 E).x i)
    exact Ideal.pow_mem_of_pow_mem _ (h1.tensorPower one_pos _ _ (matrix_linear_eq_zero_of_mvpoly_poly_lem_64 _ ((h2 H).2 dvd_rfl))) n1
  generalize Y * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D = n at h1
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := val_lt_lem_294 hd (fun a j => mvpolyPolyDef_42 id (a.curry j)) (fun _ => 1) (fun _ _ => (witt_subspace_eq_lem_2858 E).mvpolyPolyDef_42 _) 1 (fun y _ j =>
    ⟨mvpolyPolyDef_42 (Prod.mk j) (z y), (mvpoly_poly_weighted_homog_eq_lem_14 _ _).totalDegree_le, fun a => by simp [sum_exists_lem_62, mul_comm]⟩) (r * n + 1) (fun _ => by omega)
    A.uncurry (sum_le_of_card_lem_18 _ n _ h1 (by simp))
  exact ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, fun A' h' => c.artin_galois_mem_lem_526 E (matrix_linear_eq_lem_8706 (g := fun j => mvpolyPolyDef_42 id (A' j)) (fun _ => (witt_subspace_eq_lem_2858 E).mvpolyPolyDef_42 _) (r * n) (matrix_linear_ne_zero_lem_334 A'.uncurry h'))⟩
theorem MatrixLinearNs1998.witt_subspace_eq_lem_1128 (hy : y ∈ D.X) (a : Fin r → ℂ) (ha : a ⬝ᵥ z y = 1) : ∃ l : Fin (deriv_eq_zero_lem D) → Fin r → ℂ,
    IsNcardAbsEqZeroPred z (Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a) := by
  have := c.matrix_linear_prop_of_mvpoly_poly_lem_2 (witt_subspace_eq_lem_2858 E).polynomial_rings_iff_lem_218
  obtain ⟨A, hA⟩ := c.witt_subspace_exists_lem_176 E
  have h0 := witt_subspace_mem_lem_432 E E.pos.2.1 (witt_subspace_eq_lem_2858 E) hA
  obtain ⟨n, -, H, h1, h2, -⟩ := c.witt_subspace_eq_lem_6 E (witt_subspace_eq_lem_2858 E) (deg_ne_lem E E.pos.2.1 E.pos.2.2.2.1 (witt_subspace_eq_lem_2858 E).polynomial_rings_iff_lem_218 le_rfl) h0 ((witt_subspace_eq_lem_2858 E).mvpolyPolyDef_42 a)
  obtain ⟨p, -, hp⟩ := measurableDef_6 _ (mul_ne_zero (X_ne_zero 0) (coeff_ne_zero_of_mvpoly_poly_lem_8
    (fun e => h1.mon.ne_zero (by rw [e, map_zero])) h2 fun e => by
      have := (mvpoly_poly_weighted_homog_iff_lem_2 ((witt_subspace_eq_lem_2858 E).mvpolyPolyDef_42 a)).1 e y hy
      rw [sum_exists_lem_62] at this
      exact one_ne_zero (ha.symm.trans this)))
  generalize (fun i => (p i : ℂ)) = x at hp
  rw [map_mul, eval_X, coeff_eq_of_mvpoly_poly_lem_272] at hp
  let L : (Fin r → ℂ) →ₗ[ℂ] PolynomialRingsNs1660 D.X 1 z := Fintype.linearCombination ℂ fun i => ConvexMeasureNs736 D.X 1 z (X i)
  have hL : ∀ a, ConvexMeasureNs736 D.X 1 z (mvpolyPolyDef_42 id a) = L a := fun a => by simp [mvpolyPolyDef_42, L, Fintype.linearCombination_apply, ← smul_eq_C_mul]
  have h3 := h1.hom
  rw [show core_arithmetic_eq_lem_20546 1 = 1 from funext fun o => by cases o <;> rfl] at h3
  refine ⟨fun j => x 0 • A j.succ - x j.succ • A 0, c.artin_galois_mem_lem_526 E fun T hT hs => h0 T hT ?_⟩
  simp only [hL] at hs ⊢
  have h4 : ∀ j, x 0 • L (A j) - x j • L (A 0) ∈ T := fun j => by
    cases j using Fin.cases with
    | zero => simp
    | succ j => simpa using T.add_mem (hs j.succ) (T.smul_mem (hs 0) ((x 0 • A j.succ - x j.succ • A 0) ⬝ᵥ z y))
  have h5 : L (A 0) ∈ T := by
    refine mvpoly_poly_eq_lem h3 _ (right_ne_zero_of_mul hp) T hT (fun o => o.elim (x 0 • L a) fun j => x 0 • L (A j) - x j • L (A 0))
      (fun o => by cases o; exacts [T.smul_mem (hs 0) _, h4 _]) _ ?_
    have core_arithmetic_eq_lem_23628 := ArtinGaloisNs3004.artin_galois_le_lem_3452 (algebraMap ℂ _) h3 (algebraMap ℂ _ (x 0)) fun o : Option _ =>
      ConvexMeasureNs736 D.X 1 z (o.elim (mvpolyPolyDef_42 id a) fun j => mvpolyPolyDef_42 id (A j))
    rw [← aeval_def, ← aeval_def, ← comp_aeval_apply, (h2 H).2 dvd_rfl, mul_zero] at core_arithmetic_eq_lem_23628
    refine Eq.trans (congrArg (fun x => aeval x H) (funext fun o => ?_)) core_arithmetic_eq_lem_23628
    cases o <;> simp [hL, Algebra.smul_def]
  exact fun j => mvpoly_poly_ne_zero_lem_300 T (c := x 0) (left_ne_zero_of_mul hp) (by simpa using T.add_mem (h4 j) (T.smul_mem h5 (x j)))
set_option maxHeartbeats 800000 in
theorem MatrixLinearNs1998.witt_subspace_exists_lem_70 (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (sd : IsDiffOnDiffDerivNeZeroPred) (hy : y ∈ D.X) : ∃ A, IsNcardAbsEqZeroPred z A ∧ coreArithmeticDef_2880 z A y = Fin.cons 1 0 ∧ IsCompactNormExistsPred2 M z 1 (coreArithmeticDef_2880 z A · 0) ∧
    ∀ x ∈ D.X, (∀ j : Fin (deriv_eq_zero_lem D), coreArithmeticDef_2880 z A x j.succ = 0) → coreArithmeticDef_2880 z A x 0 ≠ 0 → deriv_dvd_lem D β (coreArithmeticDef_2880 z A) x ≠ 0 := by
  obtain ⟨a, ha, hd⟩ : ∃ a : Fin r → ℂ, a ⬝ᵥ z y = 1 ∧ IsCompactNormExistsPred2 M z 1 fun x => a ⬝ᵥ z x := by
    obtain ⟨a, h1, h2⟩ := E.core_arithmetic_eq_zero_lem_48 y hy
    refine ⟨(a ⬝ᵥ z y)⁻¹ • a, by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ h1], fun ε ε0 => ?_⟩
    obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h2 _ (mul_pos (norm_pos_iff.2 h1) ε0)
    refine ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, fun x hx => ?_⟩
    beta_reduce
    rw [smul_dotProduct, norm_smul, norm_inv, pow_one, inv_mul_le_iff₀ (norm_pos_iff.2 h1), ← mul_assoc]
    exact linear_recurrence_eq_lem_320 x hx
  have core_arithmetic_eq_lem_5790 := fun i => (E.polynomial_rings_iff_lem_218 i).1.1
  let B : (Fin (deriv_eq_zero_lem D) → Fin r → ℂ) → Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ := fun l => Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a
  let ζ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ := fun x => z x - (a ⬝ᵥ z x) • z y
  have e1 : ∀ l x (j : Fin (deriv_eq_zero_lem D)), coreArithmeticDef_2880 z (B l) x j.succ = ∑ i, l j i * ζ x i := fun l x j => by
    show (l j - (l j ⬝ᵥ z y) • a) ⬝ᵥ z x = l j ⬝ᵥ (z x - (a ⬝ᵥ z x) • z y)
    rw [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have h_step_hyp_2982 : ∀ i, D.ComplexAnalyticNs154 (ζ · i) := fun i => (submoduleMatrixDef D).sub_mem (core_arithmetic_eq_lem_5790 i) ((submoduleMatrixDef D).mul_mem (witt_subspace_eq_lem_2006 E (B 0) 0).1.1 ((submoduleMatrixDef D).algebraMap_mem _))
  have h_step_hyp_12262 : ζ y = 0 := by simp [ζ, ha]
  have tensorKronecker : ∀ l, ∀ x ∈ D.X, (∀ j : Fin (deriv_eq_zero_lem D), coreArithmeticDef_2880 z (B l) x j.succ = 0) → coreArithmeticDef_2880 z (B l) x 0 ≠ 0 →
      (∀ ξ, of l *ᵥ fderiv ℂ (fun v => ζ (IsConvexMeasureExistsPred2 D β v)) (cd x) ξ = 0 → ξ = 0) → deriv_dvd_lem D β (coreArithmeticDef_2880 z (B l)) x ≠ 0 := fun l x hx h1 h2 h3 => by
    refine (sum_iff_lem_54 _ _).2 fun t ξ h => ?_
    have h4 := h3 ξ (funext fun j => by
      have := h j.succ
      simp only [h1, zero_mul, zero_add] at this
      simp only [e1, c.sum_eq_lem_1786 h_step_hyp_2982 _ hx, Finset.sum_mul, mul_assoc] at this
      simpa only [mulVec, dotProduct, of_apply, c.deriv_sum_eq_lem_18 h_step_hyp_2982 hx, Finset.mul_sum, Pi.zero_apply] using Finset.sum_comm.trans this)
    exact ⟨by simpa [h4, h2] using h 0, h4⟩
  have AbelianHeightsNs314 : ∀ j i, Differentiable ℂ fun l => B l j i := fun j i => by
    cases j using Fin.cases <;> simp only [B, Fin.cons_zero, Fin.cons_succ, dotProduct] <;> fun_prop
  obtain ⟨l₀, h0⟩ := c.witt_subspace_eq_lem_1128 E hy a ha
  obtain ⟨q, witt_subspace_eq_lem_336, -, core_arithmetic_exists_lem_182⟩ := c.witt_subspace_ne_zero_of_mvpoly_poly_lem_8 E le_rfl h0
  obtain ⟨l₁, h1⟩ : ∃ l, deriv_dvd_lem D β (coreArithmeticDef_2880 z (B l)) y ≠ 0 := by
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := E.core_arithmetic_eq_lem_19028 β c.bs y hy
    obtain ⟨g, hg⟩ := (fderiv ℂ (fun v => ζ (IsConvexMeasureExistsPred2 D β v)) (cd y)).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun ξ h => ((sum_iff_lem_54 _ _).1 matrix_eq_zero_lem_168 (-∑ i, matrix_eq_lem_36 D (β i) (coreArithmeticDef_2880 z (B 0) · 0) y * ξ i) ξ fun j => by
        have h2 := (c.deriv_sum_eq_lem_18 h_step_hyp_2982 hy ξ (J j)).symm.trans (congrFun h (J j))
        have h3 : ∀ i, matrix_eq_lem_36 D (β i) (ζ · (J j)) y = matrix_eq_lem_36 D (β i) (z · (J j)) y - matrix_eq_lem_36 D (β i) (coreArithmeticDef_2880 z (B 0) · 0) y * z y (J j) := fun i =>
          (c.convex_measure_prop_lem_1812 (h_step_hyp_2982 _) hy i).unique ((c.convex_measure_prop_lem_1812 (core_arithmetic_eq_lem_5790 _) hy i).sub ((c.convex_measure_prop_lem_1812 (witt_subspace_eq_lem_2006 E (B 0) 0).1.1 hy i).mul_const _))
        simp only [h3, sub_mul, Finset.sum_sub_distrib, mul_right_comm _ (z y (J j)), ← Finset.sum_mul] at h2
        exact Eq.trans (by simp only [Function.comp]; ring) h2).2)
    exact ⟨LinearMap.toMatrix' g, tensorKronecker _ y hy (fun j => (e1 _ y j).trans (by simp [h_step_hyp_12262])) (ha.trans_ne one_ne_zero) fun ξ h =>
      (LinearMap.congr_fun hg ξ).symm.trans ((LinearMap.toMatrix'_mulVec g _).symm.trans h)⟩
  have d1 : Differentiable ℂ fun l => eval (B l).uncurry q := by
    simp only [eval_eq', Function.uncurry]
    fun_prop
  have d2 : Differentiable ℂ fun l => deriv_dvd_lem D β (coreArithmeticDef_2880 z (B l)) y := by
    simp only [c.prod_eq_of_sum_lem_24 core_arithmetic_eq_lem_5790 _ hy]
    fun_prop
  obtain ⟨l, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := (sd _ _ _ (fun v => ζ (IsConvexMeasureExistsPred2 D β v)) c.op (differentiableOn_pi.2 fun i => c.artin_galois_prop_lem_1672.1 (h_step_hyp_2982 i))).exists_mem_open
    ((isOpen_ne_fun d1.continuous continuous_const).inter (isOpen_ne_fun d2.continuous continuous_const)) (both d1 d2 witt_subspace_eq_lem_336 h1)
  refine ⟨B l, core_arithmetic_exists_lem_182 _ sqrtNormIntegralDef, funext fun j => ?_, hd, fun x hx h2 h3 => ?_⟩
  · cases j using Fin.cases
    exacts [ha, (e1 _ y _).trans (by simp [h_step_hyp_12262])]
  by_cases h4 : ζ x = 0
  · obtain ⟨γ, hγ, rfl⟩ := E.sep y hy x hx ⟨_, h3, sub_eq_zero.1 h4⟩
    rw [(witt_subspace_prop_lem_530 pr E c.bs _).2 γ hγ y hy]
    exact mul_ne_zero (pow_ne_zero _ (ne_zero_pow E.pos.2.2.2.1.ne' ((c.detDef_26 E hγ).1 y hy))) core_arithmetic_le_lem_1308
  · refine tensorKronecker l x hx h2 h3 (l1 _ (c.inv x hx).1 ?_ ?_) <;> simp only [(c.inv x hx).2]
    exacts [h4, funext fun j => (e1 l x j).symm.trans (h2 j)]

end PureShimura.PolynomialRingsNs1568.K
