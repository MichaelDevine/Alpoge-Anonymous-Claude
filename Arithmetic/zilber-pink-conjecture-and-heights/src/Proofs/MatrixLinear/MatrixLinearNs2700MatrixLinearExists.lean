import Proofs.MatrixLinear.MatrixLinearNs2700CombinatoricsGraphIff
import Proofs.PolynomialRings.MatrixLinearNs2700ArtinGalois8
import Proofs.PolynomialRings.PolynomialRingsNs882MatrixEq1302

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs2700
open PureShimura PureShimura.PolynomialRingsNs280 PureShimuraBounds.K MvPolynomial Matrix PureShimura.W.PolynomialRingsNs1122 PureShimura.PolynomialRingsNs1568.A PureShimura.PolynomialRingsNs1568.K PureShimura.CoreArithmeticNs3740.PolynomialRingsNs1004 PureShimura.CombinatoricsGraphNs1064.P
open W (Int CoreArithmeticNs146 deriv_eq_zero_lem)
open CoreArithmeticNs3740.MatrixLinearNs2322 (core_arithmetic_iff_lem_556)
variable {D : PolynomialRingsNs280} {M w r j h Δ N δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ}
  {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ}
theorem matrix_linear_exists_lem_1112 (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (m0 : 0 < M) (abelian_heights_eq_lem_2914 : 3 ∣ M) (hf : D.ArtinGaloisNs1316 M 0 f) : ∃ c, ∀ y ∈ D.X, f y = c := by
  obtain ⟨_, θ, _, b⟩ := poly_prop_of_coeff_lem_4 D M m0 abelian_heights_eq_lem_2914
  obtain ⟨k, -, hk⟩ := b.full
  obtain ⟨P, p, e⟩ := (hk 0 f).1 hf
  exact ⟨_, fun y m => by rw [e y m, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 p.totalDegree_le), eval_C]⟩
theorem IsMatrixLinearLePred76 {k : ℕ} (matrixDetMatrixDef_20 : ∀ n (f : _ → Fin n → ℂ), (∀ i, D.ArtinGaloisNs1316 M k (f · i)) → MatrixLinearNs1928 D f → n ≤ N) : ∃ n ≤ N, (∃ η : _ → Fin n → ℂ,
    (∀ i, D.ArtinGaloisNs1316 M k (η · i)) ∧ MatrixLinearNs1928 D η) ∧ ∀ η : _ → Fin n → ℂ, (∀ i, D.ArtinGaloisNs1316 M k (η · i)) → MatrixLinearNs1928 D η → ∀ f, D.ArtinGaloisNs1316 M k f →
      ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i := by
  classical
  let P := fun n => ∃ η : _ → Fin n → ℂ, (∀ i, D.ArtinGaloisNs1316 M k (η · i)) ∧ MatrixLinearNs1928 D η
  refine ⟨_, Nat.findGreatest_le (P := P) N, Nat.findGreatest_spec (P := P) N.zero_le ⟨fun _ => 0, (·.elim0), linearIndependent_empty_type⟩,
    fun η a b f hf => ?_⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := fun i (y : D.X) => η y i) (x := fun y => f y)).1 (by_contra fun n => by
    have p : P (_ + 1) := ⟨fun y => Fin.cons (f y) (η y), fun i => by cases i using Fin.cases; exacts [hf, a _], by
      unfold MatrixLinearNs1928
      convert LinearIndependent.finCons b n using 1
      funext i
      cases i using Fin.cases <;> rfl⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (p.elim fun g u => matrixDetMatrixDef_20 _ g u.1 u.2) p)
  exact ⟨c, fun y m => by simpa using (congrFun e ⟨y, m⟩).symm⟩
theorem MatrixLinearNs1250.wt (S : MatrixLinearNs1250 D M w z) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) {n : ℕ} {η : _ → Fin n → ℂ} (h0 : 0 < h) (a : ∀ i, D.ArtinGaloisNs1316 M (w * h) (η · i))
    (b : ∀ f, D.ArtinGaloisNs1316 M (w * h) f → ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i)
    (dec : ∀ j f, D.ArtinGaloisNs1316 M (w * j) f → ∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.ArtinGaloisNs1316 M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) :
    AbelianHeightsNs16.ConvexMeasureNs1494 D M η (w * h) := by
  have p1 : ∀ f, D.ArtinGaloisNs1316 M (w * h) f → ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous 1 ∧ ∀ y ∈ D.X, f y = eval (η y) P := fun f hf =>
    (b f hf).elim fun c e => ⟨_, polynomial_rings_eq_lem_7448 (fun p : Unit × _ => c p.2) (), fun y m => (e y m).trans (mvpoly_poly_eq_lem_1494 (fun p : Unit × _ => c p.2) (η y) ()).symm⟩
  have k : ∀ d ≤ h, ∀ φ, D.ArtinGaloisNs1316 M (w * d) φ → ∀ i (c : MvPolynomial (Fin r) ℂ), c.IsHomogeneous (h - d + h * i) →
      ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1) ∧ ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P := fun d l φ q i => by
    induction i with
    | zero => exact fun c u => p1 _ (by simpa only [← mul_add, mul_zero, add_zero, Nat.sub_add_cancel l] using witt_subspace_eq_lem_688 (S.ev u) q)
    | succ i ih =>
      intro c u
      rw [← mem_homogeneousSubmodule, mul_add_one, ← add_assoc, ← homogeneousSubmodule_one_pow, pow_add, homogeneousSubmodule_one_pow,
        homogeneousSubmodule_one_pow] at u
      refine Submodule.mul_induction_on (C := fun c => ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1 + 1) ∧
        ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P) u (fun c u c' u' => ?_) fun c c' ⟨P, u, v⟩ ⟨P', u', v'⟩ =>
          ⟨_, u.add u', fun y m => by rw [map_add, add_mul, v y m, v' y m, map_add]⟩
      obtain ⟨⟨P, u, v⟩, P', u', v'⟩ := And.intro (ih c u) (p1 _ (S.ev u'))
      exact ⟨_, u.mul u', fun y m => by rw [map_mul, mul_right_comm, v y m, map_mul, ← v' y m]⟩
  refine ⟨Nat.mul_pos S.polynomial_rings_lt_lem_158 h0, fun j f => ⟨fun hf => ?_, fun ⟨P, p, e⟩ => witt_subspace_eq_lem_792 (witt_subspace_eq_of_mvpoly_poly_lem_6 (wt := 1) (by simpa using a) p) e⟩⟩
  obtain _ | j := j
  · exact (matrix_linear_exists_lem_1112 poly_prop_of_coeff_lem_4 S.m0 S.abelian_heights_eq_lem_2914 hf).elim fun c e => ⟨C c, isHomogeneous_C _ c, fun y m => (e y m).trans (eval_C c).symm⟩
  obtain ⟨m, d, c, φ, e1, e2⟩ := dec _ f (mul_assoc w h _ ▸ hf)
  choose P u v using fun t => k _ (e1 t).1 _ (e1 t).2.2 j _ (by
    convert (e1 t).2.1 using 1
    have := (e1 t).1
    rw [mul_add_one]; omega)
  exact ⟨_, IsHomogeneous.sum Finset.univ P _ fun t _ => u t, fun y m => by simp only [e2 y m, v _ y m, map_sum]⟩
variable (c : MatrixLinearNs1998 D β cd)
include c
theorem MatrixLinearNs1250.coeff_tot_deg_le_of_abs_lem (S : MatrixLinearNs1250 D M w z) {A₀ : Matrix (Fin (deriv_eq_zero_lem D + 1)) (Fin r) ℂ} (ind : CoreArithmeticNs146 D.X fun y => A₀ *ᵥ z y)
    (it : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → Int D.X Set.univ k f fun y => A₀ *ᵥ z y) (hf : D.ArtinGaloisNs1316 M (w * j) f)
    (dg : PolynomialRingsLemmasNs D.X (core_arithmetic_eq_lem_20546 j) (fun y o => o.elim (f y) (z y)) (deriv_eq_zero_lem D) Δ) : ∃ n ≤ Δ * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D, ∃ p : ℕ → MvPolynomial (Fin r) ℂ,
      (∀ i, (p i).IsHomogeneous ((n - i) * j)) ∧ ∀ y ∈ D.X, f y ^ n + ∑ i : Fin n, eval (z y) (p i) * f y ^ (i : ℕ) = 0 := by
  have IsMatrixSumEqPred2 := S.IsMatrixSumEqPred2 hf
  have := c.matrix_linear_prop_of_mvpoly_poly_lem_2 IsMatrixSumEqPred2.polynomial_rings_iff_lem_218
  let g : Fin (deriv_eq_zero_lem D + 1) → MvPolynomial (Option (Fin r)) ℂ := fun o => ∑ i, C (A₀ o i) * X (some i)
  have g1 : ∀ o, IsWeightedHomogeneous (core_arithmetic_eq_lem_20546 j) (g o) 1 := fun o => IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    (isWeightedHomogeneous_C _ _).mul (isWeightedHomogeneous_X ℂ _ (some i))
  have g2 : (fun y o => eval (fun o : Option _ => o.elim (f y) (z y)) (g o)) = fun y => A₀ *ᵥ z y := by
    funext y o; simp [g, mulVec, dotProduct]
  obtain ⟨-, n, n1, H, mvpolyPolyDef_182, val_iff_lem_160⟩ := witt_subspace_eq_lem_6 dg _ ((ideal_iff_of_mvpoly_poly_lem_4 g1).2 (g2 ▸ ind)) j (fun o => o.elim (X none) g)
    (fun o => by cases o; exacts [isWeightedHomogeneous_X ℂ _ none, g1 _]) fun T t s => gen T fun o =>
      matrix_linear_mem_of_mvpoly_poly_lem_196 (a := 1) (k := core_arithmetic_eq_lem_20546 j o) g1 ((one_mul (core_arithmetic_eq_lem_20546 j o)).symm ▸ isWeightedHomogeneous_X ℂ _ o) (by
        rw [g2]; simpa only [eval_X] using it _ _ (IsMatrixSumEqPred2.polynomial_rings_iff_lem_218 o)) t s
  refine ⟨n, n1, fun i => aeval (L fun p => A₀ p.1 p.2) ((optionEquivLeft ℂ _ H).coeff i), fun i => polynomial_rings_eq_of_mvpoly_poly_lem_730 _ (mvpolyPolyDef_182.co i), fun y m => ?_⟩
  have := (mvpoly_poly_nat_deg_le_lem_56 H _).trans ((sum_exists_of_mvpoly_poly_lem_4 _ _ H).symm.trans (cont_iff_lem.1 ((val_iff_lem_160 H).2 dvd_rfl) (fun o : Option _ => o.elim (f y) (z y)) ⟨y, m, 1, by simp⟩))
  rw [coreArithmeticDef_62, Polynomial.eval_map, mvpolyPolyDef_182.mon.as_sum, mvpolyPolyDef_182.deg, show _ ∘ some = _ from congrFun g2 y, Finset.sum_range] at this
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Option.elim, eval_X] at this
  simp only [mvpoly_poly_eq_lem_320]
  exact this
theorem core_arithmetic_prop_lem_2 {g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (a : D.ComplexAnalyticNs154 f) (b : D.ComplexAnalyticNs154 g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, g y ≠ 0 → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  exact (c.schemes_curves_eq_zero_of_diff_on_diff_lem a b fun y m => mul_eq_zero.2 (or_iff_not_imp_right.2 (e y m))).resolve_right fun k => n.elim fun y m => m.2 (k y m.1)
theorem MatrixLinearNs1250.matrix_linear_exists_lem_1514 (S : MatrixLinearNs1250 D M w z) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (sum_le_lem_556 : MatrixLinearNs1676.IsDiffContNormExistsPred) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (f1 : MatrixLinearNs1676.IsMatrixNormExistsPred) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {B m : ℕ}
    (Q : CoreArithmeticNs842 F D B) (coreArithmeticDef_2210 : M ≤ B) (m0 : 0 < m) (m1 : m ≤ B) (abelianHeightsDef_260 : w ≤ F^[4] B) (r1 : r ≤ F^[4] B) (va : Val F^[9] D B z) :
    ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ IsCombinatoricsGraphLePred60 F B ∧ SchemesCurvesStruct258 D M w η ∧ Val (IsCombinatoricsGraphLePred60 F) D B η := by
  classical
  have abs_lt_lem_418 := Q.sd.1
  have up : ∀ j B', B ≤ B' → B ≤ F^[j] B' := fun j B' b => b.trans (polynomial_rings_le_lem_860 g j.zero_le B')
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g abs_lt_lem_418) w 4 := ⟨abelianHeightsDef_260⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g abs_lt_lem_418) M 0 := ⟨coreArithmeticDef_2210⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g abs_lt_lem_418) m 0 := ⟨m1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g abs_lt_lem_418) D.n 0 := ⟨Q.sd.2.1.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g abs_lt_lem_418) (deriv_eq_zero_lem D) 0 := ⟨MatrixLinearNs1676.MatrixLinearNs2118.finrank_submodule_le_lem_8.trans Q.sd.2.1.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g abs_lt_lem_418) (F (F^[2] B)) 3 := ⟨le_rfl⟩
  have CombinatoricsGraphNs392 := MatrixLinearNs1676.MatrixLinearNs2118.polynomial_rings_prop_lem_952 (D := D) S.m0 S.abelian_heights_eq_lem_2914
  have matrixDetMatrixDef_20 := fun k n (f : _ → Fin n → ℂ) (a : ∀ i, D.ArtinGaloisNs1316 M k (f · i)) =>
    Q.dim _ (up 2 B le_rfl) _ k n f (core_arithmetic_le_lem_1238 CombinatoricsGraphNs392 (absDef (coreArithmeticDef_1832 g abs_lt_lem_418) _ 2)) fun i => core_arithmetic_iff_lem_556.2 (a i)
  have dg : ∀ (σ : Type) wt (u : _ → σ → ℂ), (∀ o, D.ArtinGaloisNs1316 M (w * wt o) (u · o)) → PolynomialRingsLemmasNs D.X wt u (deriv_eq_zero_lem D) (F (F^[2] B) * w ^ deriv_eq_zero_lem D) :=
    fun σ wt u a j n P p q => (matrixDetMatrixDef_20 _ n (fun y i => eval (u y) (P i)) (fun i => witt_subspace_eq_of_mvpoly_poly_lem_6 a (p i)) q).trans (by
      rw [mul_assoc, ← mul_pow, mul_add_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left S.polynomial_rings_lt_lem_158 _) _))
  obtain ⟨A₀, ind, it⟩ := f1 D M w r z S.m0 S.abelian_heights_eq_lem_2914 S.polynomial_rings_lt_lem_158 S.polynomial_rings_iff_lem_218 S.IsMvpolyPolyCardExistsPred10
  replace it := fun k f (a : D.ArtinGaloisNs1316 M (w * k) f) => it _ _ k f CombinatoricsGraphNs392 (core_arithmetic_iff_lem_556.2 a)
  obtain ⟨δ, 𝒟, h_step_hyp_59176, d1, d0, nm⟩ := MatrixLinearNs1586.matrix_linear_eq_lem_13368 _ _ _ _ D.X z (fun j j' P P' a b e => c.schemes_curves_eq_zero_of_diff_on_diff_lem (S.ev a).1.1 (S.ev b).1.1 fun y m =>
    (map_mul _ _ _).symm.trans (e y m)) (dg _ 1 z (by simpa using S.polynomial_rings_iff_lem_218)) ⟨A₀, ind⟩
  have eq := fun j f (a : D.ArtinGaloisNs1316 M (w * j) f) => S.coeff_tot_deg_le_of_abs_lem c ind it a (dg _ _ _ (S.IsMatrixSumEqPred2 a).polynomial_rings_iff_lem_218)
  have val_fld_6070 : CoreArithmeticNs1070 (coreArithmeticDef_1832 g abs_lt_lem_418) (F (F^[2] B) * w ^ deriv_eq_zero_lem D * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D) 7 := ⟨absDef _ _ 7⟩
  beta_reduce at nm
  generalize F (F^[2] B) * w ^ deriv_eq_zero_lem D * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D = n₀ at val_fld_6070 eq nm h_step_hyp_59176
  have h_le_hyp_20 : CoreArithmeticNs1070 (coreArithmeticDef_1832 g abs_lt_lem_418) ((ack 5)^[8] (n₀ + deriv_eq_zero_lem D + 16)) 10 := ⟨((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y
    (by omega : 5 ≤ 6)) 8 _).trans ((core_arithmetic_le_lem_4240 (by omega : 8 ≤ 9) _).trans ((g.le _).trans ((g.mono (absDef (coreArithmeticDef_1832 g abs_lt_lem_418) _ 9)).trans ((coreArithmeticDef_1832 g abs_lt_lem_418).computable_eq_lem_30 9).ge)))⟩
  generalize (ack 5)^[8] (n₀ + deriv_eq_zero_lem D + 16) = N₀ at h_le_hyp_20 nm
  obtain ⟨h, hh⟩ : ∃ h, h = m * (N₀ + 1) := ⟨_, rfl⟩
  have h1 : N₀ < h := hh ▸ Nat.le_mul_of_pos_left _ m0
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g abs_lt_lem_418) h 12 := ⟨hh ▸ absDef _ _ 12⟩
  have dec : ∀ j f, D.ArtinGaloisNs1316 M (w * j) f → (∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.ArtinGaloisNs1316 M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) ∧
      ∃ R : MvPolynomial (Fin r) ℂ, R.IsHomogeneous (δ + j) ∧ ∀ y ∈ D.X, eval (z y) R = f y * eval (z y) 𝒟 := fun j f a => by
    obtain ⟨i, P, P', p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := S.artin_galois_prop_of_mvpoly_poly_lem_186 c poly_prop_of_coeff_lem_4 (fun k f a => matrix_linear_eq_of_matrix_lem_730 (it k f a)) a
    obtain ⟨m, d, e, R, e1, e2⟩ := nm j f i P P' (matrix_linear_eq_of_matrix_lem_730 (it j f a)) p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512
    choose φ matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 using fun t => S.matrixLinearDef_1116 c cn h_step_hyp_5834 sum_le_lem_556 (e1 t).2.2.2.1 d1 d0 (e1 t).2.2.2.2
    have matrix_linear_eq_lem_8308 : D.ComplexAnalyticNs154 fun y => f y - ∑ t, eval (z y) (e t) * φ t y := (submoduleMatrixDef D).sub_mem a.1.1
      (artin_galois_lt_of_sum_lem _ fun t => (witt_subspace_eq_lem_688 (S.ev (e1 t).2.2.1) (matrix_linear_eq_lem_9940 t)).1).1
    have core_arithmetic_eq_lem_18972 := fun y m => sub_eq_zero.1 (core_arithmetic_prop_lem_2 c matrix_linear_eq_lem_8308 (S.ev d1).1.1 d0 (fun y m n => (mul_eq_zero.1 (core_arithmetic_prop_lem_2 c ((submoduleMatrixDef D).mul_mem matrix_linear_eq_lem_8308 (S.ev d1).1.1)
      (S.ev p2).1.1 core_arithmetic_ne_zero_lem_70 (fun y m n => by
        simp only [Pi.mul_apply, sub_mul, e2 y m n, Finset.sum_mul, matrix_linear_eq_lem_662 _ y m, mul_assoc, sub_self]) y m)).resolve_right n) y m)
    refine ⟨⟨m, d, e, φ, fun t => ⟨(e1 t).1.trans h1.le, (e1 t).2.2.1, matrix_linear_eq_lem_9940 t⟩, core_arithmetic_eq_lem_18972⟩, ∑ t, e t * R t, IsHomogeneous.sum _ _ _ fun t _ => ?_,
      fun y m => by simp only [map_sum, map_mul, core_arithmetic_eq_lem_18972 y m, Finset.sum_mul, matrix_linear_eq_lem_662 _ y m, mul_assoc]⟩
    convert (e1 t).2.2.1.mul (e1 t).2.2.2.1 using 1
    have := (e1 t).2.1
    omega
  obtain ⟨r₀, r2, ⟨h_eq_hyp_66, a1, a2⟩, sp⟩ := IsMatrixLinearLePred76 (matrixDetMatrixDef_20 (w * h))
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g abs_lt_lem_418) r₀ 16 := ⟨r2.trans (absDef _ _ 16)⟩
  choose n n1 p p1 p2 using fun t => eq h _ (a1 t)
  choose R ArtinGaloisNs1956 ArtinGaloisNs2232 using fun t => (dec h _ (a1 t)).2
  obtain ⟨N, hN⟩ : ∃ N, N = (n₀ + h + 1) * (n₀ + 1) := ⟨_, rfl⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g abs_lt_lem_418) N 15 := ⟨hN ▸ absDef _ _ 15⟩
  have WittSubspaceWeightNs10 : ∀ t, (δ + h) * n t + (δ + h) + n t < N := fun t => by
    nlinarith [Nat.mul_le_mul (Nat.add_le_add_right h_step_hyp_59176 h) (n1 t), n1 t]
  have N2 : δ + h < N := by nlinarith [Nat.zero_le ((n₀ + h + 1) * n₀)]
  have l : ∀ t, n t ≤ N := fun t => by have := WittSubspaceWeightNs10 t; omega
  obtain ⟨u₁, u1⟩ := mvpoly_poly_coeff_eq_lem_74 (N := N) d1 (by omega)
  choose tensorLiouvilleDef_56 core_arithmetic_eq_lem_20322 using fun t => mvpoly_poly_coeff_eq_lem_74 (ArtinGaloisNs1956 t) N2
  choose u₃ wittMvpolyPolyDef_84 using fun t (i : Fin N) => mvpoly_poly_coeff_eq_lem_74 (N := N) (p1 t i) (by
    nlinarith [WittSubspaceWeightNs10 t, Nat.mul_le_mul_right h (Nat.sub_le (n t) i), Nat.zero_le (δ * n t)])
  choose s s0 s1 using fun y : {y // CoreArithmeticNs782 D (F (F^[16] B)) y} => (va _ ((up 16 B le_rfl).trans (abs_eq_lem_1510 g _)) y y.2).2
  have IsSchemesCurvesNeZeroPred10 : ∀ j ≤ N, ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j → ((∀ y : D.X, eval (z y) P = 0) ↔ ∀ y, eval (s y • z y) P = 0) :=
    fun j l P a => ⟨fun e y => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 a, e ⟨y, y.2.1.1⟩, mul_zero], fun e y => Q.core_arithmetic_eq_lem_9302 _ (up 16 B le_rfl) _ _
      ((Nat.mul_le_mul_left w l).trans (absDef (coreArithmeticDef_1832 g abs_lt_lem_418) _ 16)) _ (core_arithmetic_le_lem_1238 CombinatoricsGraphNs392 (absDef (coreArithmeticDef_1832 g abs_lt_lem_418) _ 16)) (core_arithmetic_iff_lem_556.2 (S.ev a)) (fun y m =>
        (mul_eq_zero.1 ((polynomial_rings_eq_of_mvpoly_poly_lem_856 a _ _).symm.trans (e ⟨y, m⟩))).resolve_left (pow_ne_zero _ (s0 _))) y y.2⟩
  have t1 := fun t => (le_of_add_le_left (le_of_add_le_left (WittSubspaceWeightNs10 t).le))
  obtain ⟨⟨v₁, v₂, v₃⟩, v1, v2⟩ := (PolynomialRingsNs512.mvpoly_poly_eq_lem_4 (l := l) (x := fun y : D.X => z y) (p := (u₁, tensorLiouvilleDef_56, u₃)) ⟨fun e => d0.elim fun y m => m.2 (u1 ▸ e ⟨y, m.1⟩),
    fun a e => funext (Fintype.linearIndependent_iff.1 a2 a (funext fun y => by
      simpa using core_arithmetic_prop_lem_2 c (sum_mem_lem_544 Finset.univ fun t _ => sum_mem_lem_1720 (a t) (a1 t)).1.1 (S.ev d1).1.1 d0 (fun y m n => mul_right_cancel₀ n (by
        simpa only [core_arithmetic_eq_lem_20322, ArtinGaloisNs2232 _ y m, Finset.sum_mul, mul_assoc, zero_mul] using e ⟨y, m⟩)) y y.2)), fun t y => by
      rw [← zero_mul (eval (z y) 𝒟 ^ n t), ← p2 t y y.2, add_mul, Finset.sum_mul]
      simp only [u1, core_arithmetic_eq_lem_20322, ArtinGaloisNs2232 _ _ y.2, mul_pow]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [show artinGaloisDef_8 ((n t - i) * h) _ = p t i from wittMvpolyPolyDef_84 t (i.castLE (l t)), ← pow_mul_pow_sub (eval (z y) 𝒟) i.2.le]
      ring⟩ t1 N2.le IsSchemesCurvesNeZeroPred10).coeff_nat_deg_sum_iff_lem (R := F^[26] B) ((coreArithmeticDef_1832 g abs_lt_lem_418).abs_lt_lem_418 26) ((Fintype.card_fin r).le.trans (r1.trans (polynomial_rings_le_lem_860 g (by omega) B)))
    (absDef (coreArithmeticDef_1832 g abs_lt_lem_418) _ 26) (absDef (coreArithmeticDef_1832 g abs_lt_lem_418) _ 26) fun y i => s1 y i.1
  obtain ⟨v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4⟩ := v1.mvpoly_poly_eq_lem_4 (x' := fun y : D.X => z y) t1 N2.le fun j l P a => (IsSchemesCurvesNeZeroPred10 j l P a).symm
  replace v3 : ∃ y ∈ D.X, eval (z y) (artinGaloisDef_8 δ v₁) ≠ 0 := by simpa using v3
  have v6 : ∀ t, ∀ y ∈ D.X, ∀ τ, eval (z y) (artinGaloisDef_8 δ v₁) ≠ 0 → eval (z y) (artinGaloisDef_8 (δ + h) (v₂ t)) = τ * eval (z y) (artinGaloisDef_8 δ v₁) →
      τ ^ n t + ∑ i : Fin (n t), eval (z y) (artinGaloisDef_8 ((n t - i) * h) (v₃ t (i.castLE (l t)))) * τ ^ (i : ℕ) = 0 := fun t y m τ a e => by
    refine mul_right_cancel₀ (pow_ne_zero (n t) a) ?_
    rw [zero_mul, ← primeSpectrumIdealPrimeDef_4 t ⟨y, m⟩, add_mul, Finset.sum_mul]
    simp only [e, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← pow_mul_pow_sub (eval (z y) (artinGaloisDef_8 δ v₁)) i.2.le]
    ring
  choose η mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun t => S.matrixLinearDef_1116 c cn h_step_hyp_5834 sum_le_lem_556 (tot_deg_eq_of_mvpoly_poly_lem_8 _ (v₂ t)) (tot_deg_eq_of_mvpoly_poly_lem_8 _ v₁) v3 (matrix_linear_prop_lem_304 (fun i => tot_deg_eq_of_mvpoly_poly_lem_8 _ _) fun y m =>
    v6 t y m.1 _ m.2 (div_mul_cancel₀ _ m.2).symm)
  have polynomial_rings_eq_lem_3516 : MatrixLinearNs1928 D fun y t => η t y := Fintype.linearIndependent_iff.2 fun a e => congrFun (matrix_linear_le_lem_1238 a fun y => by
    simpa [polynomial_rings_eq_lem_4406 _ _ y.2, ← mul_assoc, ← Finset.sum_mul] using Or.inl (by simpa using congrFun e y))
  have polynomial_rings_exists_lem_690 := sp _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516
  refine ⟨w * h, r₀, fun y t => η t y, (hh ▸ dvd_mul_right m _ : m ∣ h).mul_left w, absDef (coreArithmeticDef_1832 g abs_lt_lem_418) _ 99,
    ⟨polynomial_rings_eq_lem_3516, S.wt poly_prop_of_coeff_lem_4 (by omega) mvpoly_poly_eq_lem_1986 polynomial_rings_exists_lem_690 fun j f a => (dec j f a).1⟩, fun B' b y k => ?_⟩
  obtain ⟨z0, σ, h_step_hyp_7516, σ1⟩ := va B' b y k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
  obtain ⟨a, e⟩ := polynomial_rings_exists_lem_690 _ (mul_comm h w ▸ mvpoly_poly_weighted_homog_eq_lem_16 (S.polynomial_rings_iff_lem_218 i) h)
  have mvpolyPolyDef_182 : ∀ x j, x ≤ F^[j] B → j ≤ 33 → x ≤ F^[33] B' := fun x j a l => a.trans ((mono_lt_lem g j b).trans (polynomial_rings_le_lem_860 g l B'))
  refine ⟨fun o => pow_ne_zero h hi (by simp [e y k.1.1, show ∀ t, η t y = 0 from congrFun o]), σ ^ h, pow_ne_zero h h_step_hyp_7516, fun t =>
    matrix_linear_le_lem_554 (matrix_linear_exists_of_poly_lem (c := fun i : Fin (n t) => v₃ t (i.castLE (l t))) (x := σ • z y) (e := fun i => (n t - i) * h) (le_trans abs_lt_lem_418 (up 33 B' b))
      ((Fintype.card_fin r).le.trans (mvpolyPolyDef_182 _ 4 r1 (by omega))) (mvpolyPolyDef_182 _ 15 (absDef (coreArithmeticDef_1832 g abs_lt_lem_418) _ 15) (by omega))
      ((l t).trans (mvpolyPolyDef_182 _ 15 (absDef (coreArithmeticDef_1832 g abs_lt_lem_418) _ 15) (by omega))) (fun q => matrix_linear_le_lem_554 (v2 (.inr (.inr (t, q.1.castLE (l t), q.2))))
        (mvpolyPolyDef_182 _ 33 ((card_abs_le_lem_6 g 7 _).trans (Function.iterate_add_apply F 7 26 B).ge) le_rfl)) (fun q => matrix_linear_le_lem_554 (σ1 q.1) (polynomial_rings_le_lem_860 g (by omega) B')) ?_)
      ((card_abs_le_lem_6 g 3 _).trans ((Function.iterate_add_apply F 3 33 B').ge.trans (polynomial_rings_le_lem_860 g (by omega) B')))⟩
  rw [← mul_zero ((σ ^ h) ^ n t), ← core_arithmetic_prop_lem_2 c ((submoduleMatrixDef D).add_mem (mvpoly_poly_weighted_homog_eq_lem_16 (mvpoly_poly_eq_lem_1986 t) (n t)).1.1 (artin_galois_lt_of_sum_lem _ fun i => (witt_subspace_eq_lem_688 (S.ev (tot_deg_eq_of_mvpoly_poly_lem_8 _ _))
    (mvpoly_poly_weighted_homog_eq_lem_16 (mvpoly_poly_eq_lem_1986 t) _)).1).1) (S.ev (tot_deg_eq_of_mvpoly_poly_lem_8 δ v₁)).1.1 v3 (fun y m a => v6 t y m _ a (polynomial_rings_eq_lem_4406 t y m)) y k.1.1, Pi.add_apply, mul_add,
    Finset.mul_sum, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 (tot_deg_eq_of_mvpoly_poly_lem_8 _ _), mul_comm _ h, pow_mul, ← pow_sub_mul_pow (σ ^ h) i.2.le]
  ring
omit c in
theorem pull (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (sum_le_lem_556 : MatrixLinearNs1676.IsDiffContNormExistsPred) (f1 : MatrixLinearNs1676.IsMatrixNormExistsPred) (matrixLinearDef_510 : IsNormExistsPred70) (matrix_linear_eq_lem_9136 : IsComplexAnalyticLtPred4)
    {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : IsMatrixLePred6 F := by
  intro D R Q s B b M m v m0 m1
  obtain ⟨β, hβ⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  obtain ⟨cd, c⟩ := PolynomialRingsNs1568.K.ex matrix_linear_le_of_matrix_lem_2 hβ
  obtain ⟨Γ, l, k, r, u, S⟩ := s B b M v
  obtain ⟨w, r, z, S, abelianHeightsDef_260, r1, va⟩ := core_arithmetic_mem_lem_2 cn h_step_hyp_5834 matrixLinearDef_510 matrix_linear_eq_lem_9136 g (matrix_linear_eq_lem_12628 Q.sd b) v (Q.gen B b M v) l S
  exact S.matrix_linear_exists_lem_1514 c cn h_step_hyp_5834 sum_le_lem_556 poly_prop_of_coeff_lem_4 f1 g (Q.mono (fun _ => le_rfl) b) v.2.2 m0 m1 abelianHeightsDef_260 r1 va
omit c in
theorem matrix_linear_eq_lem_9136 (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) : IsComplexAnalyticLtPred4 := by
  exact fun _ _ _ _ _ => PolynomialRingsNs882.polynomial_rings_prop_of_abs_lem_42 lv core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 abs_subset_lem

end PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs2700
