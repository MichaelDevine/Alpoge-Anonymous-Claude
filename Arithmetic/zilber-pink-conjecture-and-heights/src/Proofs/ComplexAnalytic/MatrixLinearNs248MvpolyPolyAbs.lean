import Proofs.PolynomialRings.TensorLiouvilleNs194MvpolyPolyStruct144
import Proofs.MatrixLinear.MatrixLinearNs248AbelianHeightsLe
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.ComplexAnalytic.AComplexAnalyticEventually
import Proofs.ComplexAnalytic.CoreArithmeticNs226ComplexAnalyticExists

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs194.MatrixLinearNs248
open MvPolynomial Filter Topology Metric K PureShimura.Z
open MatrixLinearNs2372.F (AlgebraicNumbers)
variable {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {b : σ → ℂ}

theorem mvpoly_poly_abs_eq_lem_50 (R : ℕ) : {P : MvPolynomial σ ℂ | PolynomialRingsNs8 R P}.Finite := by
  classical
  exact ((Set.Finite.pi' fun _ : CoreArithmeticNs2062 σ R => TensorLiouvilleNs134.poly_abs_le_lem_6 R).image combinatorics_graph_eq_lem_5482).subset fun P h => ⟨fun m => P.coeff (mvpolyPolyDef_182 m), fun m => h.2 _, mvpoly_poly_coeff_mem_lem_2 h.1⟩
theorem artin_galois_exists_lem_488 {z : ℂ} (h : PolynomialRingsNs410 R z) : z ∈ AlgebraicNumbers := let ⟨P, a, _, _, e⟩ := h
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, a, e⟩)
omit [Fintype σ] in
theorem artinGaloisDef_864 (b : σ → ℂ) : b ∈ IsArtinGaloisLtPred22 b := (zeroLocus_span _).ge fun _ p => p.2
theorem sum_ne_zero_of_abs_lem (h : IsArtinGaloisEqPred1512 R S) (s : S b) : ∀ᶠ y in 𝓝 b, y ∈ IsArtinGaloisLtPred22 b → S y := by
  obtain ⟨f, e⟩ : ∃ f : MatrixLinearNs44.ι ℂ (σ → ℂ) → σ, ∀ y : σ → ℂ, MatrixLinearNs44.e (K := ℂ) y = y ∘ f := ⟨Prod.fst, fun _ => funext fun _ => rfl⟩
  replace e : ∀ (y : σ → ℂ) P, ev (K := ℂ) y P = eval y (rename f P) := fun y P => by rw [ev, e, eval_rename]
  have : ∀ᶠ y in 𝓝 b, ∀ P ∈ {P | PolynomialRingsNs8 R P}, ∀ Q ∈ {P | PolynomialRingsNs8 R P},
      eval b (rename f P) ≠ eval b (rename f Q) → eval y (rename f P) ≠ eval y (rename f Q) :=
    (eventually_all_finite (mvpoly_poly_abs_eq_lem_50 R)).2 fun P _ => (eventually_all_finite (mvpoly_poly_abs_eq_lem_50 R)).2 fun Q _ => eventually_imp_distrib_left.2
      fun n => (isOpen_ne_fun (MvPolynomial.continuous_eval _) (MvPolynomial.continuous_eval _)).mem_nhds n
  filter_upwards [this] with y k m
  refine h () b () y (fun P Q p q => ?_) s
  change ev b P = ev b Q ↔ ev y P = ev y Q
  rw [e, e, e, e]
  refine ⟨fun u => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (m _ (Ideal.subset_span ⟨fun i => ?_, (map_sub _ _ _).trans (sub_eq_zero.2 u)⟩))),
    fun u => by_contra fun n => k P p Q q n u⟩
  rw [coeff_sub]
  exact sub_mem (core_arithmetic_eq_lem_22754 _ (fun j => artin_galois_exists_lem_488 (p.2 j)) i) (core_arithmetic_eq_lem_22754 _ (fun j => artin_galois_exists_lem_488 (q.2 j)) i)

theorem polynomial_rings_mem_lem_436 : MvpolyPolyStruct144 := fun σ _ R S P Q _ h n => by_contra fun c => n (by
  have : Countable AlgebraicNumbers := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1 : (AlgebraicNumbers : Set ℂ).Countable)
  have d : ∀ (T : MvPolynomial σ ℂ) y, DifferentiableAt ℂ (eval · T) y := fun T y =>
    (AnalyticOnNhd.eval_mvPolynomial T y trivial).differentiableAt
  refine (card_le_of_mvpoly_poly_lem_20 (B := {b | S b ∧ eval b Q ≠ 0}) (g := fun b => eval b P / eval b Q) (τ := IsArtinGaloisLtPred22) (submoduleDef_248 AlgebraicNumbers) fun b m => ?_).mono
    (by rintro z ⟨b, u, v, e⟩; exact ⟨b, ⟨u, v⟩, (eq_div_of_mul_eq v e).symm⟩)
  obtain ⟨s, I, bs⟩ := CoreArithmeticNs226.complex_analytic_exists_lem_24 b
  obtain ⟨f, linear_recurrence_eq_lem_96, H⟩ := A.coeffSumDef_2 s σ b I bs
  obtain ⟨β, ⟨matrix_linear_eq_lem_6810, e1⟩, e2, -⟩ := H b (artinGaloisDef_864 b) linear_recurrence_eq_lem_96
  have e := e2.self_of_nhds (artinGaloisDef_864 b)
  have t : Tendsto β (𝓝 (b ∘ I)) (𝓝 b) := by have := matrix_linear_eq_lem_6810.continuousAt.tendsto; rwa [← e] at this
  have k := IsAbelianHeightsLePred24 (β := β) (w₀ := b ∘ I) (g := fun b => eval b P / eval b Q) (T := fun b => S b ∧ eval b Q ≠ 0) (by
      filter_upwards [matrix_linear_eq_lem_6810.eventually_analyticAt, e1, t.eventually (sum_ne_zero_of_abs_lem h m.1), t.eventually ((d Q b).continuousAt.eventually_ne m.2)]
        with w a1 a2 a3 polynomial_rings_le_lem_1128 using ⟨a1.differentiableAt, a3 a2.1, polynomial_rings_le_lem_1128⟩)
    (fun y u => by simp only [div_eq_mul_inv]; exact (d P y).mul ((d Q y).inv u.2))
    fun x u v => by_contra fun z => c ⟨x, u, fun t a => (v t a).1, (v 0 (mem_ball_self one_pos)).2, z⟩
  filter_upwards [e2, (show Continuous fun y : σ → ℂ => y ∘ I by fun_prop).continuousAt.eventually k] with y a1 a2 u
  rwa [← a1 (u ▸ artinGaloisDef_864 y), ← e] at a2)

theorem core_arithmetic_eq_lem_9302 : IsExpNormExistsPred6 := fun σ _ R S P b n h d z x s => by
  classical
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card σ) 0 := ⟨n⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) h).comp
  obtain ⟨xs, hx⟩ := artin_galois_le_of_submodule_sum_lem (μ := CoreArithmeticNs2062 σ R) (fun x m => ∏ i, x i ^ (m i).1) s
  have c := polynomial_rings_le_of_abs_lem_2 b (diff_deriv_eq_lem ℂ (CoreArithmeticNs2062 σ R → σ → ℂ))
  obtain ⟨⟨artinGaloisDef_1116, ⟨a, e⟩, q⟩, -⟩ := CoreArithmeticNs186.polynomial_rings_eq_lem_1386 Unit (CoreArithmeticNs2062 σ R → σ → ℂ) _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b) (polynomial_rings_le_of_abs_lem_2 b _) c (fun _ p => (∀ m, S (p.2 m)) ∧
    ∀ c : CoreArithmeticNs2062 σ R → ℂ, (∀ m, eval (p.2 m) (combinatorics_graph_eq_lem_5482 c) = 0) → ∀ x, S x → eval x (combinatorics_graph_eq_lem_5482 c) = 0) (polynomial_rings_prop_of_abs_lem_6 b) () () xs (by simpa only [coeff_sum_prod_eq_lem_2] using hx)
  have al := CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit _ _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b)) (ArtinGaloisNs2270.IsIdealAbsExistsPred (polynomial_rings_le_of_abs_lem_2 b _)) (ArtinGaloisNs2270.IsIdealAbsExistsPred c) () artinGaloisDef_1116 (·.elim) q
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860, ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at al
  have := e (fun m => P.coeff (mvpolyPolyDef_182 m))
  rw [mvpoly_poly_coeff_mem_lem_2 d] at this
  exact this (fun m => z _ (a m) fun j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (al (m, j)) (ArtinGaloisNs2270.up le_rfl)) x s

end PureShimuraBounds.TensorLiouvilleNs194.MatrixLinearNs248
