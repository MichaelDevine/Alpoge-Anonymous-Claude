import Proofs.PolynomialRings.PureShimuraBoundsHeightsAtMost
import Proofs.PolynomialRings.HPolynomialRingsNs988
import Proofs.MatrixLinear.QSubmoduleLe64
import Proofs.CombinatoricsGraph.ArtinGaloisNs2082MatrixLinearEq
import Proofs.ArtinGalois.CoreArithmeticNs1482PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1908PolynomialRingsEq
import Proofs.CoreArithmetic.JMatrixLinearNs718

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Q.H
open PureShimura MvPolynomial PureShimuraBounds.K PureShimuraBounds.MatrixLinearNs1644 PureShimuraBounds.B.MatrixLinearNs1568 PureShimuraBounds.B.ArtinGaloisNs2082 Set ArtinGaloisNs2270
variable {D : PolynomialRingsNs280} {r N k j : ℕ} {θ : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ} {Γ : Subgroup (matrixLinearDef_768 D.n)} {η : ℂ}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_298 (h : ∀ i, IsForm D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    IsForm D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, θ i ^ m i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => combinatorics_graph_eq_lem_4378) core_arithmetic_eq_zero_lem_604 fun m a => ?_
  have := combinatorics_graph_eq_lem_1122 (k := 0) (f := fun _ => P.coeff m) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff m‖ ^ 2,
    fun _ _ _ => by simp⟩ (sum_prod_mem_lem_116 Finset.univ fun i => abs_sum_prod_mem_lem_16 (h i) (m i))
  rwa [zero_add, ← Finset.mul_sum, ← Finsupp.degree_eq_sum, show m.degree = j from
    by_contra fun n => mem_support_iff.1 a (p.coeff_eq_zero n)] at this
theorem polynomial_rings_eq_of_mvpoly_poly_lem_118 {σ : Type} {P : MvPolynomial σ ℤ} (h : MatrixLinearNs466 k P) (l : k ≤ N) : MatrixLinearNs466 N P := ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
theorem mvpoly_poly_eq_zero_of_prime_val_lem : PolynomialRingsNs712 ackermannBound := ⟨fun _ _ h => J.polynomial_rings_eq_lem_24 20 (Nat.add_le_add_right h 9), fun R => (J.polynomial_rings_le_lem_856 6 9 R).trans (ack_mono_left _ (by decide))⟩
theorem matrixLinearDef_962 : ContainsSpecialLinear (ackermannBound k) := le_trans (by decide) (J.IsPolynomialRingsEqPred900 (m := 19) (i := 3) (by decide) (by decide) _)
theorem polynomial_rings_le_lem_1280 (h : k ≤ N) : A j k ≤ A j N := (J.polynomial_rings_eq_lem_24 6).iterate j h
attribute [local irreducible] A ackermannBound
theorem matrix_linear_le_lem_506 (b : ContainsSpecialLinear N) {x x' : Fin r → ℂ} (e : Eqv artinGaloisDef_1422 N () x () x') {i : Fin r} (h : x i = 1) : x' i = 1 := by
  have := e (X (i, ())) (C 1) (mvpoly_poly_eq_lem_2430 (le_trans (by decide) b) _) (PolynomialRingsNs274.mvpoly_poly_le_lem_318 (MatrixLinearNs1292.mvpoly_poly_iff_lem_86 b))
  rw [ev, ev, ev, ev, eval_X, eval_X, eval_C, eval_C] at this
  exact this.1 h
theorem IsCoreArithmeticLtPred56 (b : ContainsSpecialLinear N) (c : r + 1 ≤ N) (a : PolynomialRingsNs410 N η) {P : MvPolynomial (Option (Fin r)) ℂ} (h : PolynomialRingsNs8 N P) :
    ∃ Q, PolynomialRingsNs8 (A 1 N) Q ∧ ∀ x, eval x Q = eval (fun o => o.elim η x) P := by
  have l : 1 ≤ N := le_trans (by decide) b
  have p1 : MatrixLinearNs2040 ℂ N fun (x : Fin r → ℂ) (o : Option (Fin r)) => o.elim η x := by
    rintro ⟨_ | i, _⟩
    · refine ⟨C η, PolynomialRingsNs274.mvpoly_poly_le_lem_318 a, fun _ => ?_⟩
      rw [ev, eval_C]; rfl
    · refine ⟨X (i, ()), mvpoly_poly_eq_lem_2430 l _, fun _ => ?_⟩
      rw [ev, eval_X]; rfl
  have p2 : MatrixLinearNs2040 ℂ N fun v : Option (Fin r) → ℂ => eval v P := fun _ => by
    refine ⟨rename (fun i => (i, ())) P, coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h, fun v => ?_⟩
    exact (eval_rename (fun i => (i, ())) (fun p : Option (Fin r) × Unit => v p.1) P).symm
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (CoreArithmeticNs186.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ _ _ N b (((ideal_prime_card_le_lem _).trans (Fintype.card_fin r)).trans_le (le_self_add.trans c))
    (((ideal_prime_card_le_lem _).trans (by simp)).trans_le c)).2.2.2.2.1 ℂ _ _ p1 p2 ()
  exact ⟨rename (Prod.fst : Fin r × Unit → Fin r) Q, coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (IsIdealAbsExistsPred l) (fun _ _ e => Prod.ext e rfl) witt_subspace_eq_lem_336, fun x =>
    (eval_rename (Prod.fst : Fin r × Unit → Fin r) x Q).trans (core_arithmetic_exists_lem_182 x).symm⟩
theorem IsZmodZmodExistsPred (b : ContainsSpecialLinear N) (c : r ≤ N) (a : PolynomialRingsNs410 (A 2 N) η) {P : MvPolynomial (Option (Fin r)) ℤ} (h : MatrixLinearNs466 N P) :
    ∃ Q, PolynomialRingsNs8 (A 3 N) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P :=
  (IsCoreArithmeticLtPred56 (matrix_linear_mem_of_mvpoly_poly_lem_134 b) (ArtinGaloisNs2270.ad (j := 1) b (IsIdealAbsExistsPred c) (IsAbelianHeightsLePred24 b (by decide))) a (mvpoly_poly_inj_le_lem (TensorLiouvilleNs194.PolynomialRingsNs1908.mvpoly_poly_supp_ne_zero_lem_6 b h) (IsIdealAbsExistsPred le_rfl))).imp fun _ q =>
    ⟨mvpoly_poly_inj_le_lem q.1 core_arithmetic_le_lem_2860.le, fun x => (q.2 x).trans (eval_map _ _ _)⟩
theorem artinGaloisDef_26 {n κ R : ℕ} (b : ContainsSpecialLinear R) (c : n ≤ R) (l : κ ≤ R) : towerBound n κ (A 3 R) 1 * A 4 R ≤ A 9 R :=
  core_arithmetic_le_lem_90 b ((U.CoreArithmeticNs1482.abs_le_lem_734 _ _).trans ((ack_le_ack (by decide) (ArtinGaloisNs2270.ad (j := 6) b (ArtinGaloisNs2270.ad b (ArtinGaloisNs2270.ad b (core_arithmetic_le_lem_5182 (by decide)) (IsAbelianHeightsLePred24 b (by decide))) (IsIdealAbsExistsPred l))
    (ArtinGaloisNs2270.ad b (ArtinGaloisNs2270.tensorPower b (IsIdealAbsExistsPred c) (IsAbelianHeightsLePred24 b (by decide))) (IsAbelianHeightsLePred24 b (by decide))))).trans_eq core_arithmetic_eq_lem_4466.symm)) (core_arithmetic_le_lem_5182 (by decide))
variable (lv : PureShimura.F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem : B.CombinatoricsGraphNs734) (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10)
include lv fr ho polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem n1
theorem primeSpectrumIdealPrimeDef {M s : ℕ} {ζ : ℂ} (matrix_linear_le_lem_2338 : D.n ≤ s) (M0 : 0 < M) (mvpolyPolyDef_182 : ArtinGaloisNs80 D.L D.y₀ θ M (ackermannBound s) ζ)
    (IsMvpolyPolyCardExistsPred10 : ConvexMeasureNs48 D.L D.y₀ θ M ζ (towerBound D.n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s))) (eq : IsSubmoduleAbsExistsPred D.L D.y₀ θ M fun ω => ackermannBound (ω + s)) :
    HeightsAtMost D.L D.y₀ θ M fun b => ackermannBound^[12] (b + s) := fun Γ u v V c b z => by
  obtain ⟨d, d0, derivDef_58, up', -⟩ := AbelianHeightsNs16.MatrixLinearNs1644.artin_galois_iff_lem_538 lv fr ho (Γ := D.core_arithmetic_eq_of_matrix_lem_476 M) (u.trans v)
  obtain ⟨k, -, -, f1, -⟩ := mvpolyPolyDef_182.form
  choose φ p1 p2 using fun i => up' _ _ (f1 i)
  obtain ⟨φ, rfl⟩ : ∃ Θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have polynomial_rings_lt_lem_158 := fun y F h => pow_ne_zero k (d0 y F h)
  have linear_recurrence_eq_lem_228 : ∀ y F, IsFrame D.L D.y₀ y F → φ y = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have cn : ∀ W ⊆ D.X, cone_2 D.L D.y₀ θ W = ArtinGaloisNs2926 φ W := fun W w => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (polynomial_rings_lt_lem_158 y F h), by rw [linear_recurrence_eq_lem_228 y F h, smul_smul, div_mul_cancel₀ _ (polynomial_rings_lt_lem_158 y F h)]; exact e⟩,
      fun ⟨y, a, s, s0, e⟩ => (derivDef_58 y (w a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero s0 (polynomial_rings_lt_lem_158 y F h), by rw [e, linear_recurrence_eq_lem_228 y F h, smul_smul]; rfl⟩⟩
  have c0 : ∀ y ∈ D.X, ∀ p : (Fin r → ℂ) → Prop, (∀ x ∈ cone_2 D.L D.y₀ θ {y}, p x) ↔ ∀ s : ℂ, s ≠ 0 → p (s • φ y) := fun y a p => by
    rw [cn _ (singleton_subset_iff.2 a)]
    exact ⟨fun h s s0 => h _ ⟨y, rfl, s, s0, rfl⟩, by rintro h _ ⟨_, rfl, s, s0, rfl⟩; exact h s s0⟩
  have c1 : ∀ 𝒢, {y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D.L D.y₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone_2 D.L D.y₀ θ {y}, eval x P = 0} = PolynomialRingsNs988 D.X φ 𝒢 := fun 𝒢 =>
    Set.ext fun y => and_congr_right fun a => forall₂_congr fun P _ => c0 y a _
  have cl : ∀ 𝒢, Closed2 D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) (PolynomialRingsNs988 D.X φ 𝒢) := fun 𝒢 => by
    refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (θ · B) (homogeneousComponent n P)}, ?_, Set.ext fun y =>
      and_congr_right fun a => ⟨fun h => ?_, fun h P p => (poly_eq_lem_2 P _).2 fun n l => (derivDef_58 y a).elim fun F w => ?_⟩⟩
    · rintro _ ⟨P, -, n, -, rfl⟩
      exact ⟨_, polynomial_rings_eq_of_mvpoly_poly_lem_298 f1 (homogeneousComponent_isHomogeneous n P)⟩
    · rintro _ ⟨P, p, n, l, rfl⟩ F w
      have := (poly_eq_lem_2 P _).1 (h P p) n l
      rw [linear_recurrence_eq_lem_228 y F w, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (homogeneousComponent_isHomogeneous n P)] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (polynomial_rings_lt_lem_158 y F w))
    · rw [linear_recurrence_eq_lem_228 y F w, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (homogeneousComponent_isHomogeneous n P)]
      exact mul_eq_zero_of_right _ (h _ ⟨P, p, n, l, rfl⟩ F w)
  have submoduleDef_248 : ∀ W, Closed2 D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) W → ∃ 𝒢, W = PolynomialRingsNs988 D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := (IsMvpolyPolyCardExistsPred10 _ le_rfl (u.trans v) W w).1; ⟨𝒢, e.trans (c1 𝒢)⟩
  have zc : ∀ N a W, ContainsSpecialLinear N → r ≤ N → a ≤ N → IsMvpolyPolyAbsExistsPred52 D.L D.y₀ θ a W → ∃ 𝒢, (∀ P ∈ 𝒢, PolynomialRingsNs8 (A 3 N) P) ∧ W = PolynomialRingsNs988 D.X φ 𝒢 := by
    rintro N a _ B c l ⟨η, ⟨P, p⟩, 𝓔, x, rfl⟩
    choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun G : 𝓔 => IsZmodZmodExistsPred B c (TensorLiouvilleNs194.PolynomialRingsNs1908.polynomial_rings_eq_of_mvpoly_poly_lem_444 B p.1 (polynomial_rings_eq_of_mvpoly_poly_lem_118 p.2.1 l) p.2.2) (polynomial_rings_eq_of_mvpoly_poly_lem_118 (x _ G.2) l)
    exact ⟨range Q, forall_mem_range.2 witt_subspace_eq_lem_336, Eq.trans (by simp only [forall_mem_range, core_arithmetic_exists_lem_182, Subtype.forall]) (c1 _)⟩
  have le := artin_galois_le_lem_36
  have linear_recurrence_eq_lem_486 : ackermannBound s ≤ ackermannBound (b + s) := mvpoly_poly_eq_zero_of_prime_val_lem.mono le_add_self
  have linear_recurrence_eq_lem_500 := mvpoly_poly_eq_zero_of_prime_val_lem.mono linear_recurrence_eq_lem_486
  have B : ContainsSpecialLinear (ackermannBound (ackermannBound (b + s))) := matrixLinearDef_962
  have linear_recurrence_eq_lem_320 : b + s ≤ ackermannBound (ackermannBound (b + s)) := (le _).trans (le _)
  have linear_recurrence_eq_lem_844 := (le _).trans linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_372 : ∀ j, j ≤ 63 → A j (ackermannBound^[3] (ackermannBound (ackermannBound (b + s)))) ≤ ackermannBound^[12] (b + s) := fun j l =>
    (core_arithmetic_le_lem_2526 mvpoly_poly_eq_zero_of_prime_val_lem (n := 7) l _).trans (Function.iterate_add_apply ackermannBound 7 5 (b + s)).ge
  beta_reduce
  generalize ackermannBound^[12] (b + s) = E, ackermannBound (ackermannBound (b + s)) = R at linear_recurrence_eq_lem_500 B linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 ⊢
  have ArtinGaloisNs1226 : ∀ j, j ≤ 18 → ackermannBound (A j R) ≤ ackermannBound^[3] R := fun j l => (mvpoly_poly_eq_zero_of_prime_val_lem.mono (core_arithmetic_le_lem_2526 mvpoly_poly_eq_zero_of_prime_val_lem (n := 2) l R)).trans (Function.iterate_succ_apply' ackermannBound 2 R).ge
  have IsInjExistsPred16 : R ≤ ackermannBound^[3] R := (IsIdealAbsExistsPred le_rfl).trans ((le _).trans (ArtinGaloisNs1226 0 (by decide)))
  generalize ackermannBound^[3] R = N at linear_recurrence_eq_lem_372 ArtinGaloisNs1226 IsInjExistsPred16
  have BN : ContainsSpecialLinear N := B.trans IsInjExistsPred16
  have rR := mvpolyPolyDef_182.card.trans linear_recurrence_eq_lem_844
  obtain ⟨P₀, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := mvpolyPolyDef_182.alg
  obtain ⟨𝒱, v1, rfl⟩ := zc R b V B rR (by omega) z
  obtain ⟨K, g1, -, g2⟩ := U.CoreArithmeticNs1482.artin_galois_exists_lem_846 CoreArithmeticNs186.polynomialRingsDef_528 (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 3) B)
  rw [core_arithmetic_le_lem_2860] at g1
  have az := TensorLiouvilleNs194.PolynomialRingsNs1908.polynomial_rings_eq_of_mvpoly_poly_lem_444 B z0 (polynomial_rings_eq_of_mvpoly_poly_lem_118 matrix_linear_mem_lem_1776 linear_recurrence_eq_lem_844) matrix_linear_ne_zero_lem_38
  obtain ⟨a1, a2, a3⟩ := (IsMvpolyPolyCardExistsPred10 Γ u v _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (matrix_linear_le_lem_554 az (core_arithmetic_le_lem_5182 (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := artinGaloisDef_26 B (matrix_linear_le_lem_2338.trans (by omega)) linear_recurrence_eq_lem_500
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((ArtinGaloisNs1226 9 (by decide)).trans ((IsIdealAbsExistsPred le_rfl).trans (linear_recurrence_eq_lem_372 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, witt_subspace_eq_lem_2272, rfl⟩ := zc N _ S BN (rR.trans IsInjExistsPred16) ((mvpoly_poly_eq_zero_of_prime_val_lem.mono (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.tensorPower B o (IsIdealAbsExistsPred linear_recurrence_eq_lem_500)) (IsIdealAbsExistsPred (by omega)))).trans (ArtinGaloisNs1226 11 (by decide)))
    ((eq Γ u v S).1 _ s2)
  have ar := artin_galois_eq_lem_3910 lv M0 u v
  obtain ⟨T, -, q⟩ := core_arithmetic_eq_lem_856 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem (combinatorics_graph_eq_lem_5646 lv fr) (PureShimuraBounds.F.index lv M0) (Γ := Γ) (let ⟨_, T, t, h⟩ := PureShimuraBounds.F.index (D := D) lv M0
    ⟨ar.1, T, t, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩) u (PureShimuraBounds.F.norm_integral_eq_of_measurable_lem lv)
  let := matrix_eq_lem_2602 D.n
  have i : PolynomialRingsNs988 D.X φ 𝒱 ∩ PolynomialRingsNs988 D.X φ 𝒮 = PolynomialRingsNs988 D.X φ (𝒱 ∪ 𝒮) := Set.ext fun y =>
    ⟨fun h => ⟨h.1.1, fun P p => p.elim (h.1.2 P) (h.2.2 P)⟩, fun h => ⟨polynomial_rings_le_lem_226 subset_union_left h, polynomial_rings_le_lem_226 subset_union_right h⟩⟩
  have polynomial_rings_le_lem_1280 : A 3 R ≤ A 3 N := polynomial_rings_le_lem_1280 IsInjExistsPred16
  have dX : IsArtinGaloisEqPred1512 (A 3 N) (· ∈ ArtinGaloisNs2926 φ D.X) := by
    obtain ⟨𝓔, 𝓧, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := mvpolyPolyDef_182.eqn
    have : ∀ {x x' : Fin r → ℂ}, Eqv artinGaloisDef_1422 (A 3 N) () x () x' → ∀ P ∈ 𝓔 ∪ 𝓧,
        aeval (fun o => o.elim ζ x) P = 0 ↔ aeval (fun o => o.elim ζ x') P = 0 := fun e P p =>
      let ⟨_, a, b⟩ := IsZmodZmodExistsPred B rR az (polynomial_rings_eq_of_mvpoly_poly_lem_118 (matrix_linear_mem_lem_616 P p) linear_recurrence_eq_lem_844); b _ ▸ b _ ▸ det_deriv_eq_zero_lem (IsAbelianHeightsLePred24 BN (by decide)) e (mvpoly_poly_inj_le_lem a polynomial_rings_le_lem_1280)
    rw [← cn _ le_rfl, show cone_2 D.L D.y₀ θ D.X = _ from polynomialRingsDef_754]
    exact fun _ _ _ _ e h => ⟨fun P p => (this e P (.inl p)).1 (h.1 P p), h.2.imp fun P a => ⟨a.1, mt (this e P (.inr a.1)).2 a.2⟩⟩
  have mvpolyPolyDef_574 := (eq Γ u v _).2 _ W w s1
  have core_arithmetic_iff_lem_206 := subset_inter ((combinatorics_graph_mem_lem_284 inter_subset_left).trans (q.inv c)) ((combinatorics_graph_mem_lem_284 inter_subset_right).trans (q.inv ((deriv_norm_integral_le_lem D Γ ar).2.2.1 _ s1.1.1).1))
  rw [i] at mvpolyPolyDef_574 core_arithmetic_iff_lem_206
  have matrixLinearDef_622 := polynomial_rings_mem_lem_614 cl submoduleDef_248 q (matrix_linear_mem_of_mvpoly_poly_lem_134 BN) (IsIdealAbsExistsPred (rR.trans IsInjExistsPred16)) dX (fun P p => p.elim (fun p => mvpoly_poly_inj_le_lem (v1 P p) polynomial_rings_le_lem_1280) (witt_subspace_eq_lem_2272 P)) core_arithmetic_iff_lem_206 mvpolyPolyDef_574
  rw [core_arithmetic_le_lem_2860] at matrixLinearDef_622
  obtain ⟨𝒲, h_step_hyp_40694⟩ := submoduleDef_248 W (q.mvpoly_poly_eq_lem_10 w.1.1)
  have h_eq_hyp_9278 : W ⊆ D.X := h_step_hyp_40694.le.trans (sep_subset _ _)
  refine ⟨?_, fun d x hx i j => ?_⟩
  · have g := complex_analytic_eq_lem_98 (matrix_linear_mem_of_mvpoly_poly_lem_134 BN) (IsIdealAbsExistsPred (rR.trans IsInjExistsPred16)) matrixLinearDef_622 (mem_insert _ _)
    rw [core_arithmetic_le_lem_2860] at g
    have B' := matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 25) BN
    obtain ⟨-, -, η, a1, -, -, a3, -⟩ := CoreArithmeticNs186.polynomialRingsDef_528 _ {z | PolynomialRingsNs410 (A 25 N) z} B' fun _ h => h
    have e : A 1 (A 25 N) ≤ A 1 (A 25 N) := le_rfl
    have e' : A 9 (A 25 N) ≤ E := core_arithmetic_le_lem_2860.le.trans (linear_recurrence_eq_lem_372 34 (by decide))
    choose H h1 h2 using fun q : {f ∈ mvpolyPolyDef_780 φ W | PolynomialRingsNs8 (A 25 N) f} => combinatoricsGraphDef_88 CoreArithmeticNs186.norm_le_lem_130 a3 (R := E) ((ArtinGaloisNs2270.up (ArtinGaloisNs2270.ad B' e (IsIdealAbsExistsPred le_rfl))).trans e')
      ((ArtinGaloisNs2270.up (core_arithmetic_le_lem_90 B' (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B' e) (ArtinGaloisNs2270.up e))).trans e') q.2.2
    refine ⟨η, artin_galois_eq_zero_lem_728 (matrix_linear_le_lem_554 a1 ((ArtinGaloisNs2270.up e).trans e')), range H, forall_mem_range.2 h1, Eq.trans (Eq.trans ?_ (c1 {f ∈ mvpolyPolyDef_780 φ W | PolynomialRingsNs8 (A 25 N) f}).symm)
      (by simp only [forall_mem_range, h2, Subtype.forall])⟩
    exact ((polynomial_rings_le_lem_328 h_eq_hyp_9278 le_rfl).trans (polynomial_rings_le_lem_226 fun _ => And.left)).antisymm ((ideal_prime_subset_lem g).trans ((ideal_subset_lem_2 (polynomial_rings_le_lem_978 h_step_hyp_40694.le)).trans h_step_hyp_40694.ge))
  · refine artin_galois_eq_zero_lem_728 ?_
    rcases eq_or_ne (x j) 0 with o | o
    · rw [o, div_zero]; exact PolynomialRingsNs274.polynomial_rings_le_lem_102 ((IsAbelianHeightsLePred24 BN (by decide)).trans (linear_recurrence_eq_lem_372 0 (by decide)))
    obtain ⟨y, core_arithmetic_le_lem_1694, t, t0, rfl⟩ := (cn W h_eq_hyp_9278).le hx
    have matrix_linear_le_lem_368 : W.Countable := by
      obtain ⟨n, matrix_linear_le_lem_1054⟩ := deriv_norm_integral_le_lem D Γ ar
      have e : Subvariety D.L D.y₀ Γ = MatrixLinearNs2372.F.Subvariety D.X (AbelianHeightsNs16.matrixMatrixDef_114 D Γ) := by
        unfold Subvariety; rw [show Closed2 D.L D.y₀ Γ = _ from funext fun W => propext (polynomial_rings_iff_lem_218 D Γ v W)]; rfl
      have e' : dim D.L D.y₀ Γ = MatrixLinearNs2372.F.dim D.X (AbelianHeightsNs16.matrixMatrixDef_114 D Γ) := by unfold dim chains_2; rw [e]; rfl
      have : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
      have : Countable (matrixLinearDef_768 D.n) := Units.val_injective.countable
      have matrix_linear_le_lem_2040 := matrix_linear_le_lem_1054.1 y (h_eq_hyp_9278 core_arithmetic_le_lem_1694)
      have polynomial_rings_le_lem_1078 : {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ y} ⊆ W := fun _ ⟨γ, g, e⟩ => q.inv w.1.1 ⟨γ, g, y, core_arithmetic_le_lem_1694, e⟩
      have core_arithmetic_le_lem_1400 := w.1
      rw [e] at matrix_linear_le_lem_2040 core_arithmetic_le_lem_1400
      have core_arithmetic_le_lem_2942 : {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ y} ⊆ range fun γ => arithmeticAction γ y := fun _ ⟨γ, _, e⟩ => ⟨γ, e.symm⟩
      refine (countable_range _).mono (Subset.trans (by_contra fun k => ?_) core_arithmetic_le_lem_2942)
      have := ((n1 _ _ _ n).2.2.2.2 _ matrix_linear_le_lem_2040).2 W core_arithmetic_le_lem_1400 ⟨polynomial_rings_le_lem_1078, k⟩
      rw [← e', d] at this
      exact Nat.not_lt_zero _ this
    have := ((PolynomialRingsNs736.ncard_abs_exists_lem_6 (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 14) BN) (S := fun x => x ∈ ArtinGaloisNs2926 φ W ∧ x j = 1) (((ideal_prime_card_le_lem _).trans (Fintype.card_fin r)).trans_le
      (IsIdealAbsExistsPred (rR.trans IsInjExistsPred16))) (fun _ x _ x' e h => ⟨matrixLinearDef_622 _ _ _ _ e h.1, matrix_linear_le_lem_506 (matrix_linear_mem_of_mvpoly_poly_lem_134 BN) e h.2⟩) (x := ((t • φ y) j)⁻¹ • t • φ y)
      ⟨⟨y, core_arithmetic_le_lem_1694, _, mul_ne_zero (inv_ne_zero o) t0, smul_smul _ _ _⟩, inv_mul_cancel₀ o⟩).2 ((matrix_linear_le_lem_368.image fun y => (φ y j)⁻¹ • φ y).mono (by
        rintro _ ⟨⟨y, a, s, -, rfl⟩, e⟩
        exact ⟨y, a, congrArg (· • φ y) (eq_inv_of_mul_eq_one_left e).symm⟩))).1 (i, ())
    rw [div_eq_inv_mul]
    exact matrix_linear_le_lem_554 this (core_arithmetic_le_lem_2860.le.trans (linear_recurrence_eq_lem_372 19 (by decide)))
theorem matrixDef_584 (h : CoreArithmeticNs120) : Heights := fun n L J M s m matrix_linear_le_lem_2338 M0 LinearRecurrenceNs110 l =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m matrix_linear_le_lem_2338 M0 LinearRecurrenceNs110 l; ⟨r, θ, ζ, a, b, c, primeSpectrumIdealPrimeDef (D := ⟨n, L, J, m⟩) lv fr ho polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem n1 matrix_linear_le_lem_2338.1 M0 a b c⟩

end PureShimuraBounds.Q.H
