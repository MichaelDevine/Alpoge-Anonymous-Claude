import Proofs.PolynomialRings.PureShimuraBoundsOptimalHeights
import Proofs.ArtinGalois.PolynomialRingsNs2102CoreArithmeticInj
import Proofs.PolynomialRings.HPolynomialRingsEqPart3

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Q.H
open PureShimura MvPolynomial PureShimuraBounds.K PureShimuraBounds.MatrixLinearNs1644 PureShimuraBounds.B.MatrixLinearNs1568 PureShimuraBounds.B.ArtinGaloisNs2082 Set ArtinGaloisNs2270
variable {D : PolynomialRingsNs280} {r N k j : ℕ} {θ : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ} {Γ : Subgroup (matrixLinearDef_768 D.n)} {η : ℂ}

attribute [local irreducible] A ackermannBound
variable (lv : PureShimura.F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem : B.CombinatoricsGraphNs734) (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10)
include lv fr polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem
attribute [local instance] matrix_eq_lem_2602 in
theorem polynomial_rings_prop_lem_988 {M s : ℕ} (M0 : 0 < M) (h' : WittSubspaceNs16 D.L D.y₀ Γ s) : ∃ T : Finset (matrixLinearDef_768 D.n) × ℕ, MatrixLinearNs972 Γ T.1 T.2 (Closed2 D.L D.y₀ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M))
    (Closed2 D.L D.y₀ Γ) (WittSubspaceNs904 D.L D.y₀ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M)) (WittSubspaceNs904 D.L D.y₀ Γ) (CutOutInWeight D.L D.y₀ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M)) (CutOutInWeight D.L D.y₀ Γ) := by
  classical
  have n : ∀ γ ∈ Γ, ∀ β ∈ Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M, γ * β * γ⁻¹ ∈ Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M := fun γ g β u => Subgroup.mem_inf.2
    ⟨mul_mem (mul_mem g (Subgroup.mem_inf.1 u).1) (inv_mem g), PureShimuraBounds.F.norm_integral_eq_of_measurable_lem lv γ (AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (h'.1 γ g)) β u.2⟩
  obtain ⟨i, h⟩ : ∃ i, WittSubspaceNs16 D.L D.y₀ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) i := by
    obtain ⟨T, -, t⟩ := h'.2
    obtain ⟨-, T', -, t'⟩ := PureShimuraBounds.F.index (D := D) lv M0
    obtain ⟨_, U, n1, polynomial_rings_not_lem_24, -, -, polynomial_rings_le_lem_1756⟩ := matrix_linear_prop_of_matrix_lem (H := D.core_arithmetic_eq_of_matrix_lem_476 1) (fun γ g => t γ (AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv g)) fun γ g => t' γ (AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv g)
    exact ⟨_, fun γ g => h'.1 γ g.1, U, le_rfl, fun γ g => (polynomial_rings_le_lem_1756 γ (AbelianHeightsNs16.matrix_linear_iff_lem_886 lv g)).imp fun _ a => ⟨a.1, n1 a.2, polynomial_rings_not_lem_24 a.2⟩⟩
  have l : Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ := inf_le_left
  generalize Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M = N at *
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun γ g => AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := deriv_norm_integral_le_lem D N (B.MatrixLinearNs1568.artin_galois_eq_lem_3910 h)
  rw [← B.MatrixLinearNs1568.core_arithmetic_eq_lem_154 lv polynomial_rings_iff_lem_218 h] at a b c
  refine ⟨(T.filter (· ∈ Γ), i ^ 2), matrix_linear_le_lem_368 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem h, matrix_linear_le_lem_368 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => combinatorics_graph_eq_lem_5646 lv fr D N Γ i _ _ h l le n k, B.MatrixLinearNs1568.core_arithmetic_eq_lem_90 lv polynomial_rings_iff_lem_218 h', AbelianHeightsNs16.complex_analytic_prop_lem_118 l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => matrix_iff_lem (B.MatrixLinearNs1568.core_arithmetic_eq_lem_90 lv polynomial_rings_iff_lem_218 h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, core_arithmetic_eq_lem_20322, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := AbelianHeightsNs16.matrix_linear_exists_lem_714 lv (le g) u1
    exact ⟨U', v1, v2 ▸ core_arithmetic_eq_lem_20322.image _, Eq.trans (Subset.antisymm (by
      rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
      exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [AbelianHeightsNs16.core_arithmetic_eq_lem_24950, AbelianHeightsNs16.core_arithmetic_eq_lem_24950, AbelianHeightsNs16.matrix_linear_eq_lem_4446]; rfl⟩) (by
      rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [AbelianHeightsNs16.core_arithmetic_eq_lem_24950, AbelianHeightsNs16.core_arithmetic_eq_lem_24950, inv_inv]; exact AbelianHeightsNs16.matrix_linear_eq_lem_4446 γ⁻¹ _⟩))
      (congrArg (abelian_heights_le_lem_94 N) v2)⟩
include ho n1
theorem polynomial_rings_eq_lem_3504 (matrix_linear_eq_lem_2250 : PolynomialRingsNs2102.PolynomialRingsNs1500) {M s : ℕ} {ζ : ℂ} (matrix_linear_le_lem_2338 : D.n ≤ s) (M0 : 0 < M) (primeDef_258 : WittSubspaceNs16 D.L D.y₀ Γ s)
    (mvpolyPolyDef_182 : MvpolyPolyStruct254 D.L D.y₀ θ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) (ackermannBound s) ζ) (IsMvpolyPolyCardExistsPred10 : ModelBound D.L D.y₀ θ Γ ζ (towerBound D.n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)))
    (eq : IsArtinGaloisEqPred172 D.L D.y₀ θ M fun ω => ackermannBound (ω + ackermannBound s)) : OptimalHeights D.L D.y₀ θ Γ fun b => ackermannBound^[12] (b + s) := fun V c b z => by
  have v : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun γ g => AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (primeDef_258.1 γ g)
  have ar := B.MatrixLinearNs1568.artin_galois_eq_lem_3910 primeDef_258
  obtain ⟨T, q⟩ := polynomial_rings_prop_lem_988 lv fr polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem M0 primeDef_258
  obtain ⟨d, d0, derivDef_58, up', -⟩ := AbelianHeightsNs16.MatrixLinearNs1644.artin_galois_iff_lem_538 lv fr ho (Γ := Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) (inf_le_left.trans v)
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
  have cl : ∀ 𝒢, Closed2 D.L D.y₀ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) (PolynomialRingsNs988 D.X φ 𝒢) := fun 𝒢 => by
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
  have submoduleDef_248 : ∀ W, Closed2 D.L D.y₀ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) W → ∃ 𝒢, W = PolynomialRingsNs988 D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := matrix_linear_eq_lem_2250 _ _ _ _ _ _ _ _ _ W mvpolyPolyDef_182 le_rfl w; ⟨𝒢, e.trans (c1 𝒢)⟩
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
  obtain ⟨a1, a2, a3⟩ := (IsMvpolyPolyCardExistsPred10 _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (matrix_linear_le_lem_554 az (core_arithmetic_le_lem_5182 (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := artinGaloisDef_26 B (matrix_linear_le_lem_2338.trans (by omega)) linear_recurrence_eq_lem_500
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((ArtinGaloisNs1226 9 (by decide)).trans ((IsIdealAbsExistsPred le_rfl).trans (linear_recurrence_eq_lem_372 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, witt_subspace_eq_lem_2272, eZ⟩ := zc N _ (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) S) BN (rR.trans IsInjExistsPred16) ((mvpoly_poly_eq_zero_of_prime_val_lem.mono (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.tensorPower B o (IsIdealAbsExistsPred linear_recurrence_eq_lem_500)) (IsIdealAbsExistsPred linear_recurrence_eq_lem_844))).trans (ArtinGaloisNs1226 11 (by decide)))
    ((eq Γ ar S).1 _ s2)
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
  have mvpolyPolyDef_574 : Comp2 D.L D.y₀ Γ W (_ ∩ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) S) := (eq Γ ar S).2 _ W w s1
  have core_arithmetic_iff_lem_206 := subset_inter ((combinatorics_graph_mem_lem_284 inter_subset_left).trans (q.inv c)) ((combinatorics_graph_mem_lem_284 inter_subset_right).trans (show IsNormAbsLtPred Γ (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) S) ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) S by
    rintro _ ⟨γ, g, x, h, rfl⟩
    exact combinatorics_graph_mem_lem_284 (W := arithmeticAction γ '' S) (fun _ ⟨y, a, e⟩ => q.inv ((deriv_norm_integral_le_lem D Γ ar).2.2.1 _ s1.1.1).1 ⟨γ, g, y, a, e.symm⟩)
      ((AbelianHeightsNs16.matrix_linear_eq_lem_14052 (PureShimuraBounds.F.norm_integral_eq_of_measurable_lem lv) (v g) S).le ⟨x, h, rfl⟩)))
  rw [eZ, i] at mvpolyPolyDef_574 core_arithmetic_iff_lem_206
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
theorem polynomial_rings_eq_lem_6036 (matrix_linear_eq_lem_2250 : PolynomialRingsNs2102.PolynomialRingsNs1500) (h : IsArtinGaloisExistsPred226) : IsPolynomialRingsExistsPred402 := fun n L J M s m matrix_linear_le_lem_2338 M0 LinearRecurrenceNs110 l Γ primeDef_258 =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m matrix_linear_le_lem_2338 M0 LinearRecurrenceNs110 l Γ primeDef_258
  ⟨r, θ, ζ, a, b, c, polynomial_rings_eq_lem_3504 (D := ⟨n, L, J, m⟩) lv fr ho polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem n1 matrix_linear_eq_lem_2250 matrix_linear_le_lem_2338.1 M0 primeDef_258 a b c⟩

end PureShimuraBounds.Q.H
