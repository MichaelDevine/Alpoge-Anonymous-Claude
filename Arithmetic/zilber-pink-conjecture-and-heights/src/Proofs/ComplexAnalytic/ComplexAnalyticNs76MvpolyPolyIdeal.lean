import Proofs.ComplexAnalytic.ComplexAnalyticNs76ComplexAnalyticExists
import Proofs.MatrixLinear.ComplexAnalyticNs76CardIff48

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3718.ComplexAnalyticNs76
open PureShimura PureShimuraBounds.K PureShimuraBounds.U.CoreArithmeticNs1482 TensorLiouvilleNs194 PolynomialRingsNs2102 U.CoreArithmeticNs16 MvPolynomial
attribute [local irreducible] A

theorem mvpolyPolyIdealDef_138 {σ : Type} {P : MvPolynomial σ ℂ} {x y : ℕ} (p : PolynomialRingsNs8 x P) (l : x ≤ y) : PolynomialRingsNs8 y P := ⟨p.1.trans l, fun i => artin_galois_le_lem_3056 (p.2 i) l⟩
section
variable {D : PolynomialRingsNs280} {M k r j N m c : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (matrixLinearDef_768 D.n)}
theorem complex_analytic_prop_of_analytic_lem_6 (g2 : IsCardLePred100) (artin_galois_eq_lem_6500 : IsArtinGaloisExistsPred38) (separable_eq_lem_16 : CoreArithmeticNs1006) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {R : ℕ} (b : ContainsSpecialLinear R) {ι : Type} {_ : Fintype ι} {Z : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ}
    {η : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ} {r' l n : ℕ} {witt_fld : Fin r' → MatrixLinearNs718 D.L D.y₀ → ℂ} {θ' : Fin n → MatrixLinearNs718 D.L D.y₀ → ℂ} {h_step_hyp_47426 a ζ ζ₁}
    (d1 : IsArtinGaloisEqPred1512 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20) (IsPolynomialRingsExistsPred280 D.X η Z)) (ch : ComplexAnalyticNs30 D η witt_fld h_step_hyp_47426 1 l a) (core_arithmetic_le_lem_2850 : MatrixLinearNs92 D.X η fun y => MatrixLinearNs98 a (η y)) (core_arithmetic_le_lem_3670 : MatrixLinearNs92 D.X Z h_step_hyp_47426) (x : ComplexAnalyticNs6.ComplexAnalyticNs30 D)
    (li : AnalyticOnNhd ℂ (fun v => η (x.pt v)) x.Ω ∧ sum_eq_lem_420 x.Ω (fun v => η (x.pt v)) ∧ IsAnalyticExistsPred x.Ω fun v => η (x.pt v))
    (d2 : IsArtinGaloisEqPred1512 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20) (· ∈ ArtinGaloisNs2926 D.X fun y => MatrixLinearNs98 a (η y))) (n1 : m ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20) (polynomial_rings_not_lem_24 : Fintype.card ι ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20)
    (convexMeasureDef_106 : l ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20) (mG : MvpolyPolyStruct254 D.L D.y₀ witt_fld Γ ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20) ζ) (f : Fin n ≃ ι) (combinatoricsGraphDef_290 : MvpolyPolyStruct254 D.L D.y₀ θ' (D.core_arithmetic_eq_of_matrix_lem_476 M) ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20) ζ₁)
    (polynomial_rings_prop_lem_1164 : ∀ y ∈ D.X, cone_2 D.L D.y₀ θ' {y} = ArtinGaloisNs2926 {y} fun x => Z x ∘ f) : CoreArithmeticNs6 D.L D.y₀ witt_fld Γ M ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 40) := by
  have e1 : A 1 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 25 := (abs_sum_eq_lem_10 g b 20 1 le_rfl).trans (coreArithmeticDef_1832 g b).up
  have e2 : A 90 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 25) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 35 := (abs_sum_eq_lem_10 g b 25 10 le_rfl).trans (coreArithmeticDef_1832 g b).up
  have matrix_linear_eq_lem_9940 : A 9 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 35) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 36 := (abs_sum_eq_lem_10 g b 35 1 le_rfl).trans (coreArithmeticDef_1832 g b).up
  have matrix_linear_eq_lem_662 : A 20 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 36) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 39 := (abs_sum_eq_lem_10 g b 36 3 le_rfl).trans (coreArithmeticDef_1832 g b).up
  have matrix_linear_eq_lem_8308 : A 9 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 39) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 40 := (abs_sum_eq_lem_10 g b 39 1 le_rfl).trans (coreArithmeticDef_1832 g b).up
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) m 20 := ⟨n1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (Fintype.card ι) 20 := ⟨polynomial_rings_not_lem_24⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) l 20 := ⟨convexMeasureDef_106⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) r' 20 := ⟨mG.card⟩
  obtain ⟨a', x1, core_arithmetic_le_lem_5742⟩ := complex_analytic_exists_of_mvpoly_poly_lem_4 x li.1 li.2.1 li.2.2 ch.hom.1 ch.hom.2 core_arithmetic_le_lem_2850 ((coreArithmeticDef_1832 g b).abs_lt_lem_418 25) (absDef _ _ _) (absDef _ _ _) (absDef _ _ _)
    (P.matrix_linear_eq_lem_5486 (matrix_linear_iff_of_submodule_lem_24 ((coreArithmeticDef_1832 g b).abs_lt_lem_418 20) (absDef _ _ _) polynomial_rings_not_lem_24 d1) e1) (P.matrix_linear_eq_lem_5486 d2 (coreArithmeticDef_1832 g b).up)
  have d3 := artin_galois_eq_lem_6500 _ ι (Fin r') D.X Z h_step_hyp_47426 _ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 36) (absDef _ _ _) (P.matrix_linear_eq_lem_5486 (g2 D (Fin m) ι r' η witt_fld h_step_hyp_47426 1 l a' Z _ ⟨ch.cone,
    ⟨one_pos, fun m => (x1 m).1⟩, fun y u => G.matrix_linear_eq_lem_12252 (ch.par y u) (core_arithmetic_le_lem_5742 y u), ch.inv⟩ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 35) (absDef _ _ _) (fun m => mvpolyPolyIdealDef_138 (x1 m).2 e2)
    (P.matrix_linear_eq_lem_5486 d1 (coreArithmeticDef_1832 g b).up)) matrix_linear_eq_lem_9940) core_arithmetic_le_lem_3670
  obtain ⟨ξ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := separable_eq_lem_16 _ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 39)
  refine ⟨n, θ', ξ, {P | (∀ i, PolynomialRingsNs8 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 39) (P i)) ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ t' : ℂ, MatrixLinearNs98 P (t • h_step_hyp_47426 y) = t' • (Z y ∘ f)},
    mvpoly_poly_eq_lem_212 (matrix_linear_ne_zero_lem_38 _ _ _ _ _ _ _ (mvpoly_poly_eq_lem_212 mG (coreArithmeticDef_1832 g b).up)) matrix_linear_eq_lem_8308, complex_analytic_iff_lem_44.1 (mvpoly_poly_eq_lem_212 (matrix_linear_ne_zero_lem_38 _ _ _ _ _ _ _ (mvpoly_poly_eq_lem_212 combinatoricsGraphDef_290 (coreArithmeticDef_1832 g b).up)) matrix_linear_eq_lem_8308),
    fun P h i => ⟨mvpolyPolyIdealDef_138 (h.1 i) (coreArithmeticDef_1832 g b).up, fun d => matrix_linear_mem_lem_1776 _ ((h.1 i).2 d)⟩, fun y u x v => ?_⟩
  obtain ⟨z, rfl : z = y, t, t0, rfl⟩ := (ch.cone y u).le v
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := d3 _ ⟨z, u, t, t0, rfl⟩
  exact ⟨fun P h => (h.2 z u t t0).elim fun t' e => (eq_or_ne t' 0).imp (fun o => by rw [e, o, zero_smul]) fun o => (polynomial_rings_prop_lem_1164 z u).ge ⟨z, rfl, t', o, e⟩,
    P ∘ f, ⟨fun i => mvpolyPolyIdealDef_138 (p1 _) matrix_linear_eq_lem_662, fun y u t o => by
      obtain ⟨t', e⟩ := core_arithmetic_ne_zero_lem_70 y u t o
      exact ⟨t', funext fun i => congrFun e (f i)⟩⟩,
    fun h => p2 (funext (f.surjective.forall.2 fun i => congrFun h i))⟩
variable (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k)
include M0 LinearRecurrenceNs110 B wt
theorem polynomial_rings_le_lem_124 (polynomial_rings_eq_lem_3886 : mvpolyPolyDef_1148) (re : LinIndepAbsStruct) (finrankDef_12 : IsArtinGaloisExistsPred424) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 1) (z : ContainsSpecialLinear c) (l : r + 1 + 0 ≤ c) (l' : k ≤ c)
    (matrix_exists_lem_224 : IsArtinGaloisEqPred1512 c (· ∈ ArtinGaloisNs2926 D.X θ)) : ∃ (n : ℕ) (f : Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin 0)) (θ' : Fin n → MatrixLinearNs718 D.L D.y₀ → ℂ) (ζ : ℂ),
      MvpolyPolyStruct254 D.L D.y₀ θ' (D.core_arithmetic_eq_of_matrix_lem_476 M) (A 20 (A 1 c)) ζ ∧ ∀ y ∈ D.X, cone_2 D.L D.y₀ θ' {y} = ArtinGaloisNs2926 {y} fun x => artinGaloisDef_98 𝒯 1 (θ x) Fin.elim0 ∘ f := by
  obtain ⟨c2, p2, polynomial_rings_le_lem_1078⟩ := PolynomialRingsNs2102.ComplexAnalyticNs76.triv (D := D) (M := M) (k := k) (j := 1) (θ := θ) z
  have complexAnalyticDef_134 : 65536 ≤ A 1 c := Nat.le_trans z (PolynomialRingsNs2102.ComplexAnalyticNs76.abelianHeightsDef_64 c)
  obtain ⟨ζ, finrankDef_12⟩ := finrankDef_12 (A 1 c) complexAnalyticDef_134
  obtain ⟨n, l₂, ⟨e⟩⟩ := PolynomialRingsNs2102.ComplexAnalyticNs76.matrix_linear_exists_lem_1324 (𝒯 := 𝒯) (j := 1) (m := 0) z l l'
  obtain ⟨θ', combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ := @finrankDef_12 D (D.core_arithmetic_eq_of_matrix_lem_476 M) le (k * (1 + 1)) _ (_) (fun y => artinGaloisDef_98 𝒯 1 (θ y) Fin.elim0) n e (Nat.mul_pos wt.1 two_pos) l₂
    (polynomial_rings_eq_lem_3886 D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 _ c one_pos z l matrix_exists_lem_224 p2 c2 polynomial_rings_le_lem_1078)
    (re D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 one_pos c2)
  exact ⟨n, e, θ', ζ, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩
theorem polynomial_rings_iff_lem_290 (idealSubmoduleDef : IsArtinGaloisExistsPred236) (sh : IsArtinGaloisExistsPred316) {F : ℕ → ℕ} {R R' : ℕ} (Q : PolynomialRingsNs1402.CoreArithmeticNs842 F D R) (h : R ≤ R') (v : CoreArithmeticNs3740.ConvexMeasureCellNs8 D Γ R') (le : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M)
    (i0 : Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M) ≠ 0) (z : ContainsSpecialLinear c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.deriv_eq_zero_lem D, ∃ (u : _ → Fin (Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M)) → Fin m → ℂ), ∃ o,
      ConvexMeasureNs1758 D M (k * j) u Γ o ∧ PolynomialRingsNs852 D Γ (k * j) (u · o) :=
  sh D M (k * j) _ Γ le LinearRecurrenceNs110 i0 (fun n f => Q.dim R' h Γ _ n f v)
    (idealSubmoduleDef D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (idealSubmoduleDef : IsArtinGaloisExistsPred236) (polynomial_rings_eq_lem_3886 : mvpolyPolyDef_1148) (re : LinIndepAbsStruct) (finrankDef_12 : IsArtinGaloisExistsPred424) (sh : IsArtinGaloisExistsPred316) (matrix_linear_le_lem_2338 : IsSubmoduleIffPred8) (complex_analytic_exists_lem_62 : IsAnalyticLtPred2) (polynomial_rings_le_lem_456 : IsCardNormExistsPred) (g1 : IsArtinGaloisLePred78) (g2 : IsCardLePred100)
    (artin_galois_eq_lem_6500 : IsArtinGaloisExistsPred38) (separable_eq_lem_16 : CoreArithmeticNs1006) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {R : ℕ} (b : ContainsSpecialLinear R) (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 a)
    (Q : PolynomialRingsNs1402.CoreArithmeticNs842 F D ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1)) (primeDef_258 : WittSubspaceNs16 D.L D.y₀ Γ R) (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2) (polynomial_rings_not_lem_24 : k ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2)
    (matrix_exists_lem_224 : IsArtinGaloisEqPred1512 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 9) (· ∈ ArtinGaloisNs2926 D.X θ)) {s r' : ℕ} {Θ : Fin r' → MatrixLinearNs718 D.L D.y₀ → ℂ} {ζ : ℂ} (hs : s ≤ R)
    (mG : MvpolyPolyStruct254 D.L D.y₀ Θ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) s ζ) : CoreArithmeticNs6 D.L D.y₀ Θ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) M ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 40) := by
  have e0 : A 1 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 3 := (abs_sum_eq_lem_10 g b 2 1 le_rfl).trans (coreArithmeticDef_1832 g b).up
  have e1 : A 20 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 12) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15 := (abs_sum_eq_lem_10 g b 12 3 le_rfl).trans (coreArithmeticDef_1832 g b).up
  have e2 : A 9 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20 := (abs_sum_eq_lem_10 g b 15 1 le_rfl).trans (coreArithmeticDef_1832 g b).up
  have matrix_linear_eq_lem_9940 : A 1 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 16 := (abs_sum_eq_lem_10 g b 15 1 le_rfl).trans (coreArithmeticDef_1832 g b).up
  have matrix_linear_eq_lem_662 : A 20 (A 1 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15)) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20 := (abs_sum_eq_lem_10 g b 16 3 matrix_linear_eq_lem_9940).trans (coreArithmeticDef_1832 g b).up
  have mvpoly_poly_tot_deg_le_lem_236 : IsArtinGaloisEqPred1512 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15) (· ∈ ArtinGaloisNs2926 D.X θ) := P.matrix_linear_eq_lem_5486 matrix_exists_lem_224 (coreArithmeticDef_1832 g b).up
  obtain ⟨T, t1, t2⟩ := primeDef_258.2
  obtain ⟨i0, core_arithmetic_le_lem_4728⟩ := IsArtinGaloisLtPred2 (Λ := D.core_arithmetic_eq_of_matrix_lem_476 M) fun γ u => t2 γ (((PureShimura.L.card_abs_eq_lem_4 D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 core_arithmetic_le_lem_4728
  have v := CoreArithmeticNs3740.J.polynomial_rings_prop_lem_952 (D := D) PureShimura.L.card_abs_eq_lem_4 M0
  rw [inf_eq_left.2 (le 3 LinearRecurrenceNs110)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.core_arithmetic_eq_of_matrix_lem_476 3) inf_le_right (le 3 LinearRecurrenceNs110)
  obtain ⟨j, coreArithmeticDef_1900⟩ : ∃ j, j = s.factorial * A 1 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2) := ⟨_, rfl⟩
  have ja : A 1 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2) ≤ j := (Nat.le_mul_of_pos_left _ s.factorial_pos).trans coreArithmeticDef_1900.ge
  have ideal_zmod_eventually_lem : 0 < j := (Nat.zero_le _).trans_lt ((PolynomialRingsNs2102.ComplexAnalyticNs76.matrix_linear_le_lem_612 _).trans_le ja)
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) s 0 := ⟨hs⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) r' 0 := ⟨mG.card.trans hs⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) M 0 := ⟨l⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) D.n 0 := ⟨l'⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) r 2 := ⟨n1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) k 2 := ⟨polynomial_rings_not_lem_24⟩
  have a0 : s.factorial * (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 3 ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 4 := absDef _ _ _
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) j 4 := ⟨coreArithmeticDef_1900.le.trans ((Nat.mul_le_mul_left _ e0).trans a0)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 3 := absDef _ _ _
  obtain ⟨m, m1, u, q, IsNormLePred22, matrix_linear_eq_lem_4104⟩ := polynomial_rings_iff_lem_290 M0 LinearRecurrenceNs110 B wt idealSubmoduleDef sh Q (R' := (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 3) (coreArithmeticDef_1832 g b).up ⟨inf_le_right.trans (le 3 LinearRecurrenceNs110),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (core_arithmetic_le_lem_4728.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((coreArithmeticDef_1832 g b).abs_lt_lem_418 2) (absDef _ _ _) n1 polynomial_rings_not_lem_24 ja
  generalize (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M).relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M) = N at u q IsNormLePred22 matrix_linear_eq_lem_4104 core_arithmetic_le_lem_4728
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) N 0 := ⟨core_arithmetic_le_lem_4728.trans t1⟩
  have a2 : (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 4 * (k * j + 1) ^ D.n ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 9 := absDef _ _ _
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((coreArithmeticDef_1832 g b).computable_eq_lem_30 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 12 := absDef _ _ _
  have polynomial_rings_le_lem_1128 : r + j + m ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15 := absDef _ _ _
  have polynomial_rings_le_lem_1056 : F ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 12 := ((coreArithmeticDef_1832 g b).computable_eq_lem_30 1).ge.trans (coreArithmeticDef_1832 g b).up
  obtain ⟨Φ, u', q', p1, c1, matrix_linear_eventually_lem_124, poly_prop_of_coeff_lem_4⟩ := matrix_linear_le_lem_2338 D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt j N m u _ q _ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 12) a3
    (PolynomialRingsNs1402.core_arithmetic_le_lem_6114 (Q.gen _ le_rfl M ⟨M0, LinearRecurrenceNs110, absDef _ _ _⟩) polynomial_rings_le_lem_1056) (P.matrix_linear_eq_lem_5486 matrix_exists_lem_224 (coreArithmeticDef_1832 g b).up) IsNormLePred22 matrix_linear_eq_lem_4104
  have polynomial_rings_exists_lem_148 : s + k * j ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15 := absDef _ _ _
  have a7 : r + 1 ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 15 := absDef _ _ _
  obtain ⟨h_step_hyp_47426, t, a, l1, ch, core_arithmetic_le_lem_2850, d2, core_arithmetic_le_lem_3670⟩ := polynomial_rings_le_lem_456 D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt one _ inf_le_right j m (u' · q') r' Θ s _ ζ ideal_zmod_eventually_lem ⟨_, coreArithmeticDef_1900⟩ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 15) polynomial_rings_exists_lem_148 poly_prop_of_coeff_lem_4
    (matrix_linear_eventually_lem_124.2.imp fun _ h y u => (norm_le_pi_norm _ q').trans (h y u)) mG
  obtain ⟨n, f, θ', ζ₁, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ := polynomial_rings_le_lem_124 M0 LinearRecurrenceNs110 B wt polynomial_rings_eq_lem_3886 re finrankDef_12 one (le 1 (one_dvd M)) ((coreArithmeticDef_1832 g b).abs_lt_lem_418 15) a7 (absDef _ _ _) mvpoly_poly_tot_deg_le_lem_236
  obtain ⟨x, -⟩ := matrix_linear_le_lem_368 D
  have d1 := P.matrix_linear_eq_lem_5486 (g1 D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt j N m u' _ q' Φ _ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 15) polynomial_rings_le_lem_1128 mvpoly_poly_tot_deg_le_lem_236 (mvpolyPolyIdealDef_138 p1 e1) c1 matrix_linear_eventually_lem_124) e2
  exact complex_analytic_prop_of_analytic_lem_6 g2 artin_galois_eq_lem_6500 separable_eq_lem_16 g b d1 ch core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 x (complex_analytic_exists_lem_62 D M k r θ 𝒯 M0 LinearRecurrenceNs110 B wt j N m u' _ q' ideal_zmod_eventually_lem c1 poly_prop_of_coeff_lem_4 x) (P.matrix_linear_eq_lem_5486 d2 e2) (absDef _ _ _) (absDef _ _ _)
    (l1.trans (coreArithmeticDef_1832 g b).up) (mvpoly_poly_eq_lem_212 mG (absDef _ _ _)) f (mvpoly_poly_eq_lem_212 combinatoricsGraphDef_290 matrix_linear_eq_lem_662) polynomial_rings_prop_lem_1164
end
theorem IsCoreArithmeticEqPred2 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsComplexAnalyticEqPred66 := fun idealSubmoduleDef polynomial_rings_eq_lem_3886 re finrankDef_12 sh matrix_linear_le_lem_2338 complex_analytic_exists_lem_62 polynomial_rings_le_lem_456 g1 g2 artin_galois_eq_lem_6500 separable_eq_lem_16 F ok al n L J M s m sl M0 LinearRecurrenceNs110 l Γ primeDef_258 r' Θ ζ mG => by
  have g := ok.matrixLinearDef_1292.1.toPolynomialRingsNs712
  have b : ContainsSpecialLinear (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i := fun i => le_self_add.trans ((coreArithmeticDef_1832 g b).up (Nat.zero_le i))
  have matrix_linear_exists_lem_1100 : ∀ i, ConvexMeasurePermNs L ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ok.sumDef_200 n L _ b (matrix_linear_exists_lem_1100 0) J m
  rw [← artin_galois_eq_lem_1026 (artin_galois_mem_lem_216 L mvpolyPolyDef_950)] at mG ⊢
  obtain ⟨witt_fld, submodule_eq_lem_196, back⟩ := matrix_linear_eq_lem_120 mvpolyPolyDef_950 Θ
  replace mG := (submodule_eq_lem_196 ..).2 mG
  have a0 : (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 40 + 1 ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 99 := absDef _ _ _
  refine ⟨(coreArithmeticDef_1832 g b).convex_measure_le_lem_54 40, a0.trans (G.artin_galois_le_lem_3654 g ok.matrixLinearDef_1292.2 s b), o 40, (coreArithmeticDef_1832 g b).abs_lt_lem_418 40, back _ _ _ ?_⟩
  clear submodule_eq_lem_196 back a0
  replace primeDef_258 : WittSubspaceNs16 L J' Γ s := by
    unfold WittSubspaceNs16 at primeDef_258 ⊢
    rwa [mvpoly_poly_eq_lem_2572 (artin_galois_mem_lem_216 L mvpolyPolyDef_950)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : PolynomialRingsNs280, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ mvpolyPolyDef_950⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : ArtinGaloisNs818 D ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) := ⟨(coreArithmeticDef_1832 g b).abs_lt_lem_418 1, matrix_linear_exists_lem_1100 1, core_arithmetic_eq_lem_9840⟩
  have lv : ConvexMeasureSitesNs M ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) := ⟨M0, LinearRecurrenceNs110, l.trans (o 1)⟩
  obtain ⟨S, N, core_arithmetic_le_lem_4224⟩ := artin_galois_exists_lem_848 ok.finrankDef_12
  have e2 := (coreArithmeticDef_1832 g b).computable_eq_lem_30 1
  have u0 : artinGaloisDef_144 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2 := (ok.matrixLinearDef_1292.1.linear_recurrence_eq_lem_96 _).trans e2.ge
  obtain ⟨n1, ⟨k, polynomial_rings_not_lem_24, -, linear_recurrence_eq_lem_476, polynomial_rings_iff_lem_218, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.artin_galois_exists_lem_744 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.matrixLinearDef_1292 D D α 0 M M _ sd sd lv lv a1 (fun _ => artin_galois_le_lem_174 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have matrix_exists_lem_224 : IsArtinGaloisEqPred1512 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 9) (· ∈ ArtinGaloisNs2926 D.X ((S.C D).θ M)) := P.matrix_linear_eq_lem_5486 ((((CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_1832 g b) (P.matrix_linear_eq_lem_5486 gp u0)).comp _
    (fun x => (x, x)) _).polynomial_rings_eq_lem_78 fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((coreArithmeticDef_1832 g b).up (by decide))
  have B := ((S.C D).base M M0 LinearRecurrenceNs110).1
  have artinGaloisDef_260 := fun γ => ((PureShimura.L.card_abs_eq_lem_4 D M).1 γ).1
  have le : ∀ a, a ∣ M → D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 a := fun a d γ u =>
    ((PureShimura.L.card_abs_eq_lem_4 D a).1 γ).2 ⟨(artinGaloisDef_260 γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((artinGaloisDef_260 γ u).2 i j)⟩
  have wt : AbelianHeightsNs16.ConvexMeasureNs1494 D M ((S.C D).θ M) k := ⟨linear_recurrence_eq_lem_476, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 (PolynomialRingsNs1908.polynomial_rings_eq_of_mvpoly_poly_lem_42 polynomial_rings_iff_lem_218 p).1 e, fun γ u y v => by
    rw [e y v, e _ ((artinGaloisDef_260 γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (PolynomialRingsNs1908.polynomial_rings_eq_of_mvpoly_poly_lem_42 polynomial_rings_iff_lem_218 p).2 γ u y v⟩⟩⟩
  exact mid M0 LinearRecurrenceNs110 B wt matrix_linear_le_lem_368 idealSubmoduleDef polynomial_rings_eq_lem_3886 re finrankDef_12 sh matrix_linear_le_lem_2338 complex_analytic_exists_lem_62 polynomial_rings_le_lem_456 g1 g2 artin_galois_eq_lem_6500 separable_eq_lem_16 g b one le (al D _ sd).1 ⟨primeDef_258.1, primeDef_258.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩
    (l.trans (o 0)) (matrix_linear_exists_lem_1100 0).1 (n1.trans u0) (polynomial_rings_not_lem_24.trans u0) matrix_exists_lem_224 (o 0) mG

end PureShimuraBounds.CoreArithmeticNs3718.ComplexAnalyticNs76
