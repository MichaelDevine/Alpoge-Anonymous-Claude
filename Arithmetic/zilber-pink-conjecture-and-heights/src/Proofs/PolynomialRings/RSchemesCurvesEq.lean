import Proofs.CoreArithmetic.RCoreArithmetic2060
import Proofs.PolynomialRings.PolynomialRingsNs1790MatrixLinearLe
import Proofs.PolynomialRings.PolynomialRingsNs1764AbelianHeightsLe

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.R
open Matrix Complex MvPolynomial PureShimura PureShimura.H PureShimura.PolynomialRingsNs280 NumberField
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 ArtinGaloisClosureNs tensor_liouville_le_lem_2)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 AnalyticMvpolyPolyStruct IsMultiplicativeSpectrumPoint)
open OptimalSubvarieties.MatrixLinearNs1842 (IsMvpolyPolyCoeffNeZeroPred ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94)
open Classical in
def IsSchemesCurvesEqPred352 : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ p)) →
  PureShimuraBounds.ContainsSpecialLinear X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → PureShimuraBounds.PolynomialRingsNs768.PolynomialRingsNs1590 C ζ m₀ X → (∀ ψ ∈ Ψ, PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs3798 t (N * ψ) X) →
  ∀ a m (I : CoreArithmeticNs30 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : CoreArithmeticNs226),
    CoreArithmeticNs786 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → ArtinGaloisNs1958 I ζ x (fun i => y i) → CoreArithmeticNs1418.E 9 X ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    IsArtinGaloisPropPred134 I ζ m₀ (CoreArithmeticNs1418.E 9 X) P x y 𝒬
end MixedShimura.R
namespace PureShimura.H.PolynomialRingsNs1790.PolynomialRingsNs1764
open MvPolynomial MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 PureShimura.H.PolynomialRingsNs2178 PureShimura.H.PolynomialRingsNs296 PureShimura.H.ArtinGaloisNs2130 PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372.CurveReduction hiding PolynomialRingsNs1260
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open CoreArithmeticNs1418 (E)
open PureShimuraBounds.PolynomialRingsNs768 (CoreArithmeticNs3798)

open Classical in
theorem matrix_linear_eq_of_inj_lem_16 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (hm : IsMvpolyPolyExistsPred98) (core_arithmetic_prop_of_prime_lem_8 : IsIdealExistsPred12) (pu : IsMvpolyPolyCoeffEqZeroPred8) (polynomial_rings_prop_of_mvpoly_poly_lem_814 : PureShimura.N.IsValProdExistsPred2) : MixedShimura.R.IsSchemesCurvesEqPred352 := by
  intro D C ζ hz m₀ n N e M B K _ _ _ j Ψ t b c₀ p hp MatrixLinearNs996 e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = h_eq_hyp_2736
  intro hb hB lt fr hψ
  have h0 : Ψ ⊆ h_eq_hyp_2736 := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  have h2 : ∀ ψ ∈ h_eq_hyp_2736, CoreArithmeticNs3798 t (N * ψ) B := fun ψ h => ((@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ h)).elim
    (fun h => by rw [h, mul_zero]; exact PureShimuraBounds.PolynomialRingsNs768.polynomial_rings_le_lem_1154 hB) (hψ _)
  have h3 : h_eq_hyp_2736.card ≤ B := hΨ ▸ (@Finset.card_insert_le _ _ (_) _).trans (by omega)
  have cr : Fintype.card (Fin (C.r 3)) ≤ B := by rw [Fintype.card_fin]; omega
  obtain ⟨q, hq, eq⟩ := PureShimuraBounds.PolynomialRingsNs768.polynomial_rings_exists_of_card_lem_4 hB (T := t) (a := fun c => N * b (some c)) cr fun c => h2 _ (hb _).1
  obtain ⟨W, combinatoricsGraphDef_634, polynomial_rings_prop_lem_1164, combinatoricsGraphDef_180, v0, v1, v2, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, v6, h_step_hyp_39770⟩ := abelian_heights_le_lem_14 hB (N := N) (M := M) (n := n) (by omega) (by omega) (by omega)
  generalize E 1 B = c1 at hq v1
  have x1 := (PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const (X := W) e).mul .polynomial_rings_eq_lem_6
  have core_arithmetic_le_lem_5742 := x1.mul .polynomial_rings_eq_lem_6
  have core_arithmetic_le_lem_1694 := (core_arithmetic_le_lem_5742.add .polynomial_rings_eq_lem_6).add (PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const (X := W) (c1 + N * M + 1))
  have matrix_linear_mem_lem_1776 := (core_arithmetic_le_lem_1694.IsMvpolyPolyCoeffNeZeroPred.IsMvpolyPolyCoeffNeZeroPred.add (PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const (X := W) 1)).add (((((PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const (X := W) (n ^ n)).mul core_arithmetic_le_lem_1694).pow
    (Fintype.card (Fin (C.r 3)))).mul core_arithmetic_le_lem_1694).pow 2)
  have core_arithmetic_le_lem_5916 := (PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const (X := W) m₀).mul .polynomial_rings_eq_lem_6
  have h4 := ((((PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const (X := W) (N * M)).add (PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.polynomial_rings_eq_lem_6.pow B)).add (x1.add (core_arithmetic_le_lem_5742.mul core_arithmetic_le_lem_5742))).add
    ((core_arithmetic_le_lem_5916.mul core_arithmetic_le_lem_5916).mul (((matrix_linear_mem_lem_1776.mul matrix_linear_mem_lem_1776).mul (matrix_linear_mem_lem_1776.mul matrix_linear_mem_lem_1776)).add ((matrix_linear_mem_lem_1776.add (PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const (X := W) 1)).mul matrix_linear_mem_lem_1776)))).ex combinatoricsGraphDef_180
  rw [matrix_linear_le_lem_1238] at h4
  generalize E 9 B = matrix_linear_eq_lem_12148 at primeSpectrumIdealPrimeDef_4 h_step_hyp_39770
  refine fun a m I s s' x k _ y P 𝒬 tow hI ht' loc mvpoly_poly_eq_lem_1628 z0 r1 r2 matrix_linear_le_lem_238 hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl WittSubspaceNs1126 => ?_⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_312 O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  obtain ⟨𝓔, g1, g2⟩ := core_arithmetic_prop_lem_2 hB j h_eq_hyp_2736 ht.1 (fun r => h0 (tow.2.1 r)) h3 MatrixLinearNs996 (by omega) h2
  rw [v6] at g1
  replace h4 := h4 (P + Y) (by omega)
  obtain ⟨L, _, _, _, i, J, T, hT, matrix_eq_zero_lem_168, mon, tr⟩ := artin_galois_eq_lem_7100 ht j fun r => e * Nat.card Λ.G * a (t r)
  have abelianHeightsDef_240 : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ abelianHeightsDef_240
  have ju : ∀ o, J (i (b o) / M) = mvpolyPolyDef_1280 C ζ I.c₀ p o := fun o => by
    rw [map_div₀, matrix_eq_zero_lem_168, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := polynomial_rings_exists_lem_492 Λ hp p0 J fun c => ju (some c)
  have mvpolyPolyDef_502 : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have zmodDef_180 : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e mvpolyPolyDef_502) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, matrix_linear_le_lem_1950, val_fld_864⟩ := polynomial_rings_prop_of_card_lem_8 hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (polynomial_rings_eq_lem_1980 hq' (by omega)) (polynomial_rings_eq_lem_1980 hq (by omega)) (mul_pos MatrixLinearNs996 M0) (polynomial_rings_le_lem_1166 Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((CoreArithmeticNs1650.polynomialRingsDef_42 _).pow _).mul (CoreArithmeticNs1650.polynomialRingsDef_42 _)).mono (by have := zmodDef_180 (ha _ (tow.2.1 r)).le; omega) (by simpa using polynomial_rings_le_lem_1470 _),
        mul_mem (pow_mem (artin_galois_mem_lem_278 T _) _) (artin_galois_mem_lem_278 T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show mvpolyPolyDef_146 (fun r => i (t r)) = i.comp (mvpolyPolyDef_146 t) from RingHom.ext fun f => (matrix_linear_eq_lem_3166 i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 matrix_linear_le_lem_1950 val_fld_864
  generalize IsConvexMeasureExistsPred82 : IsMvpolyPolyCoeffNeZeroPred (IsMvpolyPolyCoeffNeZeroPred Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at val_fld_864
  have S : AbelianHeightsNs16 Λ I.c₀ p Ψ t N e M ((N * M) ^ IsMvpolyPolyCoeffNeZeroPred Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (val_fld_864 _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (mvpolyPolyDef_146 T) (((N * M) ^ IsMvpolyPolyCoeffNeZeroPred Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (val_fld_864 _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := mvpoly_poly_coeff_exists_lem_20 hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos MatrixLinearNs996 M0) _).ne')
      (sub_ne_zero.2 h)) (polynomial_rings_eq_lem_5032 this.1 (by omega)) ((card_le_lem_914 hT this.2).trans (by omega))
    exact ⟨N', polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 polynomial_rings_not_lem_24 using key
  obtain ⟨NF, linear_recurrence_eq_lem_96, f1, f2⟩ := fr l Y Λ WittSubspaceNs1126 p hp _ p0
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos MatrixLinearNs996 M0) linear_recurrence_eq_lem_96) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    polynomial_rings_le_lem_1166 (abs_le_of_matrix_lem_44 (abs_le_of_matrix_lem_44 (abs_le_of_matrix_lem_44 Nat.lt_two_pow_self.le (polynomial_rings_le_lem_1166 f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) B)))
      (abs_le_of_matrix_lem_44 (polynomial_rings_le_lem_1166 Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e mvpolyPolyDef_502)) (polynomial_rings_le_lem_194 (zmodDef_180 le_rfl))))
      (polynomial_rings_le_lem_1166 (card_prod_exists_lem_4 n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v matrix_linear_le_lem_378 => ⟨0, fun h_step_hyp_54108 O h _ nd hO => ?_⟩⟩
  obtain ⟨complexAnalyticDef_38, complexAnalyticDef_128, π, j', ideal_zmod_eventually_lem, matrix_linear_eq_lem_5414, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388⟩ := hQ h_step_hyp_54108 h
  rw [← hO] at complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 h_le_hyp_11112 mvpolyPolyDef_388
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy matrix_linear_le_lem_2338
  replace matrix_linear_le_lem_2338 : ∀ f, PolynomialRingsNs8 f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    matrix_linear_le_lem_2338 f a ((matrix_linear_eq_lem_3166 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := polynomialRingsDef_562 hO nd
  have matrixLinearDef_96 := polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) u
  have ub := polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) matrixLinearDef_96
  have IsSubmoduleAbsExistsPred82 := polynomial_rings_prop_of_supp_lem_6 (dvd_mul_left _ _) matrixLinearDef_96
  have core_arithmetic_le_lem_1128 := polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) ub
  have matrix_linear_mem_lem_1776 : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have tensorPower : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_20, map_pow, map_pow] at h; exact h
  have linear_recurrence_eq_lem_486 : ∀ f : MvPolynomial h_eq_hyp_2736 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    g2 F G.j _ fun f hf => (aeval_rename _ _ _).symm.trans (matrix_linear_le_lem_2338 (rename (fun ψ : h_eq_hyp_2736 => s ψ) f)
      (PureShimuraBounds.PolynomialRingsNs768.coeff_tot_deg_eq_of_mvpoly_poly_lem_12 _ (polynomial_rings_eq_lem_1320 (g1 f hf).1 (by omega))) ((aeval_rename _ _ _).trans (r1 f (g1 f hf).2)))
  clear g1 g2
  have linear_recurrence_eq_lem_500 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using matrix_linear_le_lem_2338 _ (polynomial_rings_eq_lem_1320 (mvpoly_poly_le_lem_288 (polynomial_rings_eq_lem_1320 (mvpoly_poly_eq_lem_2430 (s (b o))) (Nat.le_add_left 1 M)) (polynomial_rings_eq_lem_1784
        (mvpoly_poly_eq_lem_1600 (n := M) Nat.lt_two_pow_self.le) (mvpoly_poly_eq_lem_2430 (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have linear_recurrence_eq_lem_320 : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using matrix_linear_le_lem_2338 _ ((((MatrixLinearNs1270.X (s (t r))).mono (by omega) le_rfl).core_arithmetic_prop_lem_12 ((((MatrixLinearNs1270.X I.z).pow (a (t r))).mul
        (MatrixLinearNs1270.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using polynomial_rings_le_lem_14 (a := 1) (b := P) (by omega))) (by simp [matrix_linear_le_lem_238])
  have linear_recurrence_eq_lem_844 : ∀ z, V z ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 fun o => i (b o) / M := fun z => polynomial_rings_lt_lem_250 (.id L)
    (fun c => artin_galois_mem_lem_346 (fun o => i (b o) / M) (some c)) (poly_coeff_iff_lem_4.2 ⟨q', hq'.1, (hV z).2⟩)
  have linear_recurrence_eq_lem_372 : ξ I.z ≠ 0 := fun h => matrix_linear_mem_lem_1776 ((hy _).symm.trans (by rw [h, artin_galois_eq_zero_lem_6]))
  obtain ⟨φ, g, matrixLinearDef_936, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := S.IsConvexMeasureExistsPred2 tr h0 (fun o => ⟨(hb o).1, hu o⟩) linear_recurrence_eq_lem_844 G ok linear_recurrence_eq_lem_372 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  obtain ⟨q'', V', hq'', hV'⟩ := polynomial_rings_exists_lem_492 Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.IsMatrixLinearLePred76 artin_galois_eq_lem_6502 core_arithmetic_prop_of_prime_lem_8 pu polynomial_rings_prop_of_mvpoly_poly_lem_814 loc matrix_linear_le_lem_378 lp matrix_linear_mem_lem_1776 complexAnalyticDef_38 (fun ψ h => ⟨(complexAnalyticDef_128 ψ h).1.le, tensorPower (complexAnalyticDef_128 ψ h).2⟩) ((MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_312 O _ _).1 complexAnalyticDef_66)
    (fun z h c => (MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_42 O _ _ _).1 (h_le_hyp_11112 ⟨z, h⟩ ((MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_312 O _ _).2 c))) (tensorPower mvpolyPolyDef_388)
    (Nat.not_dvd_of_pos_of_lt ideal_zmod_eventually_lem (by omega)) f2 ?_ (polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) IsSubmoduleAbsExistsPred82) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g matrixLinearDef_936 g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, core_arithmetic_le_lem_1128, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) core_arithmetic_le_lem_1128, polynomial_rings_prop_of_supp_lem_6 (dvd_mul_left _ _) IsSubmoduleAbsExistsPred82, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := polynomial_rings_not_lem_24 (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ polynomial_rings_prop_of_supp_lem_6 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact polynomial_rings_lt_lem_250 (.id F) (fun c => artin_galois_mem_lem_346 ξ _) (poly_coeff_iff_lem_4.2 ⟨q'', hq''.1, (hV' z).2⟩)
end PureShimura.H.PolynomialRingsNs1790.PolynomialRingsNs1764
