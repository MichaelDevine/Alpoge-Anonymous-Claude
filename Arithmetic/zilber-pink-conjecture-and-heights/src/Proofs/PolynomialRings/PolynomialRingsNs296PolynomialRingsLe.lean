import Proofs.PolynomialRings.PolynomialRingsNs768PolynomialRingsExists
import Proofs.PolynomialRings.PolynomialRingsNs296PolynomialRingsMem
import Proofs.ArtinGalois.IArtinGaloisMem

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs296
open MvPolynomial MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 PureShimura.H.PolynomialRingsNs2178 PureShimura.H.ArtinGaloisNs2130 PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372.CurveReduction hiding PolynomialRingsNs1260
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
open PureShimuraBounds.PolynomialRingsNs768 (CoreArithmeticNs226)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {c₀ : Fin (C.r 3)}
theorem polynomial_rings_le_of_mvpoly_poly_lem_126 (hm : IsMvpolyPolyExistsPred98) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 : PureShimuraBounds.PolynomialRingsNs768.IsAbsNeZeroPred40) (hz : IsArtinGaloisMemPred14 C ζ) (m : ℕ) (G : MatrixLinearNs556 (Option (Option (Fin (C.r 3))))) {Z : ℕ} (abs_lt_lem_418 : CoreArithmeticNs1418.ContainsSpecialLinear Z)
    (l1 : G.n ≤ Z) (sqrtNormIntegralDef : G.M ≤ Z) (core_arithmetic_le_lem_1308 : m ≤ Z) (core_arithmetic_le_lem_2090 : C.r 3 ≤ Z) (int : ∀ i, PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs3798 G.x (G.M * G.ξ i) Z) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = mvpolyPolyDef_1280 C ζ c₀ x o) : ∀ Y (Λ : Σ l, CoreArithmeticNs428 C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ CoreArithmeticNs1418.E 1 (CoreArithmeticNs1418.E 2 Z) ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : mvpolyPolyDef_588 G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = mvpolyPolyDef_1280 C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← matrix_linear_eq_lem_3166, e, map_zero]
  obtain ⟨q, hq, eq⟩ := PureShimuraBounds.PolynomialRingsNs768.polynomial_rings_exists_of_card_lem_4 abs_lt_lem_418 ((Fintype.card_fin _).trans_le core_arithmetic_le_lem_2090) fun c => int (some (some c))
  replace matrix_linear_eq_zero_of_mvpoly_poly_lem_124 := matrix_linear_eq_zero_of_mvpoly_poly_lem_124 G.n Z abs_lt_lem_418 l1
  have mvpoly_poly_eq_lem_1986 : CoreArithmeticNs1418.E 1 Z ≤ CoreArithmeticNs1418.E 2 Z := CoreArithmeticNs1418.up le_rfl
  have polynomial_rings_eq_lem_4406 : G.n ^ G.n + (m + 2) ≤ CoreArithmeticNs1418.E 1 Z := PureShimuraBounds.PolynomialRingsNs768.abelian_heights_eq_lem_14 abs_lt_lem_418
  have polynomial_rings_eq_lem_3516 := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 Z
  replace abs_lt_lem_418 := abs_lt_lem_418.E 2
  generalize CoreArithmeticNs1418.E 2 Z = c2 at matrix_linear_eq_zero_of_mvpoly_poly_lem_124 mvpoly_poly_eq_lem_1986 abs_lt_lem_418 ⊢
  generalize CoreArithmeticNs1418.E 1 Z = c1 at hq mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  have y := ((CoreArithmeticNs226.polynomial_rings_eq_lem_6 (X := c2)).add (CoreArithmeticNs226.const c1)).add (CoreArithmeticNs226.const G.M)
  have he := ((CoreArithmeticNs226.const (X := c2) G.M).add ((CoreArithmeticNs226.polynomial_rings_eq_lem_6.mul CoreArithmeticNs226.polynomial_rings_eq_lem_6).mul ((((CoreArithmeticNs226.const (X := c2) (m + 2)).add (y.IsMvpolyPolyCoeffNeZeroPred.IsMvpolyPolyCoeffNeZeroPred.add (CoreArithmeticNs226.const 1))).add
    ((((((CoreArithmeticNs226.const (X := c2) (G.n ^ G.n)).mul y).pow (Fintype.card (Fin (C.r 3))) (by rw [Fintype.card_fin]; omega)).mul y).pow 2).pow m)).pow
      c2))).ex abs_lt_lem_418
  clear mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090
  rintro Y ⟨l, Λ⟩ hY
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := polynomial_rings_exists_lem_492 Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := polynomial_rings_prop_of_card_lem_8 G.bas (Y := Y + c1 + G.M) (polynomial_rings_eq_lem_1980 hq' (by omega)) (polynomial_rings_eq_lem_1980 hq (by omega)) G.pos
    (polynomial_rings_le_lem_1166 Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(CoreArithmeticNs1650.polynomialRingsDef_42 i).mono (by omega) (polynomial_rings_le_lem_1470 _), artin_galois_mem_lem_278 _ i⟩) eq
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ IsMvpolyPolyCoeffNeZeroPred Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have polynomialRingsDef_1212 : ∀ a, V a ∈ mvpolyPolyDef_588 G.x := fun a => polynomial_rings_mem_lem_74 (pow_pos G.pos (IsMvpolyPolyCoeffNeZeroPred Y')) (artin_galois_mem_lem_1018 (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : mvpolyPolyDef_588 G.x →+* ℂ) a b, val φ (G.M ^ IsMvpolyPolyCoeffNeZeroPred Y' * (V a - V b)) = G.M ^ IsMvpolyPolyCoeffNeZeroPred Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [artin_galois_mem_lem_24 φ (pow_mem (natCast_mem _ _) _) (sub_mem (polynomialRingsDef_1212 a) (polynomialRingsDef_1212 b)), artin_galois_eq_zero_lem_8 φ (natCast_mem _ _), sum_mem_lem,
      artin_galois_mem_lem_14 φ (polynomialRingsDef_1212 a) (polynomialRingsDef_1212 b)]
  have sp := fun x a b => spec (x := x) (A := mvpolyPolyDef_588 G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (IsMvpolyPolyCoeffNeZeroPred (IsMvpolyPolyCoeffNeZeroPred Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ IsMvpolyPolyCoeffNeZeroPred Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 G.K G.x (Fin m) (fun a => G.M ^ IsMvpolyPolyCoeffNeZeroPred Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => polynomial_rings_eq_lem_5032 ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((finrank_card_le_lem_12 G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have matrix_linear_iff_lem_120 : ∀ (φ : mvpolyPolyDef_588 G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← mvpoly_poly_mem_lem_304 φ G.artin_galois_le_lem_2152, e, artin_galois_eq_zero_lem_6]
    obtain ⟨s, hs⟩ := polynomial_rings_eq_of_poly_lem_24 hz.1 (b := val φ (G.ξ (some none))) (by
      have := matrix_linear_iff_lem_120 φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [matrix_linear_eq_lem_3166, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((val_lt_lem_80 φ s.toRingHom _).trans hs) (matrix_linear_iff_lem_120 _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.artin_galois_le_lem_2152 _) polynomialRingsDef_1212 c
    by_contra! z
    refine ne (g.1.injective (polyDef_130 Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [val_lt_lem_80, val_lt_lem_80, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 polynomial_rings_not_lem_24 using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), polynomial_rings_le_lem_1166 (abs_le_of_matrix_lem_44 Nat.lt_two_pow_self.le (card_prod_exists_lem_4 n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.artin_galois_le_lem_2152 _) polynomialRingsDef_1212 c
  have IsArtinGaloisEventuallyPred10 := polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) u
  have h_mem_hyp_4180 : ∀ y : polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x, val φ y ∈ O := fun y => artin_galois_iff_lem_48.1 (polynomial_rings_mem_lem_394 φ (artin_galois_mem_lem_198 _) (artin_galois_mem_lem_1018 y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.matrix_linear_eq_of_mvpoly_poly_lem_274 i
    refine val_ne_zero_lem_78 IsArtinGaloisEventuallyPred10 ?_
    rw [← sum_mem_lem φ, ← artin_galois_mem_lem_24 φ (natCast_mem _ _) (artin_galois_mem_lem_198 _ i), ← hf]
    exact (mvpoly_poly_mem_lem_304 φ G.artin_galois_le_lem_2152 f).symm ▸ artin_galois_mem_of_mvpoly_poly_lem_90 O d f
  let ψ : polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x →+* O := (φ.comp (Subring.inclusion fun _ => artin_galois_mem_lem_1018)).codRestrict O fun y => artin_galois_eq_lem_2930 φ (artin_galois_mem_lem_1018 y.2) ▸ h_mem_hyp_4180 y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [artin_galois_eq_lem_2930 φ (artin_galois_mem_lem_1018 y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (polynomial_rings_not_lem_24 (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, IsArtinGaloisEventuallyPred10, one_pow, one_mul, hg, hg]
    simpa [CoreArithmeticNs428.absDef_436] using h i))
  rw [SubringClass.coe_natCast, sum_mem_lem] at this
  exact this.ne (polynomial_rings_prop_of_supp_lem_6 ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)
theorem polynomial_rings_eq_lem_3702 : PureShimuraBounds.PolynomialRingsNs768.IsPolynomialRingsEqPred238 := by
  intro matrix_linear_eq_lem_13958 _ abelian_heights_eq_lem_3072 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 eqn hm D C ζ hz m R submoduleDef_248 submodule_iff_lem_122 l Y Λ hY x a c₀ b
  classical
  have abs_lt_lem_418 : CoreArithmeticNs1418.ContainsSpecialLinear R := submoduleDef_248.1
  have matrix_linear_le_of_matrix_lem_2 := submoduleDef_248.2.1
  have key : ∀ T : C.𝒯 3, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ CoreArithmeticNs1418.E 1 (CoreArithmeticNs1418.E 2 (CoreArithmeticNs1418.E ((0 + R + 9) * (R + 1)) R)) ∧
      ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, linear_recurrence_le_lem (C.θ 3) c₀ x c ∈ O) →
        O.valuation (∏ c ∈ T.1, linear_recurrence_le_lem (C.θ 3) c₀ x c) = 1 → ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω' := by
    rintro ⟨T, t1⟩
    by_cases t0 : ∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ x c = 0
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun O _ _ t2 => by simp [t0] at t2⟩
    obtain ⟨G, φ, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -, g⟩ := abelian_heights_eq_lem_3072 _ (fun o : Option (Option _) => o.elim (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ x c)⁻¹ (mvpolyPolyDef_1280 C ζ c₀ x)) 0 R abs_lt_lem_418
      (by simp only [Fintype.card_option, Fintype.card_fin]; exact matrix_linear_le_of_matrix_lem_2)
    obtain ⟨p, p1, p2, hp⟩ := PureShimuraBounds.PolynomialRingsNs768.matrix_linear_eq_lem_8760 submoduleDef_248 matrix_linear_mem_lem_1776 g (Option.some_injective _) a b fun _ => rfl
    have cd := T.card_le_univ.trans_eq (Fintype.card_fin _)
    have r := g.rel _ ((((MatrixLinearNs1270.X none).mul (MatrixLinearNs2372.ComplexAnalyticNs108.I.card_prod_mem_lem_46 T fun c => some (some c))).core_arithmetic_prop_lem_12 (MatrixLinearNs1270.mvpoly_poly_eq_lem.mono (Nat.zero_le _) le_rfl)).mono
      (by omega) (le_trans (by norm_num) (le_self_pow₀ one_le_two (by omega)))) (by simpa [sub_eq_zero] using inv_mul_cancel₀ t0)
    obtain ⟨N, n0, n1, polynomial_rings_not_lem_24⟩ := polynomial_rings_le_of_mvpoly_poly_lem_126 (c₀ := c₀) hm matrix_linear_eq_zero_of_mvpoly_poly_lem_124 hz m G (abs_lt_lem_418.mono matrix_linear_mem_lem_1776) g.le.1 g.le.2 (by omega) (by omega) g.int (hp none)
      (fun s s1 s2 => by
        obtain ⟨𝓔, e⟩ := eqn D C ζ hz c₀
        have u : s none * ∏ c ∈ T, s (some (some c)) = 1 := by simpa [sub_eq_zero] using s2 _ r
        have u' : G.j (G.ξ none) * ∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ p c = 1 := by simpa [sub_eq_zero, hp] using congrArg G.j r
        obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, t1, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
          have := s2 (rename some f) (G.j.injective (by
            rw [matrix_linear_eq_lem_3166, aeval_rename, map_zero, show (fun i => G.j (G.ξ i)) ∘ some = mvpolyPolyDef_1280 C ζ c₀ p from _root_.funext hp]
            exact (e _ ⟨_, t1, right_ne_zero_of_mul_eq_one u'⟩).2 ⟨p, p1, p2, rfl⟩ f hf))
          rw [← this, aeval_rename]
          congr 2; funext o; cases o <;> simp [s1]
        exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩) Y ⟨l, Λ⟩ hY
    refine ⟨N, n0, polynomial_rings_le_lem_1166 n1 (Nat.pow_le_pow_right (by omega) (CoreArithmeticNs1418.matrix_linear_le_lem_1746 1 (CoreArithmeticNs1418.matrix_linear_le_lem_1746 2 matrix_linear_ne_zero_lem_38))), fun O u d t2 =>
      polynomial_rings_not_lem_24 x a b O φ (fun o => g.ev _) (fun i => g.ev i ▸ ?_) u⟩
    rcases i with _ | _ | c
    · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
    · exact (artin_galois_iff_lem_806 (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
    · exact d c
  choose N n0 n1 polynomial_rings_not_lem_24 using key
  refine ⟨∏ T, N T, Finset.prod_pos fun T _ => n0 T, polynomial_rings_le_lem_1166 (card_prod_exists_lem_4 n1) ?_, fun O u d ⟨T, t1, t2⟩ =>
    polynomial_rings_not_lem_24 ⟨T, t1⟩ O (polynomial_rings_prop_of_supp_lem_6 (Finset.dvd_prod_of_mem N (Finset.mem_univ _)) u) d t2⟩
  have c1 : Fintype.card (C.𝒯 3) ≤ Y ^ C.r 3 := (Fintype.card_subtype_le _).trans
    (by rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_left hY _)
  refine (Nat.mul_le_mul_right _ c1).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) ?_))
  rw [CoreArithmeticNs1418.abs_le_lem_1444, CoreArithmeticNs1418.abs_le_lem_1444]
  have := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 (1 + 2 + (0 + R + 9) * (R + 1)) R
  exact (PureShimuraBounds.PolynomialRingsNs768.abelian_heights_eq_lem_14 (abs_lt_lem_418.E (1 + 2 + (0 + R + 9) * (R + 1)))).trans ((CoreArithmeticNs1418.abs_le_lem_1444 ..).le.trans (matrix_linear_eq_lem_13958 _ R abs_lt_lem_418 (PureShimuraBounds.PolynomialRingsNs768.abelian_heights_eq_lem_14 abs_lt_lem_418)))
end PureShimura.H.PolynomialRingsNs296
