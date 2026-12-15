import Proofs.PolynomialRings.CoreArithmeticNs2522CoreArithmeticEq
import Proofs.ComplexAnalytic.CoreArithmeticNs2522ComplexAnalyticIff

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ}

private def mvpolyPolyDef_18 (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : (Fin g → ℤ) × (Fin g → ℤ) := (l.1, (n : ℤ) • l.2)

private theorem polynomial_rings_eq_lem_3172 (l m : (Fin g → ℤ) × (Fin g → ℤ)) : mvpolyPolyDef_18 n (l + m) = mvpolyPolyDef_18 n l + mvpolyPolyDef_18 n m :=
  Prod.ext rfl (smul_add _ _ _)

private theorem polynomial_rings_eq_lem_3986 (e : ℤ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : mvpolyPolyDef_18 n (e • l) = e • mvpolyPolyDef_18 n l :=
  Prod.ext rfl (smul_comm (n : ℤ) e l.2)

private theorem polynomial_rings_eq_lem_6076 (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g M) :
    matrixDef_600 M n Ω z c = matrixDef_318 M Ω z (mvpolyPolyDef_18 n (PolynomialRingsNs1402.up c)) :=
  congrArg (matrixDef_318 M Ω z) (Prod.ext rfl (funext fun j => Nat.cast_mul n (c.2 j)))

private theorem polynomial_rings_eq_lem_4614 (hM : M ≠ 0) (h : MatrixLinearNs1282 Ω) (z : Fin g → ℂ) (m : Fin g → ℤ)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixDef_318 M Ω (z + convex_measure_exists_lem_240 Ω (core_arithmetic_eq_lem_118 M ((M : ℤ) • (0, (M : ℤ) • m)))) l = matrixDef_318 M Ω z l := by
  have e : artinGaloisDef_132 (core_arithmetic_eq_lem_118 M ((M : ℤ) • ((0 : Fin g → ℤ), (M : ℤ) • m))).1 = 0 := by
    funext j
    simp [artinGaloisDef_132, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem]
  rw [polynomial_rings_eq_lem_4642 h, polynomial_rings_eq_lem_4246 hM, e, dotProduct_smul, smul_eq_mul, ← mul_assoc (M : ℤ), ← sq,
    _root_.zpow_mul _ _ (l.1 ⬝ᵥ m), ← Nat.cast_pow (α := ℤ), (polynomial_rings_ne_zero_lem_234 hM).zpow_eq_one]
  simp [PolynomialRingsNs1402.torus_fourier_ne_zero_lem]

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_134 (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (hn : n.Coprime (M * k)) (h : MatrixLinearNs1282 Ω)
    {G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ} (hG : G.IsHomogeneous k)
    (e : ∀ a, eval (matrixDef_600 M n Ω (convex_measure_exists_lem_240 Ω (core_arithmetic_eq_lem_118 (M * k) (mvpolyPolyDef_18 n a)))) G = 0) (z : Fin g → ℂ) :
    eval (matrixDef_600 M n Ω z) G = 0 := by
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h₄)
  have hn' := hn.coprime_mul_right_right
  obtain ⟨σ, ε, -, -, -, hσ⟩ := polynomial_rings_exists_of_coprime_lem_6 (g := g) hM h₄ hn'
  have key (a) : ∃ d : ℂ, d ≠ 0 ∧ eval (matrixDef_600 M n Ω (convex_measure_exists_lem_240 Ω a)) G =
      d * eval (fun c => ε c * coreArithmeticDef_2526 (σ c) * core_arithmetic_nonempty_lem M Ω a (σ c)) G := by
    obtain ⟨d, d₀, hd⟩ := convex_measure_eq_lem_4886 (M := M) h a
    refine ⟨_, pow_ne_zero k d₀, Eq.trans (congrArg (eval · G) (funext fun c => ?_))
      (mvpoly_poly_eq_lem_864 hG d _)⟩
    rw [hσ _ _ _ h, hd, Pi.smul_apply, smul_eq_mul]
    ring
  have zero : (fun a => eval (fun c => ε c * coreArithmeticDef_2526 (σ c) * core_arithmetic_nonempty_lem M Ω a (σ c)) G) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (AbelianHeightsNs520.eval (w := 1) (fun c => (AbelianHeightsNs520.const (ε c * coreArithmeticDef_2526 (σ c))).mul
      (witt_subspace_eq_lem_2652 h h₂ (σ c))) hG).polynomial_rings_exists_of_mvpoly_poly_lem_20 h h₂ (mul_ne_zero hM hk) dvd_rfl o
    obtain ⟨d, d₀, hd⟩ := key (core_arithmetic_eq_lem_118 (M * k) l)
    refine mul_ne_zero d₀ hl (hd.symm.trans ?_)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 (hn.mul_right hn')
    have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have e₁ : core_arithmetic_eq_lem_118 (M * k) l =
        core_arithmetic_eq_lem_118 (M * k) (mvpolyPolyDef_18 n (l.1, u • l.2)) + core_arithmetic_eq_lem_118 M ((M : ℤ) • (0, (M : ℤ) • v • l.2)) := by
      have e₂ : (u : ℝ) * n + v * (M * k * M) = 1 := by exact_mod_cast huv
      ext j
      · simp [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, mvpolyPolyDef_18]
      · simp only [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, mvpolyPolyDef_18, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        linear_combination -(l.2 j : ℝ) * e₂
    rw [e₁, matrix_linear_eq_lem_7036, ← e (l.1, u • l.2)]
    exact congrArg (eval · G) (funext fun c => polynomial_rings_eq_lem_4614 hM h _ _ _)
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, -, hd⟩ := key a
  rw [hP, hd, congrFun zero a, Pi.zero_apply, mul_zero]

theorem mvpoly_poly_iff_of_coprime_lem (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (ζ : K) (y : CoreArithmeticNs3768 g (M * k) → K) :
    ∃ x : (Fin g → ℤ) × (Fin g → ℤ) → CoreArithmeticNs3768 g M → K, ∀ (s : K →+* ℂ) (n : ℕ) Ω, n.Coprime (M * k) →
      s ζ = ex (2 / (M * k : ℕ) ^ 2) ^ n → MatrixLinearNs1282 Ω → PolynomialRingsRepresentsNs s y (matrixDef_600 (M * k) n Ω 0) →
        PolynomialRingsRepresentsNs s (x 0) (matrixDef_600 M n Ω 0) ∧ ∀ G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ, G.IsHomogeneous k →
          ((∀ z, eval (matrixDef_600 M n Ω z) G = 0) ↔ ∀ a, eval (s ∘ x a) G = 0) := by
  have N₀ := mul_ne_zero hM hk
  have := NeZero.mk N₀
  choose r hr using PolynomialRingsNs1402.zmodZmodDef (n := Fin g) (m := M * k)
  choose m hm using fun l => hr l 0
  replace hm (l) : l = PolynomialRingsNs1402.up (r l) + ((M * k : ℕ) : ℤ) • m l := by
    simpa only [show PolynomialRingsNs1402.up (0 : MatrixLinearNs1568 (Fin g) (M * k)) = 0 from rfl, zero_add] using hm l
  let Y (l) : K := ζ ^ (((M * k : ℕ) : ℤ) * ((PolynomialRingsNs1402.up (r l)).1 ⬝ᵥ (m l).2)) * y (r l)
  refine ⟨fun a c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (PolynomialRingsNs1402.up c).2)) * Y ((k : ℤ) • PolynomialRingsNs1402.up c + a), ?_⟩
  rintro s n Ω hn hζ h ⟨κ, inf_place_fld_8, hκ⟩
  have hz (e : ℤ) : s (ζ ^ e) = ex (2 / (M * k : ℕ) ^ 2) ^ (n * e) := by
    rw [map_zpow₀, hζ, _root_.zpow_mul, zpow_natCast]
  have hY (l) : matrixDef_318 (M * k) Ω 0 (mvpolyPolyDef_18 n l) = κ * s (Y l) := by
    rw [hm l, polynomial_rings_eq_lem_3172, polynomial_rings_eq_lem_3986, polynomial_rings_eq_lem_4246 N₀, ← polynomial_rings_eq_lem_6076, hκ, ← hm l, map_mul, hz,
      mul_left_comm κ]
    simp only [mvpolyPolyDef_18, dotProduct_smul, smul_eq_mul, mul_left_comm (n : ℤ), Pi.smul_apply, Function.comp_apply]
  have hx (a) : PolynomialRingsRepresentsNs s (fun c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (PolynomialRingsNs1402.up c).2)) * Y ((k : ℤ) • PolynomialRingsNs1402.up c + a))
      (matrixDef_600 M n Ω (convex_measure_exists_lem_240 Ω (core_arithmetic_eq_lem_118 (M * k) (mvpolyPolyDef_18 n a)))) := by
    obtain ⟨u, hu⟩ : ∃ u, u = core_arithmetic_eq_lem_118 (M * k) (mvpolyPolyDef_18 n a) := ⟨_, rfl⟩
    refine ⟨_, mul_ne_zero (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 (-(artinGaloisDef_132 u.1 ⬝ᵥ (Ω *ᵥ artinGaloisDef_132 u.1 + 2 • (0 + artinGaloisDef_132 u.2))))) inf_place_fld_8, funext fun c => ?_⟩
    rw [polynomial_rings_eq_lem_6076, ← polynomial_rings_eq_lem_5650 hk, ← zero_add (convex_measure_exists_lem_240 Ω _), polynomial_rings_eq_lem_4642 h, ← polynomial_rings_eq_lem_3986,
      ← polynomial_rings_eq_lem_3172, hY, Pi.smul_apply, Function.comp_apply, map_mul s (ζ ^ _) (Y _), hz, ← hu]
    simp only [mvpolyPolyDef_18, Prod.smul_snd, dotProduct_smul, smul_eq_mul, mul_neg]
    ring
  refine ⟨?_, fun G hG => ⟨fun e a => ?_, fun e => polynomial_rings_eq_zero_of_mvpoly_poly_lem_134 hM h₄ hk hn h hG fun a => ?_⟩⟩
  · simpa [mvpolyPolyDef_18, core_arithmetic_eq_lem_118, Prod.mk_zero_zero, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_854, convex_measure_exists_lem_240,
      show artinGaloisDef_132 (0 : Fin g → ℝ) = 0 from funext fun _ => Complex.ofReal_zero] using hx 0
  · obtain ⟨d, d₀, hd⟩ := hx a
    have := e (convex_measure_exists_lem_240 Ω (core_arithmetic_eq_lem_118 (M * k) (mvpolyPolyDef_18 n a)))
    rwa [hd, mvpoly_poly_eq_lem_864 hG, mul_eq_zero_iff_left (pow_ne_zero _ d₀)] at this
  · obtain ⟨d, -, hd⟩ := hx a
    rw [hd, mvpoly_poly_eq_lem_864 hG, e, mul_zero]

end CoreArithmeticNs2522
