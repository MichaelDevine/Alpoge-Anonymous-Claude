import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExists
import Proofs.ComplexAnalytic.PolynomialRingsNs410AbelianHeightsNs112
import Proofs.PolynomialRings.PolynomialRingsNs2200ConvexMeasureMem
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsLe
import Proofs.ArtinGalois.ArtinGaloisNs2322CoreArithmeticLe
import Proofs.PolynomialRings.TPolyTotDeg
import Proofs.SchemesCurves.TPrimeSpectrumIdeal
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticEq
import Proofs.CoreArithmetic.KCoreArithmeticEqPart2
import Proofs.PolynomialRings.KPolynomialRingsEqPart2

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CoreArithmeticNs1168.K PolynomialRingsNs410

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem norm_eq_of_prime_lem_26 {p : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) {e : AlgebraicNumbers →+* ℂ} (L : AlgClosureLoc10)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : CoreArithmeticNs92 L), (∀ z, σ (e z) = e (s.1 z)) → IsNormAbsPrimeLePred ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ := artin_galois_mem_lem_1382 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by simp
  rw [one_pow, pow_one] at hy
  have := SchemesCurvesNs286.T.schemes_curves_exists_lem_198
  refine ⟨y, hy, ArtinGaloisNs790.ArtinGaloisNs2322.artin_galois_eq_lem_9026 L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_1838 e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem PolynomialRingsNs1366.artin_galois_eq_lem_6596 (X : PolynomialRingsNs1366 g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : PolynomialRingsStruct384 (Fin g)} (ha : m • a ∈ MatrixLinearNs2444 _)
    (hb : m • b ∈ MatrixLinearNs2444 _) : σ.1 (CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a) / CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem b)) = CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a) / CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : IsSubmoduleMatrixExistsPred2 X.lattice 2 0 := fun _ _ => ⟨0, by simp [IsMatrixSumEqPred2]⟩
  obtain ⟨d, d₀, hd⟩ := matrix_linear_ne_zero_lem_348 (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : PolynomialRingsStruct384 (Fin g)} (ha : m • a ∈ MatrixLinearNs2444 _) : σ.1 (CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a)) = d * CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a) := by
    obtain ⟨c, rfl⟩ := CoreArithmeticNs3620.core_arithmetic_exists_lem_780 two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := core_arithmetic_mem_lem_1314 (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [wittSubspaceDef_16, mvpoly_poly_eq_lem_4, sym, matrix_linear_eq_zero_lem_852, PolynomialRingsNs1402.torus_fourier_ne_zero_lem, core_arithmetic_lt_lem_812, -nsmul_eq_mul] using core_arithmetic_eq_lem_3816 (a' := c)
      ((submoduleMatrixDef_4 _ _ _).smul_mem d (matrix_linear_prop_lem_704 even_two dual)) (hd 0 dual) n₀ mem (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          core_arithmetic_eq_lem_6752 (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem artin_galois_eq_lem_10092 {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := SchemesCurvesNs286.T.PolynomialRingsNs1188.poly_tot_deg_mem_of_mvpoly_lem (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem artin_galois_eq_lem_7360 (hr : 2 ≤ r) : IsPrimeExistsPred210 r := fun K _ e g k X p _ ι nd polynomial_rings_eq_zero_of_inj_lem_4 cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ := not_forall.1 (mt (matrix_linear_ne_zero_lem_384 X.absDef_314 X.absDef_314.artin_galois_prop_lem_1672) fun z =>
    matrix_linear_ne_zero_lem_496 X.absDef_314 one_ne_zero 0 (funext fun a => by simp [wittSubspaceDef_16, mvpoly_poly_eq_lem_4, z]))
  obtain ⟨m, m₀, hm⟩ := core_arithmetic_exists_lem_90 a₀
  have key (N : ℕ) (N₀ : N ≠ 0) : ∃ (L : AlgClosureLoc10) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ MatrixLinearNs2444 _ →
      ∃ y, e y = CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a) / CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a₀) ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set AlgebraicNumbers)) := IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : AlgClosureLoc10) := ⟨⟩
    refine ⟨_, this, fun a j ha => norm_eq_of_prime_lem_26 ι _ fun σ s h f => X.artin_galois_eq_lem_6596 (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by positivity)
      (fun y hy => artin_galois_eq_lem_10092 A₀ (fix _ fun z hz => ?_) (polynomial_rings_eq_zero_of_inj_lem_4 _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (core_arithmetic_mem_lem_1314 ha (dvd_mul_left _ _)) (core_arithmetic_mem_lem_1314 hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a) / CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a₀) by
    obtain ⟨N, N₀, hN⟩ := core_arithmetic_exists_lem_90 a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a) = CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a₀) * e (θ a) := by rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  have matrixDef_210 : PolynomialRingsNs1700 r (fun t => ι (E t)) fun a => ι (θ a) :=
    PolynomialRingsNs1700.matrix_linear_prop_of_mvpoly_poly_lem e.injective ι c₀ (by simpa only [hE, ← value] using polynomial_rings_eq_lem_4538 X.absDef_314 r₀)
  obtain ⟨a₁, z₁, top⟩ := matrixDef_210.coreArithmeticDef_100 hr (CoreArithmeticNs3620.norm_eq_of_prime_lem_36 nd) (complex_analytic_eq_lem_204 X.absDef_314 hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (CoreArithmeticNs2794.matrix_linear_eq_lem_10600 ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) : (CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a₁))⁻¹ * CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a₁))⁻¹, ⟨(r : AlgebraicNumbers)⁻¹, ideal_prime_norm_iff_lem.2 (by simp [CoreArithmeticNs3620.norm_eq_of_prime_lem_36 nd]), by simp⟩,
    fun t => ⟨E t, ideal_prime_norm_iff_lem.2 (PolynomialRingsNs710.norm_eq_lem_366 matrixDef_210 t).le, hE t⟩, fun a => ⟨one_ne_zero, fun b => ⟨_, ideal_prime_norm_iff_lem.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 r₀ hb
  have := congrArg norm (matrixDef_210.convex_measure_exists_lem_240 (a + polynomialRingsDef_1072 c) _ hc)
  rw [add_add_sub_cancel, norm_mul, PolynomialRingsNs710.norm_eq_lem_366 matrixDef_210, one_mul, eq] at this
  have one : ‖ι (θ (a + polynomialRingsDef_1072 c) / θ a₁)‖ = 1 := by rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + polynomialRingsDef_1072 c) / θ a₁)⁻¹, ideal_prime_norm_iff_lem.2 ?_, by simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end CoreArithmeticNs2522
