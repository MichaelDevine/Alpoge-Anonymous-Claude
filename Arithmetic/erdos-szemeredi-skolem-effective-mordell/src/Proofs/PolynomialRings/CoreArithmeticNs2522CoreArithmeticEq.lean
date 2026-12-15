import Proofs.PolynomialRings.CoreArithmeticNs2522IdealMatrixNorm
import Proofs.CoreArithmetic.CoreArithmeticNs2522MvpolyPolyEq
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart9

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def core_arithmetic_eq_lem_24118 (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (a : V (Fin g)) : ℂ :=
  ∑' l, ex (IsIdealCardAbsExistsPred a l ⬝ᵥ Ω *ᵥ IsIdealCardAbsExistsPred a l + 2 * (IsIdealCardAbsExistsPred a l ⬝ᵥ (z + artinGaloisDef_132 a.2)))

private theorem polynomial_rings_eq_lem_4044 (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixDef_318 M Ω z l = core_arithmetic_eq_lem_24118 Ω z (core_arithmetic_eq_lem_118 M l) := by
  rw [matrixDef_318, matrixDef_430, core_arithmetic_eq_lem_24118, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  generalize core_arithmetic_eq_lem_118 M l = a
  have e : 2 * (IsIdealCardAbsExistsPred a v ⬝ᵥ artinGaloisDef_132 a.2) = artinGaloisDef_132 a.1 ⬝ᵥ artinGaloisDef_132 a.2 + (fun i => 2 * (v i : ℂ) + a.1 i) ⬝ᵥ artinGaloisDef_132 a.2 := by
    simp only [dotProduct, IsIdealCardAbsExistsPred, artinGaloisDef_132, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [matrixAbsDef_4, ite_true, one_mul, term, ← matrix_linear_eq_lem_4958, dotProduct_add]
  congr 1
  linear_combination -e

private theorem polynomial_rings_eq_lem_844 (z : Fin g → ℂ) (a : V (Fin g)) (m : (Fin g → ℤ) × (Fin g → ℤ)) :
    core_arithmetic_eq_lem_24118 Ω z (a + polynomial_rings_ne_zero_of_matrix_abs_lem m) = ex (2 * (artinGaloisDef_132 a.1 ⬝ᵥ artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem m).2)) * core_arithmetic_eq_lem_24118 Ω z a := by
  rw [core_arithmetic_eq_lem_24118, core_arithmetic_eq_lem_24118, ← tsum_mul_left]
  refine .trans ?_ ((Equiv.addRight m.1).tsum_eq _)
  refine tsum_congr fun v => ?_
  have e₁ : IsIdealCardAbsExistsPred (a + polynomial_rings_ne_zero_of_matrix_abs_lem m) v = IsIdealCardAbsExistsPred a (v + m.1) := funext fun i => by simp [IsIdealCardAbsExistsPred, polynomial_rings_ne_zero_of_matrix_abs_lem]; ring
  have e₂ : IsIdealCardAbsExistsPred a (v + m.1) ⬝ᵥ artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem m).2 = artinGaloisDef_132 a.1 ⬝ᵥ artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem m).2 + ((v + m.1) ⬝ᵥ m.2 : ℤ) := by
    simp only [dotProduct, IsIdealCardAbsExistsPred, artinGaloisDef_132, polynomial_rings_ne_zero_of_matrix_abs_lem, Int.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [e₁, Equiv.coe_addRight, ← mul_one (ex _ * _), ← sum_prod_mem_lem_78 ((v + m.1) ⬝ᵥ m.2), ← matrix_linear_eq_lem_4958,
    ← matrix_linear_eq_lem_4958, Prod.snd_add, matrix_linear_eq_lem_7634]
  simp only [dotProduct_add, e₂]
  congr 1
  ring

private theorem polynomial_rings_eq_lem_5024 (h : Ω.IsSymm) (z : Fin g → ℂ) (a b : V (Fin g)) : core_arithmetic_eq_lem_24118 Ω (z + convex_measure_exists_lem_240 Ω a) b =
    ex (-(artinGaloisDef_132 a.1 ⬝ᵥ (Ω *ᵥ artinGaloisDef_132 a.1 + 2 • (z + artinGaloisDef_132 a.2)))) * ex (-(2 * (artinGaloisDef_132 a.1 ⬝ᵥ artinGaloisDef_132 b.2))) * core_arithmetic_eq_lem_24118 Ω z (b + a) := by
  rw [core_arithmetic_eq_lem_24118, core_arithmetic_eq_lem_24118, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have e₁ : IsIdealCardAbsExistsPred (b + a) v = IsIdealCardAbsExistsPred b v + artinGaloisDef_132 a.1 := funext fun i => by simp [IsIdealCardAbsExistsPred, artinGaloisDef_132]; ring
  rw [e₁, ← matrix_linear_eq_lem_4958, ← matrix_linear_eq_lem_4958, Prod.snd_add, matrix_linear_eq_lem_7634]
  simp only [convex_measure_exists_lem_240, two_smul, mulVec_add, dotProduct_add, add_dotProduct, matrix_linear_eq_lem_12170 h (artinGaloisDef_132 a.1) (IsIdealCardAbsExistsPred b v)]
  congr 1
  ring

private theorem polynomial_rings_eq_lem_1718 (t : ℂ) (n : ℤ) : ex t ^ n = ex (n * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

private theorem polynomial_rings_ne_zero_lem_240 (l m : (Fin g → ℤ) × (Fin g → ℤ)) : core_arithmetic_eq_lem_118 M (l + m) = core_arithmetic_eq_lem_118 M l + core_arithmetic_eq_lem_118 M m := by
  ext i <;> simp [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, mul_add]

theorem polynomial_rings_eq_lem_4246 (hM : M ≠ 0) (z : Fin g → ℂ) (l m : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixDef_318 M Ω z (l + (M : ℤ) • m) = ex (2 / M ^ 2) ^ (M * (l.1 ⬝ᵥ m.2)) * matrixDef_318 M Ω z l := by
  have h : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have e : core_arithmetic_eq_lem_118 M (l + (M : ℤ) • m) = core_arithmetic_eq_lem_118 M l + polynomial_rings_ne_zero_of_matrix_abs_lem m := by
    ext i <;> simp [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, mul_add, inv_mul_cancel_left₀ h]
  rw [polynomial_rings_eq_lem_4044, polynomial_rings_eq_lem_4044, e, polynomial_rings_eq_lem_844, polynomial_rings_eq_lem_1718]
  congr 2
  simp only [dotProduct, artinGaloisDef_132, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp

theorem polynomial_rings_eq_lem_5650 (hk : k ≠ 0) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixDef_318 (M * k) Ω z ((k : ℤ) • l) = matrixDef_318 M Ω z l := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have e : core_arithmetic_eq_lem_118 (M * k) ((k : ℤ) • l) = core_arithmetic_eq_lem_118 M l := by
    ext i <;> simp [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, mul_comm _ (M : ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ h]
  rw [polynomial_rings_eq_lem_4044, polynomial_rings_eq_lem_4044, e]

theorem polynomial_rings_eq_lem_4642 (h : MatrixLinearNs1282 Ω) (z : Fin g → ℂ) (a l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixDef_318 M Ω (z + convex_measure_exists_lem_240 Ω (core_arithmetic_eq_lem_118 M a)) l =
      ex (-(artinGaloisDef_132 (core_arithmetic_eq_lem_118 M a).1 ⬝ᵥ (Ω *ᵥ artinGaloisDef_132 (core_arithmetic_eq_lem_118 M a).1 + 2 • (z + artinGaloisDef_132 (core_arithmetic_eq_lem_118 M a).2)))) *
        ex (2 / M ^ 2) ^ (-(a.1 ⬝ᵥ l.2)) * matrixDef_318 M Ω z (l + a) := by
  rw [polynomial_rings_eq_lem_4044, polynomial_rings_eq_lem_4044, polynomial_rings_ne_zero_lem_240, polynomial_rings_eq_lem_5024 h.1, polynomial_rings_eq_lem_1718]
  congr 3
  simp only [dotProduct, artinGaloisDef_132, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, neg_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem polynomial_rings_eq_lem_3042 (h : MatrixLinearNs1282 Ω) (z : Fin g → ℂ) : matrixDef_600 M 1 Ω z = matrixDef_362 M Ω z := by
  funext c
  have e : core_arithmetic_eq_lem_118 M (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((1 * c.2 j : ℕ) : ℤ)) = IsConvexMeasureExistsPred2 c := by
    ext i <;> simp [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, IsConvexMeasureExistsPred2, div_eq_inv_mul]
  rw [matrixDef_600, matrixDef_318, e]
  exact (congrFun (matrix_linear_eq_lem_2634 (P := (Ω, z)) h c) (.inl (.inl true))).symm

theorem polynomial_rings_prop_lem_944 (hM : M ≠ 0) {n' : ℕ} (h : n ≡ n' [MOD M ^ 2]) :
    matrixDef_600 (g := g) M n = matrixDef_600 M n' := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  funext Ω z c
  have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
      (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n' * c.2 j : ℕ) : ℤ)) +
        (M : ℤ) • (0, (M : ℤ) • fun j => t * (c.2 j : ℕ)) := by
    ext i
    · simp
    · push_cast at ht
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      linear_combination ((c.2 i : ℕ) : ℤ) * ht
  rw [matrixDef_600, matrixDef_600, e, polynomial_rings_eq_lem_4246 hM, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq,
    _root_.zpow_mul, ← Nat.cast_pow (α := ℤ), (polynomial_rings_ne_zero_lem_234 hM).zpow_eq_one, _root_.one_zpow, one_mul]

private theorem polynomial_rings_eq_lem_396 {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    ζ ^ (n % N).toNat = ζ ^ n := by
  have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
  conv_rhs => rw [← Int.emod_add_mul_ediv n N, zpow_add₀ (hζ.ne_zero hN),
    _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]

private def mvpolyPolyDef_18 (hM : M ≠ 0) (k : ℕ) (c : CoreArithmeticNs3768 g M) : CoreArithmeticNs3768 g M :=
  (c.1, fun i => ⟨k * c.2 i % M, Nat.mod_lt _ (Nat.pos_of_ne_zero hM)⟩)

private theorem inj_eq_of_coprime_lem (hM : M ≠ 0) {k : ℕ} (hk : k.Coprime M) : Function.Injective (mvpolyPolyDef_18 (g := g) hM k) := by
  intro c c' h
  refine Prod.ext (congrArg Prod.fst h :) (funext fun i => Fin.ext ?_)
  have h1 : k * c.2 i ≡ k * c'.2 i [MOD M] := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
  exact Nat.ModEq.eq_of_lt_of_lt (h1.cancel_left_of_coprime hk.symm) (c.2 i).2 (c'.2 i).2

private theorem polynomial_rings_eq_lem_3182 (hM : M ≠ 0) (k : ℕ) (c : CoreArithmeticNs3768 g M) (i : Fin g) :
    (((mvpolyPolyDef_18 hM k c).2 i : ℕ) : ℤ) = k * (c.2 i : ℕ) - M * (k * c.2 i / M : ℕ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div (k * c.2 i) M

private theorem polynomial_rings_prop_lem_1562 (hM : M ≠ 0) {k : ℕ} (hk : Odd k) {χ : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) M}
    (h : PolynomialRingsNs452 χ) : PolynomialRingsNs452 (mvpolyPolyDef_18 hM k ∘ χ) := by
  intro q hq
  obtain ⟨c, l, hl⟩ := h q hq
  obtain ⟨n, rfl⟩ := core_arithmetic_iff_lem_168.1 hq
  obtain ⟨j, rfl⟩ := hk
  refine ⟨c, (l.1, fun i => j * n.2 i + (2 * j + 1) * l.2 i - 2 * ((2 * j + 1) * (χ c).2 i / M : ℕ)),
    Prod.ext (congrArg Prod.fst hl :) (funext fun i => ?_)⟩
  have h1 := congrFun (congrArg Prod.snd hl) i
  have h2 := congrArg (Int.cast : ℤ → ℝ) (polynomial_rings_eq_lem_3182 hM (2 * j + 1) (χ c) i)
  have h3 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [IsConvexMeasureExistsPred2, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Function.comp] at h1 ⊢
  generalize (2 * j + 1) * (χ c).2 i / M = m at h2 ⊢
  push_cast at h1 h2 ⊢
  rw [h2, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ h3]
  linear_combination (2 * j + 1) * h1

theorem polynomial_rings_exists_of_coprime_lem_6 (hM : M ≠ 0) (h₄ : 4 ∣ M) (hn : n.Coprime M) :
    ∃ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ), (∀ c, ε c ^ M = 1) ∧
      (∀ χ, PolynomialRingsNs452 χ → PolynomialRingsNs452 (σ ∘ χ)) ∧ (∀ c, polynomialRingsDef_376 M (ex (2 / M ^ 2) ^ n) c =
        MvPowerSeries.C (ε c) * polynomialRingsDef_376 M (ex (2 / M ^ 2)) (σ c)) ∧
      ∀ Ω z c, MatrixLinearNs1282 Ω → matrixDef_600 M n Ω z c = ε c * matrixDef_362 M Ω z (σ c) := by
  have hN : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hζ := polynomial_rings_ne_zero_lem_234 hM
  have hη := hζ.pow_of_coprime n (hn.pow_right 2)
  have hodd : Odd n := Nat.coprime_two_right.1 (hn.coprime_dvd_right (dvd_trans ⟨2, rfl⟩ h₄))
  have h0 := hζ.ne_zero hN
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (inj_eq_of_coprime_lem hM hn)),
    fun c => ex (2 / M ^ 2) ^ (M * ∑ i, c.1 i * (n * c.2 i / M)), fun c => ?_,
    fun χ h => polynomial_rings_prop_lem_1562 hM hodd h, fun c => ?_, fun Ω z c h => ?_⟩
  · rw [← pow_mul, mul_right_comm, ← sq, pow_mul, hζ.pow_eq_one, one_pow]
  · ext d
    rw [MvPowerSeries.coeff_C_mul]
    simp only [MvPowerSeries.coeff_apply, polynomialRingsDef_376, Equiv.ofBijective_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
    choose w hw using (show ∀ i, (M : ℤ) ∣ v i - (c.1 i : ℕ) from (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2.1)
    generalize ex (2 / M ^ 2) = ζ at *
    rw [← Nat.cast_pow, polynomial_rings_eq_lem_396 hN hη, polynomial_rings_eq_lem_396 hN hζ, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul,
      ← zpow_add₀ h0]
    have e : (n : ℤ) * ∑ i, v i * (c.2 i : ℕ) = (M * ∑ i, c.1 i * (n * c.2 i / M) : ℕ) +
        ∑ i, v i * ((mvpolyPolyDef_18 hM n c).2 i : ℕ) + (M ^ 2 : ℕ) * ∑ i, w i * (n * c.2 i / M : ℕ) := by
      simp only [polynomial_rings_eq_lem_3182, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (M * (n * c.2 i / M : ℕ)) * hw i
    rw [e, zpow_add₀ h0, _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]
  · have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
        (fun j => (((mvpolyPolyDef_18 hM n c).1 j : ℕ) : ℤ), fun j => ((1 * (mvpolyPolyDef_18 hM n c).2 j : ℕ) : ℤ)) +
          (M : ℤ) • (0, fun j => ((n * c.2 j / M : ℕ) : ℤ)) := by
      ext i
      · simp [mvpolyPolyDef_18]
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, polynomial_rings_eq_lem_3182,
          Nat.cast_mul, sub_add_cancel]
    rw [← polynomial_rings_eq_lem_3042 h, matrixDef_600, matrixDef_600, e, polynomial_rings_eq_lem_4246 hM]
    refine congrArg₂ _ (.trans ?_ (zpow_natCast _ _)) rfl
    simp only [Nat.cast_mul, Nat.cast_sum]
    rfl

end CoreArithmeticNs2522
