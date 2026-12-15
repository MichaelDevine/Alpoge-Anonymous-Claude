import Proofs.MatrixLinear.CoreArithmeticNs1526LinIndepMatrixPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticEqPart6
import Proofs.MatrixLinear.MatrixLinearNs122LogHeightSum

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open Finset Matrix Arithmetic2.AbelianHeights MvPolynomial CombinatoricsGraphNs334

variable {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S] {g M : ℕ} {ζ : R}
  {y : CoreArithmeticStruct10 (Fin g) M → R}

theorem matrix_linear_iff_of_inj_lem_2 {φ : R →+* S} (h : Function.Injective φ) :
    MatrixLinearNs994 (φ ζ) (φ ∘ y) ↔ MatrixLinearNs994 ζ y := by
  have h₁ : ∀ j, φ ζ ^ j = 1 ↔ ζ ^ j = 1 := fun j => by rw [← map_pow, map_eq_one_iff φ h]
  refine and_congr (by simp only [ne_eq, h₁]) (and_congr (by
    simp only [Function.comp, map_ne_zero_iff φ h]) ?_)
  rw [← matrix_linear_eq_of_inj_lem_30 h (IsSumMemPred2 ζ), ← matrix_linear_eq_of_inj_lem_30 h fun o : Option _ => o.elim _ (IsSumMemPred2 ζ)]
  refine Eq.congr (congrArg _ (funext fun o => funext fun μ => ?_)) (by simp only [core_arithmetic_eq_zero_lem_818])
  cases o <;> simp [core_arithmetic_eq_zero_lem_818]

theorem MatrixLinearNs994.matrix_linear_iff_lem_770 (h : MatrixLinearNs994 ζ y) (hM : M ≠ 0) : IsPrimitiveRoot ζ (2 * M ^ 2) := by
  exact .mk_of_lt ζ (by positivity) h.1.1 fun j h₀ hj => h.1.2 j (mem_Ioo.2 ⟨h₀, hj⟩)

private theorem matrix_linear_iff_lem_968 (hM : M ≠ 0) (h₄ : 4 ∣ M) (b : CoreArithmeticStruct10 (Fin g) M)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    IsAbsEqPred2 (M / 2) (coreArithmeticDef_2590 b) ((M / 4) • l) ↔
      CoreArithmeticNs22 2 (matrixDef_680 b) (core_arithmetic_eq_lem_118 4 l) := by
  obtain ⟨m, rfl⟩ := h₄
  have m₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  have key (u : ℕ) (v k : ℤ) : (u : ℝ) / (4 * m : ℕ) - ((4 : ℕ) : ℝ)⁻¹ * v = ((2 : ℕ) : ℝ)⁻¹ * k ↔
      (u : ℤ) - m * v = (2 * m : ℕ) * k := by
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    field_simp
    constructor <;> intro h <;> linarith
  rw [show 4 * m / 2 = 2 * m by omega, show 4 * m / 4 = m by omega]
  simp only [IsAbsEqPred2, CoreArithmeticNs22, core_arithmetic_eq_lem_118, matrixDef_680, wittSubspaceDef_170, coreArithmeticDef_2590,
    Prod.ext_iff, funext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, key,
      forall_and]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨k, h, h'⟩ => ⟨fun i => ⟨_, h i⟩, fun i => ⟨_, h' i⟩⟩⟩
  choose k hk using h
  choose k' hk' using h'
  exact ⟨(k, k'), hk, hk'⟩

theorem matrix_linear_iff_lem_844 (hM : M ≠ 0) (h₄ : 4 ∣ M) (p : CoreArithmeticStruct10 (Fin g) M → Prop) :
    (∀ a : CoreArithmeticStruct10 (Fin g) 4, ∃ b, IsAbsEqPred2 (M / 2) (coreArithmeticDef_2590 b) ((M / 4) • coreArithmeticDef_2590 a) ∧
      p b) ↔ ∃ χ, PolynomialRingsNs452 χ ∧ ∀ c, p (χ c) := by
  simp only [matrix_linear_iff_lem_968 hM h₄]
  refine ⟨fun h => ?_, fun ⟨χ, hχ, hp⟩ a => (hχ _ (core_arithmetic_iff_lem_168.2 ⟨_, rfl⟩)).elim fun c hc =>
    ⟨_, hc, hp c⟩⟩
  choose χ h₁ h₂ using fun c : CoreArithmeticStruct10 (Fin g) 2 => h (fun i => (c.1 i).castLE (by
    norm_num), fun i => (c.2 i).castLE (by norm_num))
  refine ⟨χ, fun q hq => ?_, h₂⟩
  obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_168.1 hq
  have lt (x : ℤ) : (x % 2).toNat < 2 := by omega
  refine ⟨(fun i => ⟨_, lt (l.1 i)⟩, fun i => ⟨_, lt (l.2 i)⟩), (h₁ _).trans
    (CoreArithmeticNs22.symm ⟨(fun i => l.1 i / 2, fun i => l.2 i / 2), ?_⟩)⟩
  have key (x : ℤ) :
    ((4 : ℕ) : ℝ)⁻¹ * x - ((4 : ℕ) : ℝ)⁻¹ * (((x % 2).toNat : ℤ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ *
    (x / 2 : ℤ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (show x = (x % 2).toNat + 2 * (x / 2) by omega)
    push_cast at this ⊢
    linarith
  exact Prod.ext (funext fun i => key _) (funext fun i => key _)

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_12 (hM : M ≠ 0) {G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ}
    (h : ∀ q ∈ IsAbsExistsPred338 g M, eval q G = 0) : aeval (polynomialRingsDef_376 M (wittSubspaceDef_304 (2 / M ^ 2))) G = 0 := by
  have one : ComplexAnalyticNs12 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨isSymm_one.smul _, by
    convert PosDef.one (n := Fin g) (R := ℝ) using 1
    ext i j
    by_cases e : i = j <;> simp [one_apply, e]⟩
  obtain ⟨ξ, hξ⟩ := matrix_linear_exists_of_matrix_lem_44 hM one.1
  refine PolynomialRingsNs2194.polynomial_rings_eq_zero_lem_8 (H := {ξ | ComplexAnalyticNs12 (matrixSumDef M ξ)}) (fun η hη =>
    ?_) cont_abs_eq_lem_4
    ⟨ξ, show ComplexAnalyticNs12 (matrixSumDef M ξ) from hξ.symm ▸ one⟩ fun η hη t => matrix_linear_le_lem_154 hη (by
      simp)
  convert PolynomialRingsNs2194.aeval (abs_eq_lem_654 hM) G η hη using 1
  exact (h _ ⟨_, hη, 1, one_ne_zero, (one_smul _ _).symm⟩).symm

private theorem sum_eq_lem_632 (b : CoreArithmeticStruct10 (Fin g) M) :
    coreArithmeticDef_2526 b = wittSubspaceDef_304 (1 / M ^ 2) ^ ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ) := by
  rw [coreArithmeticDef_2526, wittSubspaceDef_304, wittSubspaceDef_304, ← Complex.exp_nat_mul, mul_left_comm, dotProduct, Nat.cast_sum,
    Finset.sum_mul]
  refine congrArg (fun s => Complex.exp (_ * s)) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [matrixDef_856, matrixDef_680]
  push_cast
  ring

private theorem matrix_linear_prop_lem_1900 (hM : M ≠ 0) :
    IsPrimitiveRoot (wittSubspaceDef_304 (1 / M ^ 2)) (2 * M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (2 * M ^ 2) (by positivity) using 1
  rw [wittSubspaceDef_304]
  push_cast
  ring_nf

private theorem sum_prod_iff_lem_10 (hL : coreArithmeticDef_1530 g ≤ M) (h₄ : 4 ∣ M) {D : ℕ} (c : (Fin D →
    CoreArithmeticStruct10 (Fin g) M) → ℂ) :
    (∀ q ∈ IsAbsExistsPred338 g M, eval q (∑ μ, C (c μ) * ∏ j, X (μ j)) = 0) ↔
      ∀ d, c ⬝ᵥ IsSumMemPred2 (t := coreArithmeticDef_2372 g M ^ 3 * D) (wittSubspaceDef_304 (1 / M ^ 2)) d = 0 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  have sq : wittSubspaceDef_304 (1 / M ^ 2) ^ 2 = wittSubspaceDef_304 (2 / M ^ 2) := by
    rw [sq, ← matrix_linear_eq_lem_13108, ← add_div, one_add_one_eq_two]
  have coeff : ∀ (d) (n : Sym2 (Fin g) →₀ ℕ), (∀ i j, n s(i, j) = d i j) →
      c ⬝ᵥ IsSumMemPred2 (t := coreArithmeticDef_2372 g M ^ 3 * D) (wittSubspaceDef_304 (1 / M ^ 2)) d = MvPowerSeries.coeff
        n
        (aeval (polynomialRingsDef_376 M (wittSubspaceDef_304 (2 / M ^ 2))) (∑ μ, C (c μ) * ∏ j,
          X (μ j) : MvPolynomial _ ℂ)) := fun d n h => by
    simp only [dotProduct, map_sum, map_mul, map_prod, aeval_C, aeval_X,
      MvPowerSeries.algebraMap_apply,
      MvPowerSeries.coeff_C_mul,
        coeff_prod_eq_lem_28 _ hM (matrix_linear_prop_lem_1900 hM).pow_eq_one h, sq,
      Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨fun h d => ?_, fun h => (polynomial_rings_eq_lem_5836 g M hL h₄ D _ ?_).2 fun n hn => ?_⟩
  · by_cases hd : ∀ i j, d i j = d j i
    · rw [coeff d (Finsupp.equivFunOnFinite.symm (Sym2.lift ⟨fun i j => d i j, fun i j =>
        congrArg _ (hd i j)⟩))
        fun _ _ => rfl, matrix_linear_eq_zero_of_mvpoly_poly_lem_12 hM h, map_zero]
    · obtain ⟨i, j, hd⟩ := by simpa only [not_forall] using hd
      simp only [dotProduct, core_arithmetic_eq_zero_lem_858 _ hd, mul_zero, sum_const_zero]
  · exact IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
  · rw [← coeff (fun i j => ⟨n s(i, j), Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans hn)⟩) n
      fun _ _ => rfl, h]

theorem matrix_linear_ne_zero_of_inj_lem_2 (hL : coreArithmeticDef_1530 g ≤ M) (h₄ : 4 ∣ M) {e : R →+* ℂ} (he : Function.Injective e)
    (hζ : e ζ = wittSubspaceDef_304 (1 / M ^ 2)) : MatrixLinearNs994 ζ y ↔ ∃ Ω, ComplexAnalyticNs12 Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧
      matrixMatrixDef_44 M Ω = κ • (e ∘ y) := by
  classical
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  have prim := matrix_linear_prop_lem_1900 hM
  have ne (b : CoreArithmeticStruct10 (Fin g) M) : coreArithmeticDef_2526 b ≠ 0 := matrix_linear_ne_zero_lem_250 _
  have cone : (∃ Ω, ComplexAnalyticNs12 Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧ matrixMatrixDef_44 M Ω = κ • (e ∘ y)) ↔
      (fun b => coreArithmeticDef_2526 b * e (y b)) ∈ IsAbsExistsPred338 g M := by
    refine exists_congr fun Ω => and_congr_right fun h => ⟨fun ⟨κ, inf_place_fld_8, k⟩ => ⟨κ⁻¹, inv_ne_zero inf_place_fld_8,
      funext fun b => ?_⟩,
      fun ⟨κ, inf_place_fld_8, k⟩ => ⟨κ⁻¹, inv_ne_zero inf_place_fld_8, funext fun b => mul_left_cancel₀ (ne b) ?_⟩⟩
    · rw [Pi.smul_apply, core_arithmetic_eq_lem_9660 h.1,
        show matrixDef_518 Ω (matrixDef_680 b) = κ * e (y b) from congrFun k b,
        smul_eq_mul, mul_left_comm, inv_mul_cancel_left₀ inf_place_fld_8]
    · rw [matrixMatrixDef_44, ← core_arithmetic_eq_lem_9660 h.1, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        Function.comp,
        congrFun k b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ inf_place_fld_8]
  rw [cone, polynomial_rings_eq_lem_5624 g M hL h₄, ← matrix_linear_iff_of_inj_lem_2 he, hζ, MatrixLinearNs994, matrix_linear_iff_lem_844 hM h₄,
    submodule_iff_lem_130,
    matrix_linear_eq_zero_of_submodule_lem_24, and_iff_right ⟨prim.pow_eq_one, fun j hj =>
      prim.pow_ne_one_of_pos_of_lt (mem_Ioo.1 hj).1.ne' (mem_Ioo.1 hj).2⟩]
  refine and_congr (by simp [ne]) ⟨fun h G hG rel => ?_, fun h c hc => ?_⟩
  · obtain ⟨c, rfl⟩ := MatrixLinearNs122.sum_prod_eq_of_mvpoly_poly_lem_2 _ G hG
    simpa [dotProduct, sum_eq_lem_632] using h c ((sum_prod_iff_lem_10 hL h₄ c).1 rel)
  · simpa [dotProduct, sum_eq_lem_632] using h _ (IsHomogeneous.sum _ _ _ fun μ _ =>
      IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _)
      ((sum_prod_iff_lem_10 hL h₄ c).2 hc)

end CoreArithmeticNs2522.CoreArithmeticNs1526
