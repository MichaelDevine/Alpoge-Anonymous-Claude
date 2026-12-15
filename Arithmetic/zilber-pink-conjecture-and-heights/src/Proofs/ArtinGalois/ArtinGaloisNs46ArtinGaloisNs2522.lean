import Proofs.ArtinGalois.ArtinGaloisNs2080CoreArithmeticNs2466
import Proofs.ArtinGalois.ArtinGaloisNs46SumIff
import Proofs.CoreArithmetic.KSumEq62
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080.ArtinGaloisNs46
open PureShimuraBounds.K PureShimura.N.MatrixLinearNs1030 IntermediateField
variable {s : Sc} {i j k : ℕ} {f g : ℕ → ℕ}
def ArtinGaloisNs2522 (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ s.convex_measure_le_lem_54 j
def MatrixLinearNs776 (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, CoreArithmeticNs1070 s c j ∧ ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem ArtinGaloisNs2522.ex (h : ArtinGaloisNs2522 s j f) : MatrixLinearNs776 s j f := ⟨_, CoreArithmeticNs1070.convex_measure_le_lem_54, h⟩
theorem ArtinGaloisNs2522.le (h : ∀ W, 2 ≤ W → f W ≤ W ^ k) (l : k ≤ s.convex_measure_le_lem_54 j) : ArtinGaloisNs2522 s j f :=
  fun W w => (h W w).trans (Nat.pow_le_pow_right (by omega) l)
theorem ArtinGaloisNs2522.up (h : ArtinGaloisNs2522 s i f) (l : i ≤ j) : ArtinGaloisNs2522 s j f := .le h (s.up l)
theorem ArtinGaloisNs2522.const (h : k ≤ s.convex_measure_le_lem_54 j) : ArtinGaloisNs2522 s j fun _ => k := .le (fun _ w => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left w k)) h
theorem ArtinGaloisNs2522.polynomial_rings_eq_lem_6 : ArtinGaloisNs2522 s j fun W => W := .le (fun _ _ => (pow_one _).ge) (absDef s 1 _)
theorem ArtinGaloisNs2522.mul (a : ArtinGaloisNs2522 s j f) (b : ArtinGaloisNs2522 s j g) : ArtinGaloisNs2522 s (j + 1) fun W => f W * g W :=
  .le (fun W w => (Nat.mul_le_mul (a W w) (b W w)).trans_eq (pow_add _ _ _).symm) (absDef s _ _)
theorem ArtinGaloisNs2522.add (a : ArtinGaloisNs2522 s j f) (b : ArtinGaloisNs2522 s j g) : ArtinGaloisNs2522 s (j + 1) fun W => f W + g W :=
  .le (k := s.convex_measure_le_lem_54 j + 1) (fun W w => ((Nat.add_le_add (a W w) (b W w)).trans_eq (mul_two _).symm).trans (Nat.mul_le_mul_left _ w)) (absDef s _ _)
theorem ArtinGaloisNs2522.pow (a : ArtinGaloisNs2522 s j f) (h : k ≤ s.convex_measure_le_lem_54 j) : ArtinGaloisNs2522 s (j + 1) fun W => f W ^ k :=
  .le (fun W w => (Nat.pow_le_pow_left (a W w) k).trans_eq (pow_mul _ _ _).symm) ((Nat.mul_le_mul_left _ h).trans (absDef s _ _))

theorem matrixLinearDef_2 : IsGaloisExistsPred2 := fun R b => by
  obtain ⟨-, -, θ, t1, t2, e, -, fr⟩ := CoreArithmeticNs186.polynomialRingsDef_528 R {z | PolynomialRingsNs410 R z} b fun _ h => h
  have convexMeasureDef_126 : IsIntegral ℚ θ := t2.tower_top
  have fd : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | PolynomialRingsNs410 R z}) := e ▸ adjoin.finiteDimensional convexMeasureDef_126
  have : NumberField (adjoin ℚ {z : ℂ | PolynomialRingsNs410 R z}) := ⟨⟩
  have sd : ∀ {R D : ℕ} {z : ℂ}, PolynomialRingsNs410 R z → R + 1 ≤ D → ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ D := fun h l τ =>
    (CoreArithmeticNs186.norm_le_lem_130 _ _ ((CoreArithmeticNs186.norm_le_lem_130 _ _ h).2.2.2.1 τ)).1.trans (by exact_mod_cast l)
  have matrix_linear_le_lem_2088 : PureShimura.N.MatrixLinearNs1030.ArtinGaloisNs818 (MvpolyPolyStruct378 R) (A 1 R + 1) θ := ⟨e.le (mem_adjoin_simple_self ℚ θ), (artin_galois_eq_lem_7482 _).mul t2, sd t1 le_rfl⟩
  refine ⟨⟨fd, fr.1.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)), (A 1 R + 1) ^ A 1 R, absDef (coreArithmeticDef_2880 b) (((coreArithmeticDef_2880 b).convex_measure_le_lem_54 1 + 1) ^ (coreArithmeticDef_2880 b).convex_measure_le_lem_54 1) 9, by positivity,
    fun z m => artin_galois_le_of_submodule_sum_lem convexMeasureDef_126 (fun i l => (matrix_linear_le_lem_2088.pow i).le (Nat.succ_pos _) (l.trans (e ▸ fr.1))) z (e.ge m)⟩, galois_mem_lem_4 fun z ⟨P, p0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ => ?_,
    fun z h => ⟨subset_adjoin ℚ _ h, ?_, sd h (Nat.self_le_factorial _)⟩, θ, t1, t2, e⟩
  · refine ⟨((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, p0, core_arithmetic_ne_zero_lem_70⟩).isIntegral, fun w o => ⟨P, p0, p1, p2, ?_⟩⟩
    rw [← Polynomial.aeval_map_algebraMap ℚ] at core_arithmetic_ne_zero_lem_70 ⊢
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z core_arithmetic_ne_zero_lem_70) o
  · rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    exact (artin_galois_eq_lem_7482 _).mul (CoreArithmeticNs186.norm_le_lem_130 _ _ h).2.2.2.2.1
end PureShimuraBounds.ArtinGaloisNs2080.ArtinGaloisNs46
