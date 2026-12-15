import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearNs1132
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmetic850
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs3034PrimeAbsExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing
variable {Λ : ArtinGaloisFramesNs l} {ν μ : Fin l → ℤ}
theorem Std.core_arithmetic_lt_lem_98 (σ : Std H) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 H))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → MatrixLinearNs2206 H R ∧ CoreArithmeticNs654 H R ∧ MatrixLinearNs556 H R ∧ MatrixLinearNs1132 H R :=
  PureShimuraBounds.CoreArithmeticNs3352.mvpoly_poly_coeff_ne_zero_lem 1 σ.suppCoeffSumDef_2 fun _ => PureShimuraBounds.CoreArithmeticNs3352.artin_galois_prop_lem_2462 σ.suppCoeffSumDef_2 (PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_exists_lem_916 σ)
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : CoreArithmeticNs3224 p φ)
include w
end
theorem core_arithmetic_eq_lem_14316 (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) : ArtinGaloisNs1838.IsCoreArithmeticExistsPred390 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.core_arithmetic_lt_lem_98
  refine (CoreArithmeticNs3034.prime_abs_exists_lem_8 coeff_nat_deg_sum_iff_lem s c).core_arithmetic_eq_lem_240 fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := core_arithmetic_eq_lem_11510 coeff_nat_deg_sum_iff_lem e
  have γ := (hc e.W (w.tensor_liouville_prop_lem_2 (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 core_arithmetic_eq_lem_20322 => ?_, abelian_heights_eq_lem_8 ⟨fun x x' => ∃ g : CoreArithmeticNs1920 e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      ArtinGaloisNs1838.cont_eq_lem_108 p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z matrix_linear_mem_lem_1776 y matrix_linear_ne_zero_lem_38 using fun a b => w.zmodZmodDef_58 (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.artinGaloisDef_1360 a b - g a b)
    obtain ⟨g', -, -, coreArithmeticDef_2204⟩ := γ.matrix_linear_exists_lem_162 g1
    have IsMvpolyPolyCardExistsPred10 : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.submodule_eq_lem_354.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * ArtinGaloisNs1838.cont_eq_lem_108 p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [ArtinGaloisNs1838.cont_eq_lem_108, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (ArtinGaloisNs1838.cont_eq_lem_108 p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.tensor_liouville_le_lem_2.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (IsMvpolyPolyCardExistsPred10 k)).1, fun k => (abs_le.1 (IsMvpolyPolyCardExistsPred10 k)).2⟩, fun a b => ⟨z a b, matrix_linear_mem_lem_1776 a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [core_arithmetic_eq_lem_15176, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', coreArithmeticDef_2204, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (matrix_linear_ne_zero_lem_38 a b)))
  exact co e.W (.id _) e.artinGaloisDef_1360 N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (core_arithmetic_eq_lem_20322 a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)
end PureShimura.MatrixLinearNs1452
