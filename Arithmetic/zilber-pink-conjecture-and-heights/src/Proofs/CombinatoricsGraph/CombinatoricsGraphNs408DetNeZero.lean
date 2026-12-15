import Proofs.CombinatoricsGraph.CombinatoricsGraphNs408MvpolyPolyEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExistsPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CombinatoricsGraphNs408
open Matrix Polynomial PureShimura.L PureShimura.MatrixLinearNs1452.MatrixLinearNs1444
open IsNilpotent (exp)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {A X Y : CoreArithmeticNs1920 n K} {x e h t : IsPolynomialRingsEqPred490 n K} {a : K}
variable {s : Finset ℤ} {O : Finset (IsPolynomialRingsEqPred490 n K)} {χ ψ : IsPolynomialRingsEqPred490 n K → ℤ}
theorem det_ne_zero_lem_114 : IsPolyDetAbsExistsPred := by
  refine fun n L u => ⟨_, Nat.factorial_pos ((n + 1) ^ n), fun K _ _ h z z0 ⟨s, hs⟩ => ?_⟩
  classical
  replace u : (matrix_linear_mem_lem_2370 L K).det ≠ 0 := by
    rw [show matrix_linear_mem_lem_2370 L K = (Rat.castHom K).mapMatrix (matrix_linear_mem_lem_2370 L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 u
  replace hs : MatrixLinearNs2282 L s h := by
    rw [← aeval_map_algebraMap K] at hs
    simpa [MatrixLinearNs2282, Lagrange.nodal, Polynomial.map_prod] using hs
  have it : ∀ t, (∃ w ∈ U L K, w *ᵥ h = t) → MatrixLinearNs2282 L s t := by
    rintro _ ⟨w, abelianHeightsDef_260, rfl⟩
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := abs_exists_lem_162 abelianHeightsDef_260
    rw [MatrixLinearNs2282, ← mul_one (aeval _ _), ← j, ← mul_assoc, ← polynomialRingsDef_692 (a h), hs, mul_zero, zero_mul]
  obtain ⟨O, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, IsMatrixLinearLePred76⟩ := Set.Finite.exists_maximalFor' Finset.card
    {O : Finset (IsPolynomialRingsEqPred490 n K) | h ∈ O ∧ (∀ t ∈ O, ConvexMeasureNs1494 L O 0 t) ∧ ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t}
    ((Set.finite_Iic _).subset (Set.forall_mem_image.2 fun O m => bound u (fun t a => it t (m.2.2 t a)) m.2.1 m.2.2))
    ⟨{h}, by simp, by simp [ConvexMeasureNs1494, matrix_linear_eq_zero_lem_986], by simpa using ⟨1, one_mem _, one_mulVec h⟩⟩
  have i := fun t a => it t (core_arithmetic_le_lem_1400 t a)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (Finset.card_pos.2 ⟨h, matrix_linear_le_lem_2040⟩) (bound u i polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400)
  have D : ∀ (j : ℤ) χ x, ConvexMeasureNs1494 L O χ x → ∀ t ∈ O, linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s (fun i => z ^ (j * i)) t *ᵥ x = z ^ (j * χ t) • x :=
    fun j χ x v t m => (i t m).linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (v t m) _
  have matrix_linear_le_lem_2338 : ∀ χ x, ConvexMeasureNs1494 L O χ x → x ≠ 0 → ∑ t ∈ O, χ t = 0 := fun χ x v x0 => by_contra fun ne => by
    obtain ⟨t, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨r, r1, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, r2⟩ := core_arithmetic_eq_lem_114 u i polynomial_rings_le_lem_1078 v m z
    obtain ⟨-, ⟨r', -, j⟩, -⟩ := abs_exists_lem_162 r1
    have st : ∀ t ∈ O, r *ᵥ t ∈ O := fun t m => by_contra fun n => by
      have c : ∀ t' ∈ O, ad L K t' *ᵥ r *ᵥ t = 0 := fun t' m' => by
        rw [r2 t m, mulVec_sub, mulVec_smul, polynomial_rings_le_lem_1078 t m t' m', linear_recurrence_eq_lem_486 t' m']
        simp
      have := IsMatrixLinearLePred76 (j := insert (r *ᵥ t) O) ⟨Finset.mem_insert_of_mem matrix_linear_le_lem_2040, by
        simp only [ConvexMeasureNs1494, Finset.forall_mem_insert, Pi.zero_apply, Int.cast_zero, zero_smul] at polynomial_rings_le_lem_1078 ⊢
        exact ⟨⟨matrix_linear_eq_zero_lem_986 _, c⟩, fun t' m' => ⟨by rw [matrix_eq_lem_1910, c t' m', neg_zero], polynomial_rings_le_lem_1078 t' m'⟩⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨(core_arithmetic_le_lem_1400 t m).elim fun w e => ⟨_, mul_mem r1 e.1, by rw [← mulVec_mulVec, e.2]⟩, core_arithmetic_le_lem_1400⟩⟩
        (Finset.card_le_card (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem n] at this
      omega
    have inj : Function.Injective r.mulVec := mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j)
    have := Finset.sum_image (s := O) (f := id) inj.injOn
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 st) (Finset.card_image_of_injective _ inj).ge,
      Finset.sum_congr rfl (show ∀ t ∈ O, id (r *ᵥ t) = id t - _ from r2), Finset.sum_sub_distrib, ← Finset.sum_smul, eq_comm,
      sub_eq_self, ← Int.cast_sum] at this
    rw [(smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 ne), sum_eq_zero_lem_176, zero_mulVec] at linear_recurrence_eq_lem_500
    exact smul_ne_zero two_ne_zero x0 linear_recurrence_eq_lem_500.symm
  have aut : MatrixLinearNs2814 L (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s (fun i => z ^ (q * i)) h) := submodule_abs_le_of_matrix_lem i polynomial_rings_le_lem_1078 (LinearMap.eqLocus (matrixLinearDef_444 _ (matrixDef_478 L K)) (submodule_iff_lem_122 _ (matrix_linear_mem_lem_2048 _ (matrixDef_478 L K))))
    fun χ x v => matrix_eq_lem_776 i polynomial_rings_le_lem_1078 fun ψ y v' => by
      rw [matrix_linear_eq_lem_11476, matrix_linear_eq_lem_4584, matrix_linear_eq_lem_1124, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_13338, ← mulVec_mulVec, ← mulVec_mulVec, D _ _ _ (v.matrix_linear_le_of_matrix_lem_2 v') h matrix_linear_le_lem_2040, D _ _ _ v h matrix_linear_le_lem_2040,
        D _ _ _ v' h matrix_linear_le_lem_2040, matrix_linear_eq_zero_lem_1314, mulVec_smul, smul_mulVec, smul_smul, Pi.add_apply, mul_add, zpow_add₀ z0, mul_comm]
  obtain ⟨τ, t1, t2⟩ := sum_prod_mem_of_mvpoly_poly_lem (L := L) (O := O) (U L K) (fun t χ => z ^ (-q * χ t) * z ^ (q * χ h)) O fun t m => by
    obtain ⟨w, abelianHeightsDef_260, rfl⟩ := core_arithmetic_le_lem_1400 t m
    obtain ⟨a, ⟨w', complexAnalyticDef_38, j⟩, c⟩ := abs_exists_lem_162 abelianHeightsDef_260
    refine ⟨_, mul_mem (c _ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s (fun i => z ^ (-q * i)) h) aut (matrix_eq_lem_776 i polynomial_rings_le_lem_1078 fun χ x v => ?_)) complexAnalyticDef_38, fun χ x v => ?_⟩
    · rw [← mulVec_mulVec, D _ _ _ v h matrix_linear_le_lem_2040, mulVec_smul, D _ _ _ v h matrix_linear_le_lem_2040, smul_smul, ← zpow_add₀ z0]
      simp
    · rw [mul_assoc _ w, show w * linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s _ h = linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s _ (w *ᵥ h) * w from polynomialRingsDef_692 (a h) _, mul_assoc, mul_assoc, j, mul_one,
        ← mulVec_mulVec, D _ _ _ v _ m, mulVec_smul, D _ _ _ v h matrix_linear_le_lem_2040, smul_smul]
  refine ⟨τ, t1, fun x j e => ?_⟩
  rw [show τ = linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s (fun i => z ^ ((O.card * q : ℕ) * i)) h from matrix_eq_lem_776 i polynomial_rings_le_lem_1078 fun χ x v => ?_, hq]
  · exact hs.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 e _
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [t2 χ x v, D _ _ _ v h matrix_linear_le_lem_2040, Finset.prod_mul_distrib, Finset.prod_const, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    show ∏ t ∈ O, z ^ (-q * χ t) = z ^ ∑ t ∈ O, -q * χ t from ?_, ← Finset.mul_sum, matrix_linear_le_lem_2338 χ x v x0, mul_zero, zpow_zero, one_mul,
    Nat.cast_mul, mul_comm _ (O.card : ℤ), mul_assoc]
  exact O.induction_on (by simp) fun a T m ih => by rw [Finset.prod_insert m, Finset.sum_insert m, zpow_add₀ z0, ih]
end PureShimura.CoreArithmeticNs1734.CombinatoricsGraphNs408
