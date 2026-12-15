import Proofs.LinearRecurrence.ArtinGaloisNs300TensorLiouvilleStruct38
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.LinearRecurrence.TensorLiouvilleNs180DetPrimeSeparable
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180.ArtinGaloisNs300
open Matrix Polynomial
open Top (CoreArithmeticNs2402)
theorem linear_recurrence_le_of_prime_lem (n r : ℕ) [hr : Fact r.Prime] : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 r)) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ d ≤ n, ∀ (ζ : CoreArithmeticNs1920 d ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1 := by
  refine ⟨_, Nat.factorial_pos ((r ^ 2) ^ (n * n)), fun d l ζ e e0 h => ?_⟩
  have mvpolyPolyDef_182 := minpoly.monic (Matrix.isIntegral ζ)
  have val_iff_lem_160 : ∀ k, minpoly ℚ_[r] ζ ∣ (X ^ k - C 1 : ℤ_[r][X]).map (algebraMap _ _) ↔ ζ ^ k = 1 := fun k => by
    rw [minpoly.dvd_iff]; simp [sub_eq_zero]
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[r] (monic_X_pow_sub_C (1 : ℤ_[r]) e0.ne') ((val_iff_lem_160 e).2 h)
  rw [mvpolyPolyDef_182.leadingCoeff, C_1, mul_one] at hm
  have inj := IsFractionRing.injective ℤ_[r] ℚ_[r]
  have prop_fld_1252 : m.Monic := monic_of_injective inj (hm ▸ mvpolyPolyDef_182)
  let b := (AdjoinRoot.powerBasis' prop_fld_1252).basis
  have k : ∀ k, ζ ^ k = 1 ↔ Algebra.leftMulMatrix b (AdjoinRoot.root m) ^ k = 1 := fun k => by
    rw [← val_iff_lem_160, ← hm, map_dvd_map _ inj prop_fld_1252, ← AdjoinRoot.mk_eq_zero, ← map_pow, ← map_one (Algebra.leftMulMatrix b),
      (Algebra.leftMulMatrix_injective b).eq_iff, map_sub, map_pow, AdjoinRoot.mk_X, C_1, map_one, sub_eq_zero]
  have dg : m.natDegree ≤ n := by
    rcases subsingleton_or_nontrivial ℚ_[r] with _ | _
    · exact (not_subsingleton ℚ_[r] ‹_›).elim
    rw [← natDegree_map_eq_of_injective inj, hm]
    exact ((natDegree_le_of_dvd (minpoly_dvd_charpoly ζ) ζ.charpoly_monic.ne_zero).trans_eq (by simp)).trans l
  exact (k _).2 (core_arithmetic_exists_lem_600 e0.ne' ((k e).1 h) (Nat.pow_le_pow_right (pow_pos hr.out.pos 2) (Nat.mul_le_mul dg dg)))
theorem finrank_ne_zero_lem : IsPrimeLtPred := fun n r _ => let (.intro (b := _) c ⟨a, b⟩) := linear_recurrence_le_of_prime_lem n r; ⟨c, a, b n le_rfl⟩
theorem finrank_ne_zero_lem_22 (D : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 D) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun w => 0 < w ∧ ∀ (L : CoreArithmeticNs2402) [FiniteDimensional ℚ L], Module.finrank ℚ L ≤ D → ∀ x ∈ L, ∀ y ∈ L, ∀ e, 0 < e →
    y ≠ 0 → x ^ e = y ^ e → x ^ w = y ^ w := by
  obtain ⟨w, a, b⟩ := linear_recurrence_le_of_prime_lem D 2
  refine ⟨w, a, fun L _ l x hx y hy e e0 sumDef_200 h => ?_⟩
  let f := (Rat.castHom ℚ_[2]).mapMatrix.comp (Algebra.leftMulMatrix (Module.finBasis ℚ L)).toRingHom
  have inj : Function.Injective f := (Matrix.map_injective (Rat.castHom ℚ_[2]).injective).comp (Algebra.leftMulMatrix_injective _)
  have k : ∀ k, f ⟨x / y, div_mem hx hy⟩ ^ k = 1 ↔ x ^ k = y ^ k := fun k => by
    rw [← map_pow, ← map_one f, inj.eq_iff, Subtype.ext_iff, ← div_eq_one_iff_eq (pow_ne_zero k sumDef_200), ← div_pow]
    rfl
  exact (k w).1 (b _ l _ e e0 ((k e).2 h))
variable {n : ℕ} {δ : CoreArithmeticNs1920 n ℚ}
end PureShimura.TensorLiouvilleNs180.ArtinGaloisNs300
