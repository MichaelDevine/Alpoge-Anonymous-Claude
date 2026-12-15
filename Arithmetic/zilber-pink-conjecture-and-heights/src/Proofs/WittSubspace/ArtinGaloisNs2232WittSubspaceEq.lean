import Proofs.WittSubspace.ArtinGaloisNs2232WittSubspaceDvd
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs3068
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.ArtinGaloisNs2232
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : PolynomialRingsNs1660 e) {d j : ℕ} {y : r.O}
theorem witt_subspace_eq_lem_576 (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (wt : IsNcardAbsExistsPred22) : IsIdealMonoExistsPred := fun _ => ⟨2, two_pos, fun p e _ p2 r => ⟨mono r, core_arithmetic_mem_lem_790 r, fun _ => PolynomialRingsNs498 r mvpolyPolyIdealDef_138, fun d j l => by
  have := matrix_linear_prop_of_mvpoly_poly_lem_2 r
  haveI := Fact.mk e.v.hp.1
  obtain ⟨k, rfl⟩ : ∃ k, d = j + k := ⟨d - j, by omega⟩
  let u : r.A (j + k) := ⟨_, core_arithmetic_mem_lem_1174 r _⟩
  let τ : r.A (j + k) := ⟨r.τ.1, pow_one r.τ.1 ▸ core_arithmetic_exists_lem_776 r _ 1⟩
  have a : u * τ ^ (j + k) = p := Subtype.ext (up r _)
  have p0 : (p : r.A (j + k)) ≠ 0 := fun z => r.core_arithmetic_dvd_lem_44.1.1.ne_zero (congrArg Subtype.val z)
  have : ∀ n : ℕ, ∃ q, (n + 1).factorial • q = (u * τ ^ k) ^ n ∧ u ^ (n - n / 2) ∣ q := fun n => by
    obtain ⟨v, m, c, w⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n + 1).factorial_ne_zero p e.v.hp.1.ne_one
    have b := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := n + 1) n.succ_ne_zero
    have b' := Nat.mul_le_mul (show 2 ≤ p - 1 by omega) ((padicValNat_dvd_iff_le (n + 1).factorial_ne_zero).1 ⟨m, w⟩)
    obtain ⟨s, rfl⟩ : ∃ s, n = v + (v + s) := ⟨n - 2 * v, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = j + k' := ⟨k - j, by omega⟩
    obtain ⟨z, hz⟩ := (core_arithmetic_prop_of_ideal_prime_lem_12 (coreArithmeticDef_2748 r _) e.v.hp.1 ⟨_, a.symm⟩ c).exists_right_inv
    refine ⟨u ^ (v + s) * (z * τ ^ (k' * v + (j + k') * s)), ?_, (pow_dvd_pow u (by omega)).mul_right _⟩
    rw [w, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, ← a]
    linear_combination (u * τ ^ (j + k')) ^ (v + (v + s)) * hz
  choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using this
  refine ⟨u, u * τ ^ k, rfl, core_arithmetic_eq_lem_17470 r j k, ⟨.of_ne_zero p0, .of_ne_zero fun z => p0 (by rw [← a, pow_add, mul_left_comm, z, mul_zero]),
    coreArithmeticDef_2748 r _, Ideal.mem_span_singleton.2 ⟨_, a.symm⟩, Ideal.mem_span_singleton.2 ⟨_, rfl⟩, q, witt_subspace_eq_lem_336, fun n => Ideal.mem_span_singleton.2
      ((dvd_pow_self u (by omega)).trans (core_arithmetic_exists_lem_182 _)), fun s => Filter.eventually_atTop.2 ⟨2 * s, fun n b => ?_⟩⟩, witt_subspace_exists_lem_56 r mvpolyPolyIdealDef_138 wt, sum_exists_lem_6 r mvpolyPolyIdealDef_138 wt⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow u (by omega)).trans (core_arithmetic_exists_lem_182 n)⟩⟩
end PureShimura.CoreArithmeticNs1734.ArtinGaloisNs2232
