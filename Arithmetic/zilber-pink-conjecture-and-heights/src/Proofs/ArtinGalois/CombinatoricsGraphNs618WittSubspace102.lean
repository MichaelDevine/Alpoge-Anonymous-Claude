module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeZmodPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs722
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

def wittSubspaceDef_102 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) :
    H × f.ker ≃ G where
  toFun p := Function.surjInv hf p.1 + p.2
  invFun g := (f g, ⟨g - Function.surjInv hf (f g), by
    rw [AddMonoidHom.mem_ker, map_sub, Function.surjInv_eq hf, sub_self]⟩)
  left_inv p := by
    have hk : f p.2 = 0 := p.2.2
    have h1 : f (Function.surjInv hf p.1 + p.2) = p.1 := by
      rw [map_add, Function.surjInv_eq hf, hk, add_zero]
    ext
    · exact h1
    · simp only [h1, add_sub_cancel_left]
  right_inv g := by simp

theorem artin_galois_eq_of_surj_lem_32 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Surjective f) (a : H) (r : f.ker) : f (wittSubspaceDef_102 f hf (a, r)) = a := by
  have hk : f r = 0 := r.2
  change f (Function.surjInv hf a + r) = a
  rw [map_add, Function.surjInv_eq hf, hk, add_zero]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def zmodDef_186 (w : CombinatoricsGraphNs232 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n c₁ : ℕ) :
    convexMeasureDef_696 w.D (c₁ * (P : ℕ) ^ (n + 1)) →+ ZMod ((P : ℕ) ^ (n + 1)) where
  toFun x := ∑ j, ZMod.castHom (dvd_mul_left _ _) (ZMod ((P : ℕ) ^ (n + 1))) (x j) *
    w.prime_zmod_mem_fld P hP (n + 1) (w.matrix_linear_eq_of_mvpoly_poly_lem β j)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem artin_galois_eq_of_prime_lem_26 (w : CombinatoricsGraphNs232 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n c₁ : ℕ) [NeZero c₁]
    (x : convexMeasureDef_696 w.D (c₁ * (P : ℕ) ^ (n + 1))) :
    zmodDef_186 w β hP n c₁ x = w.matrix_linear_exists_lem_470 P (n + 1) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  rw [w.matrix_eq_lem_658 hP]
  simp only [zmodDef_186, AddMonoidHom.coe_mk, ZeroHom.coe_mk, core_arithmetic_iff_lem_206, map_sum, map_zsmul, zsmul_eq_mul,
    Int.cast_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]

theorem surj_prop_lem_10 (w : CombinatoricsGraphNs232 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n c₁ : ℕ)
    [NeZero c₁] : Function.Surjective (zmodDef_186 w β hP n c₁) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  intro a
  set t : 𝓞 L := ((a.val : ℕ) : 𝓞 L)
  set x := zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (c₁ * (P : ℕ) ^ (n + 1)) t
  refine ⟨x, ?_⟩
  have h0 : zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (c₁ * (P : ℕ) ^ (n + 1)) (t - core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) = 0 := by
    have := map_sub (coreArithmeticDef_320 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (c₁ * (P : ℕ) ^ (n + 1))) t (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x)
    rw [ideal_iff_lem_4, ideal_iff_lem_4, ideal_iff_lem_4, zmod_eq_lem_198] at this
    rw [this, sub_self]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 ((combinatorics_graph_eq_lem_5302 _ _ _).1 h0)
  have hQ : w.matrix_linear_exists_lem_470 P (n + 1) (((c₁ * (P : ℕ) ^ (n + 1) : ℕ)) : 𝓞 L) = 0 := by
    rw [w.zmod_le_lem_70 hP, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have ht : w.matrix_linear_exists_lem_470 P (n + 1) t = a := by
    rw [w.zmod_le_lem_70 hP, ZMod.natCast_zmod_val]
  have hd : w.matrix_linear_exists_lem_470 P (n + 1) (t - core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) = 0 := by
    rw [← hs, w.matrix_eq_lem_990 hP, hQ, mul_zero]
  rw [artin_galois_eq_of_prime_lem_26, ← ht]
  rw [map_sub, sub_eq_zero] at hd
  exact hd.symm

theorem supp_abs_exists_lem (w : CombinatoricsGraphNs232 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n c₁ : ℕ) [NeZero c₁] :
    ∃ (ρ' : Type) (_ : Fintype ρ') (_ : DecidableEq ρ') (_ : Nonempty ρ')
      (matrix_linear_eq_zero_lem_1628 : ZMod ((P : ℕ) ^ (n + 1)) × ρ' ≃ convexMeasureDef_696 w.D (c₁ * (P : ℕ) ^ (n + 1))),
      ∀ a r, w.matrix_linear_exists_lem_470 P (n + 1) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (matrix_linear_eq_zero_lem_1628 (a, r))) = a := by
  classical
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  refine ⟨(zmodDef_186 w β hP n c₁).ker, inferInstance, inferInstance, ⟨0⟩,
    wittSubspaceDef_102 _ (surj_prop_lem_10 w β hP n c₁), fun a r => ?_⟩
  rw [← artin_galois_eq_of_prime_lem_26 w β hP n c₁]
  exact artin_galois_eq_of_surj_lem_32 _ _ a r

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs722
