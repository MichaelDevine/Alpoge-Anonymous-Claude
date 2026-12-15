module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.ArtinGalois.AnalyticZeroFreeIdealNormIdealPart2
public import Proofs.ArtinGalois.FieldIdealZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville AnalyticZeroFree.Field

section h_step_hyp_53760
variable {L : Type} [Field L] [NumberField L]

theorem zmod_eq_of_ideal_norm_ideal_lem {P : Nat.Primes} (hG : CoreArithmeticNs3170 L P) {𝔓 : Ideal (𝓞 L)} (h_step_hyp_63464 : 𝔓.IsPrime)
    (hN : Ideal.absNorm 𝔓 = (P : ℕ)) :
    ∃ matrix_linear_exists_lem_470 : ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n), (∀ n, RingHom.ker (matrix_linear_exists_lem_470 n) = 𝔓 ^ n) ∧
      ∀ (n : ℕ) (a : 𝓞 L), (((matrix_linear_exists_lem_470 (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = matrix_linear_exists_lem_470 n a := by
  have hPp : (P : ℕ).Prime := P.2
  have : Fact (P : ℕ).Prime := ⟨hPp⟩
  have hmem : (((P : ℕ) : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h0 := Ideal.absNorm_mem 𝔓
    rw [hN] at h0
    exact_mod_cast h0
  have h_ideal_eq_hyp_36 : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hPp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hPp)).isMaximal (by simpa using hPp.ne_zero)
  have hle : Ideal.span {((P : ℕ) : ℤ)} ≤ 𝔓.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap]
    simpa using hmem
  have h_eq_hyp_5534 : Ideal.span {((P : ℕ) : ℤ)} = 𝔓.under ℤ :=
    h_ideal_eq_hyp_36.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ 𝔓)) hle
  have val_fld_1804 : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := ⟨h_step_hyp_63464, ⟨h_eq_hyp_5534⟩⟩
  have := artin_galois_prop_of_ideal_prime_lem hPp val_fld_1804
  have := val_fld_1804.2
  have hf : 𝔓.inertiaDeg ℤ = 1 := by
    have h := artin_galois_eq_of_ideal_lem val_fld_1804
    rw [hN] at h
    exact (Nat.pow_eq_self_iff hPp.one_lt).1 h.symm
  have hq := fun n : ℕ => AnalyticZeroFree.Field.ideal_surj_eq_of_discr_lem (L := L) (P : ℕ) hG 𝔓 hf n
  let e : ∀ n : ℕ, (𝓞 L ⧸ 𝔓 ^ n) ≃+* ZMod ((P : ℕ) ^ n) := fun n =>
    ((RingHom.quotientKerEquivOfSurjective (hq n).1).symm.trans
      (Ideal.quotEquivOfEq (by rw [(hq n).2]; norm_cast))).trans
      (Int.quotientSpanNatEquivZMod ((P : ℕ) ^ n))
  refine ⟨fun n => (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)), fun n => ?_, ?_⟩
  · ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  · intro n x
    have hc : (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))).comp
        ((e (n + 1)).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ (n + 1)))) =
        (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)) := by
      ext y
      obtain ⟨k, hk⟩ := (hq (n + 1)).1 (Ideal.Quotient.mk _ y)
      have hxk : y - (k : 𝓞 L) ∈ 𝔓 ^ (n + 1) := by
        rw [← Ideal.Quotient.eq, ← hk]
        simp
      have h_step_hyp_3318 : y - (k : 𝓞 L) ∈ 𝔓 ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) hxk
      have h1 : Ideal.Quotient.mk (𝔓 ^ (n + 1)) y = Ideal.Quotient.mk (𝔓 ^ (n + 1)) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 hxk
      have h2 : Ideal.Quotient.mk (𝔓 ^ n) y = Ideal.Quotient.mk (𝔓 ^ n) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 h_step_hyp_3318
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, h1, h2, map_intCast]
    have := congrArg (fun f => f x) hc
    simp only [RingHom.comp_apply, ZMod.castHom_apply] at this
    simp only [RingHom.comp_apply]
    rw [← this, ZMod.cast_eq_val]

theorem artin_galois_eq_of_prime_lem_44 {P : Nat.Primes} (hP : (P : ℕ) ∈ primeAbsDef_8 L) : CoreArithmeticNs3170 L P := by
  obtain ⟨_, h1⟩ := hP
  unfold idealDiscrPrimeDef at h1
  split_ifs at h1 with hc
  · exact hc.2
  · exact absurd h1 zero_ne_one

theorem ideal_norm_ideal_eq_of_prime_lem_2 {P : Nat.Primes} (hP : (P : ℕ) ∈ primeAbsDef_8 L) {𝔓 : Ideal (𝓞 L)}
    (h_step_hyp_63464 : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L)) : Ideal.absNorm 𝔓 = (P : ℕ) :=
  (ideal_norm_ideal_discr_dvd_lem hP h_step_hyp_63464).1

end h_step_hyp_53760

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

def zmodIdealNormIdealDef (IsMultiplicativeSpectrumPoint : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ IsMultiplicativeSpectrumPoint, CoreArithmeticNs3170 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) (P : Nat.Primes) (hP : P ∈ IsMultiplicativeSpectrumPoint)
    (n : ℕ) : 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  (zmod_eq_of_ideal_norm_ideal_lem (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose n

def idealNormIdealDef (IsMultiplicativeSpectrumPoint : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ IsMultiplicativeSpectrumPoint, CoreArithmeticNs3170 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) : CombinatoricsGraphNs232 L :=
  { w with
    IsMultiplicativeSpectrumPoint := IsMultiplicativeSpectrumPoint
    prop_fld_1344 := fun P hP => (h P hP).1
    ι := fun P hP => (ZMod.castHom (dvd_pow_self (P : ℕ) one_ne_zero) (PrimeZmodPrimeStruct P)).comp (zmodIdealNormIdealDef IsMultiplicativeSpectrumPoint 𝔓 h P hP 1)
    prime_zmod_mem_fld := zmodIdealNormIdealDef IsMultiplicativeSpectrumPoint 𝔓 h
    prime_mem_fld := fun P hP n a => (zmod_eq_of_ideal_norm_ideal_lem (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.2 n a
    prime_mem_fld_2 := fun P hP a => by
      simp only [RingHom.comp_apply, ZMod.castHom_apply]
      exact ZMod.cast_eq_val _ }

variable (IsMultiplicativeSpectrumPoint : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
  (h : ∀ P ∈ IsMultiplicativeSpectrumPoint, CoreArithmeticNs3170 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ))

@[simp] theorem artin_galois_eq_lem_2728 : (w.idealNormIdealDef IsMultiplicativeSpectrumPoint 𝔓 h).toConvexMeasureReductionNs = w.toConvexMeasureReductionNs := rfl

@[simp] theorem artin_galois_eq_lem_5838 : (w.idealNormIdealDef IsMultiplicativeSpectrumPoint 𝔓 h).artinGaloisDef_1328 = w.artinGaloisDef_1328 := rfl

@[simp] theorem artin_galois_eq_lem_2680 : (w.idealNormIdealDef IsMultiplicativeSpectrumPoint 𝔓 h).m0 = w.m0 := rfl

@[simp] theorem artin_galois_eq_lem_6590 : (w.idealNormIdealDef IsMultiplicativeSpectrumPoint 𝔓 h).combinatoricsGraphDef_32 = w.combinatoricsGraphDef_32 := rfl

@[simp] theorem prime_mem_lem_18 : (w.idealNormIdealDef IsMultiplicativeSpectrumPoint 𝔓 h).IsMultiplicativeSpectrumPoint = IsMultiplicativeSpectrumPoint := rfl

theorem artin_galois_eq_of_prime_lem_16 (P : Nat.Primes) (hP : P ∈ IsMultiplicativeSpectrumPoint) (n : ℕ) :
    RingHom.ker ((w.idealNormIdealDef IsMultiplicativeSpectrumPoint 𝔓 h).prime_zmod_mem_fld P hP n) = 𝔓 P ^ n :=
  (zmod_eq_of_ideal_norm_ideal_lem (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.1 n

theorem artin_galois_iff_of_prime_lem_2 {P : Nat.Primes} (hP : P ∈ IsMultiplicativeSpectrumPoint) (n : ℕ) (a : 𝓞 L) :
    (w.idealNormIdealDef IsMultiplicativeSpectrumPoint 𝔓 h).matrix_linear_exists_lem_470 P n a = 0 ↔ a ∈ 𝔓 P ^ n := by
  have hP' : P ∈ (w.idealNormIdealDef IsMultiplicativeSpectrumPoint 𝔓 h).IsMultiplicativeSpectrumPoint := hP
  rw [← artin_galois_eq_of_prime_lem_16 w IsMultiplicativeSpectrumPoint 𝔓 h P hP n, RingHom.mem_ker]
  simp only [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP']
  rfl

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
