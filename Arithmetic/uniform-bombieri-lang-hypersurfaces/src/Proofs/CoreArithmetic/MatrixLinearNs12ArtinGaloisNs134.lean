module
public import Proofs.CoreArithmetic.MatrixLinearNs12SumZmodZmod

public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries PowerSeries Function.Periodic Real

namespace CoreArithmeticNs3502

def ArtinGaloisNs134 (P : PowerSeries ℤ) (q x : ℂ) : Prop :=
  Summable (fun m => ‖((coeff m P : ℤ) : ℂ) * q ^ m‖) ∧ HasSum (fun m => ((coeff m P : ℤ) : ℂ) * q ^ m) x

theorem has_sum_coeff_eq_lem (r : ℕ) (q : ℂ) : ArtinGaloisNs134 (X ^ r) q (q ^ r) := by
  have h : HasSum (fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) (q ^ r) := by
    convert hasSum_single (f := fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) r
      (fun m hm => by simp [coeff_X_pow, hm]) using 1
    simp [coeff_X_pow]
  refine ⟨?_, h⟩
  exact (hasSum_single (f := fun m => ‖((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m‖) r
    (fun m hm => by simp [coeff_X_pow, hm])).summable

theorem ArtinGaloisNs134.mul {P Q : PowerSeries ℤ} {q x y : ℂ} (hP : ArtinGaloisNs134 P q x) (hQ : ArtinGaloisNs134 Q q y) :
    ArtinGaloisNs134 (P * Q) q (x * y) := by
  have key : (fun m => ((coeff m (P * Q) : ℤ) : ℂ) * q ^ m) = fun m =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, (((coeff kl.1 P : ℤ) : ℂ) * q ^ kl.1) * (((coeff kl.2 Q : ℤ) : ℂ) * q ^ kl.2) := by
    funext m
    rw [coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl artin_galois_exists_lem_838 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at artin_galois_exists_lem_838
    rw [← artin_galois_exists_lem_838, pow_add]
    push_cast
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hP.1 hQ.1
  refine ⟨(summable_congr fun m => congrArg norm (congrFun key m)).mpr hs, ?_⟩
  rw [key]
  convert hs.of_norm.hasSum using 1
  rw [← hP.2.tsum_eq, ← hQ.2.tsum_eq]
  exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.1 hQ.1

theorem ArtinGaloisNs134.pow {P : PowerSeries ℤ} {q x : ℂ} (hP : ArtinGaloisNs134 P q x) (s : ℕ) :
    ArtinGaloisNs134 (P ^ s) q (x ^ s) := by
  induction s with
  | zero => simpa using has_sum_coeff_eq_lem 0 q
  | succ s ih => simpa [pow_succ] using ih.mul hP

noncomputable def IsCoeffLtPred10 (p : ℕ) (P : PowerSeries ℤ) : PowerSeries ℤ :=
  mk fun m => if p ∣ m then coeff (m / p) P else 0

theorem ArtinGaloisNs134.core_arithmetic_prop_lem_206 {P : PowerSeries ℤ} {p : ℕ} (hp : 0 < p) {q x : ℂ}
    (hP : ArtinGaloisNs134 P (q ^ p) x) : ArtinGaloisNs134 (IsCoeffLtPred10 p P) q x := by
  have hinj : Function.Injective (fun k : ℕ => p * k) := fun a b h => by
    simpa [hp.ne'] using h
  have hcomp : (fun m => ((coeff m (IsCoeffLtPred10 p P) : ℤ) : ℂ) * q ^ m) ∘ (fun k : ℕ => p * k) =
      fun k => ((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k := by
    funext k
    simp [CoreArithmeticNs3502.IsCoeffLtPred10, coeff_mk, hp.ne', pow_mul]
  have witt_subspace_eq_zero_lem_174 : ∀ m ∉ Set.range (fun k : ℕ => p * k),
      ((coeff m (IsCoeffLtPred10 p P) : ℤ) : ℂ) * q ^ m = 0 := by
    intro m hm
    have : ¬ p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
    simp [CoreArithmeticNs3502.IsCoeffLtPred10, coeff_mk, this]
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff (fun m hm => by simp [witt_subspace_eq_zero_lem_174 m hm])]
    have : (fun m => ‖((coeff m (IsCoeffLtPred10 p P) : ℤ) : ℂ) * q ^ m‖) ∘ (fun k : ℕ => p * k) =
        fun k => ‖((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k‖ := by
      funext k
      exact congrArg norm (congrFun hcomp k)
    rw [this]
    exact hP.1
  · rw [← hinj.hasSum_iff witt_subspace_eq_zero_lem_174, hcomp]
    exact hP.2

theorem abs_lt_lem_348 {p n s k : ℕ} (h : IsPrimeZmodDvdPred p n s k) : 24 ∣ n + s * p := by
  rcases h with ⟨hn, h_dvd_hyp_98, ⟨h3, rfl, -⟩ | ⟨h3, rfl, -⟩⟩ <;> omega

end CoreArithmeticNs3502

open CoreArithmeticNs3502 in
theorem core_arithmetic_prop_lem_3862 (core_arithmetic_eq_lem_15176 : IsHasSumPrimeNormExistsPred) (he : CoreArithmeticNs2096) :
    IsHasSumPrimeSumExistsPred := by
  intro p n s k _ κ hp ht hκ x
  obtain ⟨b, hb, polynomial_rings_eq_lem_496⟩ := core_arithmetic_eq_lem_15176 p n κ hp ht.1 hκ x
  obtain ⟨c, -, hc⟩ := he
  obtain ⟨r, hr⟩ := abs_lt_lem_348 ht
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨fun m => coeff m (X ^ r * PowerSeries.mk b * IsCoeffLtPred10 p (PowerSeries.mk c ^ s)), b, fun τ => ⟨?_, (hb τ).2⟩, polynomial_rings_eq_lem_496⟩
  have h_lt_hyp_808 : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have h1 : qParam 1 (τ : ℂ) = qParam p (τ : ℂ) ^ p := by
    simp only [qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hE : ArtinGaloisNs134 (PowerSeries.mk c) (qParam p (τ : ℂ) ^ p) (∏' m : ℕ, (1 - qParam 1 (τ : ℂ) ^ (m + 1))) := by
    rw [← h1]
    simpa [ArtinGaloisNs134, coeff_mk] using hc _ (norm_qParam_lt_one one_pos τ.im_pos)
  have hB : ArtinGaloisNs134 (PowerSeries.mk b) (qParam p (τ : ℂ)) (matrixDef_484 κ τ x / qParam (24 * p) τ ^ n) := by
    simpa [ArtinGaloisNs134, coeff_mk] using hb τ
  have core_arithmetic_eq_lem_7230 := ((has_sum_coeff_eq_lem r _).mul hB).mul ((hE.pow s).core_arithmetic_prop_lem_206 hp0)
  convert core_arithmetic_eq_lem_7230.2 using 1
  have hq : qParam p (τ : ℂ) ^ r = qParam (24 * p) (τ : ℂ) ^ n * qParam 24 (τ : ℂ) ^ s := by
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have : ((n : ℂ) + s * p) = 24 * r := by exact_mod_cast hr
    push_cast
    field_simp
    linear_combination (-(τ : ℂ)) * this
  have hQ : qParam (24 * p) (τ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
  rw [contDef_28, ModularForm.eta, hq]
  field_simp
  ring

end Arithmetic2.Variants.MatrixLinearNs12
