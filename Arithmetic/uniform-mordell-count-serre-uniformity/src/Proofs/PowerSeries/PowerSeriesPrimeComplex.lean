module
public import Proofs.Matrix.MatrixZmodPrime16

public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 PowerSeries Function.Periodic Real

namespace PowerSeriesPrimeNs

def AuxNs562 (P : PowerSeries ℤ) (q x : ℂ) : Prop :=
  Summable (fun m => ‖((coeff m P : ℤ) : ℂ) * q ^ m‖) ∧ HasSum (fun m => ((coeff m P : ℤ) : ℂ) * q ^ m) x

theorem of_complex_lem_123 (r : ℕ) (q : ℂ) : AuxNs562 (X ^ r) q (q ^ r) := by
  have h : HasSum (fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) (q ^ r) := by
    convert hasSum_single (f := fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) r
      (fun m hm => by simp [coeff_X_pow, hm]) using 1
    simp [coeff_X_pow]
  refine ⟨?_, h⟩
  exact (hasSum_single (f := fun m => ‖((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m‖) r
    (fun m hm => by simp [coeff_X_pow, hm])).summable

theorem AuxNs562.mul {P Q : PowerSeries ℤ} {q x y : ℂ} (hP : AuxNs562 P q x) (hQ : AuxNs562 Q q y) :
    AuxNs562 (P * Q) q (x * y) := by
  have key : (fun m => ((coeff m (P * Q) : ℤ) : ℂ) * q ^ m) = fun m =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, (((coeff kl.1 P : ℤ) : ℂ) * q ^ kl.1) * (((coeff kl.2 Q : ℤ) : ℂ) * q ^ kl.2) := by
    funext m
    rw [coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl aux_sym_8910 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at aux_sym_8910
    rw [← aux_sym_8910, pow_add]
    push_cast
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hP.1 hQ.1
  refine ⟨(summable_congr fun m => congrArg norm (congrFun key m)).mpr hs, ?_⟩
  rw [key]
  convert hs.of_norm.hasSum using 1
  rw [← hP.2.tsum_eq, ← hQ.2.tsum_eq]
  exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.1 hQ.1

theorem AuxNs562.pow {P : PowerSeries ℤ} {q x : ℂ} (hP : AuxNs562 P q x) (s : ℕ) :
    AuxNs562 (P ^ s) q (x ^ s) := by
  induction s with
  | zero => simpa using of_complex_lem_123 0 q
  | succ s ih => simpa [pow_succ] using ih.mul hP

noncomputable def aux_sym_8048 (p : ℕ) (P : PowerSeries ℤ) : PowerSeries ℤ :=
  mk fun m => if p ∣ m then coeff (m / p) P else 0

theorem AuxNs562.of_power_series_complex_lem {P : PowerSeries ℤ} {p : ℕ} (hp : 0 < p) {q x : ℂ}
    (hP : AuxNs562 P (q ^ p) x) : AuxNs562 (aux_sym_8048 p P) q x := by
  have hinj : Function.Injective (fun k : ℕ => p * k) := fun a b h => by
    simpa [hp.ne'] using h
  have hcomp : (fun m => ((coeff m (aux_sym_8048 p P) : ℤ) : ℂ) * q ^ m) ∘ (fun k : ℕ => p * k) =
      fun k => ((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k := by
    funext k
    simp [PowerSeriesPrimeNs.aux_sym_8048, coeff_mk, hp.ne', pow_mul]
  have aux_sym_6647 : ∀ m ∉ Set.range (fun k : ℕ => p * k),
      ((coeff m (aux_sym_8048 p P) : ℤ) : ℂ) * q ^ m = 0 := by
    intro m hm
    have : ¬ p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
    simp [PowerSeriesPrimeNs.aux_sym_8048, coeff_mk, this]
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff (fun m hm => by simp [aux_sym_6647 m hm])]
    have : (fun m => ‖((coeff m (aux_sym_8048 p P) : ℤ) : ℂ) * q ^ m‖) ∘ (fun k : ℕ => p * k) =
        fun k => ‖((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k‖ := by
      funext k
      exact congrArg norm (congrFun hcomp k)
    rw [this]
    exact hP.1
  · rw [← hinj.hasSum_iff aux_sym_6647, hcomp]
    exact hP.2

theorem aux_lem_22184 {p n s k : ℕ} (h : auxDef_9115 p n s k) : 24 ∣ n + s * p := by
  rcases h with ⟨hn, h_step_21241, ⟨h3, rfl, -⟩ | ⟨h3, rfl, -⟩⟩ <;> omega

end PowerSeriesPrimeNs

open PowerSeriesPrimeNs in
theorem aux_lem_32656 (aux_sym_6589 : zmodPrimeComplexDef_9) (he : AuxNs3613) :
    zmodPrimeComplexDef_4 := by
  intro p n s k _ κ hp ht hκ x
  obtain ⟨b, hb, aux_sym_989⟩ := aux_sym_6589 p n κ hp ht.1 hκ x
  obtain ⟨c, -, hc⟩ := he
  obtain ⟨r, hr⟩ := aux_lem_22184 ht
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨fun m => coeff m (X ^ r * PowerSeries.mk b * aux_sym_8048 p (PowerSeries.mk c ^ s)), b, fun τ => ⟨?_, (hb τ).2⟩, aux_sym_989⟩
  have h_step_20161 : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have h1 : qParam 1 (τ : ℂ) = qParam p (τ : ℂ) ^ p := by
    simp only [qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hE : AuxNs562 (PowerSeries.mk c) (qParam p (τ : ℂ) ^ p) (∏' m : ℕ, (1 - qParam 1 (τ : ℂ) ^ (m + 1))) := by
    rw [← h1]
    simpa [AuxNs562, coeff_mk] using hc _ (norm_qParam_lt_one one_pos τ.im_pos)
  have hB : AuxNs562 (PowerSeries.mk b) (qParam p (τ : ℂ)) (aux_sym_5297 κ τ x / qParam (24 * p) τ ^ n) := by
    simpa [AuxNs562, coeff_mk] using hb τ
  have aux_sym_3246 := ((of_complex_lem_123 r _).mul hB).mul ((hE.pow s).of_power_series_complex_lem hp0)
  convert aux_sym_3246.2 using 1
  have hq : qParam p (τ : ℂ) ^ r = qParam (24 * p) (τ : ℂ) ^ n * qParam 24 (τ : ℂ) ^ s := by
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have : ((n : ℂ) + s * p) = 24 * r := by exact_mod_cast hr
    push_cast
    field_simp
    linear_combination (-(τ : ℂ)) * this
  have hQ : qParam (24 * p) (τ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
  rw [aux_sym_4133, ModularForm.eta, hq]
  field_simp
  ring

end aux_sym_5167.AuxNs105.aux_sym_66
