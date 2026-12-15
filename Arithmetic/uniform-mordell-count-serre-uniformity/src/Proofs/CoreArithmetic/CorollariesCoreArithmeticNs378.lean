module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticIffPart3

@[expose] public section

namespace Corollaries

open Polynomial

variable {L : Type} [Field L]

private def CoreArithmeticNs378 (Ψ : L[X]) (r : RatFunc L) : Prop :=
  ∃ n : ℕ, ∃ q : L[X], r * algebraMap L[X] (RatFunc L) (Ψ ^ n) = algebraMap L[X] (RatFunc L) q

private lemma core_arithmetic_eq_lem_9862 (Ψ q : L[X]) : CoreArithmeticNs378 Ψ (algebraMap L[X] (RatFunc L) q) :=
  ⟨0, q, by simp⟩

private lemma CoreArithmeticNs378.add {Ψ : L[X]} {r s : RatFunc L} (hr : CoreArithmeticNs378 Ψ r) (hs : CoreArithmeticNs378 Ψ s) :
    CoreArithmeticNs378 Ψ (r + s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * Ψ ^ b + q₂ * Ψ ^ a, ?_⟩
  simp only [pow_add, map_mul, map_add, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma CoreArithmeticNs378.mul {Ψ : L[X]} {r s : RatFunc L} (hr : CoreArithmeticNs378 Ψ r) (hs : CoreArithmeticNs378 Ψ s) :
    CoreArithmeticNs378 Ψ (r * s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * q₂, ?_⟩
  simp only [pow_add, map_mul, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma CoreArithmeticNs378.mvpoly_poly_eq_lem_14 {Ψ : L[X]} {r : RatFunc L} (hr : CoreArithmeticNs378 Ψ r) : CoreArithmeticNs378 Ψ (-r) := by
  obtain ⟨a, q, h⟩ := hr
  exact ⟨a, -q, by rw [map_neg, ← h]; ring⟩

private lemma CoreArithmeticNs378.core_arithmetic_prop_lem_12 {Ψ : L[X]} {r s : RatFunc L} (hr : CoreArithmeticNs378 Ψ r) (hs : CoreArithmeticNs378 Ψ s) :
    CoreArithmeticNs378 Ψ (r - s) := by
  rw [sub_eq_add_neg]
  exact hr.add hs.mvpoly_poly_eq_lem_14

private lemma CoreArithmeticNs378.pow {Ψ : L[X]} {r : RatFunc L} (hr : CoreArithmeticNs378 Ψ r) (m : ℕ) :
    CoreArithmeticNs378 Ψ (r ^ m) := by
  induction m with
  | zero => simpa using core_arithmetic_eq_lem_9862 Ψ 1
  | succ m ih => rw [pow_succ]; exact ih.mul hr

private lemma core_arithmetic_eq_lem_6718 (Ψ : L[X]) (c : L) : CoreArithmeticNs378 Ψ (RatFunc.C c) := by
  rw [← RatFunc.algebraMap_C]
  exact core_arithmetic_eq_lem_9862 Ψ _

private lemma core_arithmetic_eq_lem_2386 (Ψ : L[X]) : CoreArithmeticNs378 Ψ (RatFunc.X : RatFunc L) := by
  rw [← RatFunc.algebraMap_X]
  exact core_arithmetic_eq_lem_9862 Ψ _

private lemma core_arithmetic_prop_lem_1094 {Ψ R : L[X]} {e : L} (h : Ψ = (X - C e) * R) :
    CoreArithmeticNs378 Ψ (RatFunc.X - RatFunc.C e)⁻¹ := by
  refine ⟨1, R, ?_⟩
  have coeff_ne_zero_of_val_lem : (RatFunc.X - RatFunc.C e : RatFunc L) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr (X_sub_C_ne_zero e)
  rw [pow_one, h, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← mul_assoc,
    inv_mul_cancel₀ coeff_ne_zero_of_val_lem, one_mul]

private lemma sum_mem_lem_1094 {Ψ : L[X]} (s : Finset ℕ) (f : ℕ → RatFunc L)
    (h : ∀ k ∈ s, CoreArithmeticNs378 Ψ (f k)) : CoreArithmeticNs378 Ψ (∑ k ∈ s, f k) :=
  Finset.sum_induction f (CoreArithmeticNs378 Ψ) (fun _ _ ha hb => ha.add hb)
    (by simpa using core_arithmetic_eq_lem_9862 Ψ 0) h

private lemma CoreArithmeticNs378.core_arithmetic_eq_lem_216 {Ψ : L[X]} {r s : RatFunc L} (hr : CoreArithmeticNs378 Ψ r) (h : r = s) :
    CoreArithmeticNs378 Ψ s :=
  h ▸ hr

private lemma core_arithmetic_prop_lem_3320 (Ψ : L[X]) (m : ℕ) [m.AtLeastTwo] :
    CoreArithmeticNs378 Ψ (OfNat.ofNat m : RatFunc L) :=
  (core_arithmetic_eq_lem_9862 Ψ (OfNat.ofNat m : L[X])).core_arithmetic_eq_lem_216 (map_ofNat _ m)

private lemma prod_mem_lem_280 (A B : L) (p : ℕ) (x : ℕ → L) :
    CoreArithmeticNs378 (∏ k ∈ Finset.Ico 1 p, (X - C (x k))) (IsCoreArithmeticIffPred22 A B p x) := by
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  have hinv : ∀ k ∈ Finset.Ico 1 p, CoreArithmeticNs378 Ψ (RatFunc.X - RatFunc.C (x k))⁻¹ := by
    intro k hk
    exact core_arithmetic_prop_lem_1094 (R := ∏ i ∈ (Finset.Ico 1 p).erase k, (X - C (x i)))
      (Finset.mul_prod_erase _ (fun i => X - C (x i)) hk).symm
  have log_height_le_lem_26 : ∀ k ∈ Finset.Ico 1 p, ∀ (c : RatFunc L) (m : ℕ), CoreArithmeticNs378 Ψ c →
      CoreArithmeticNs378 Ψ (c / (RatFunc.X - RatFunc.C (x k)) ^ m) := by
    intro k hk c m hc
    rw [div_eq_mul_inv, ← inv_pow]
    exact hc.mul ((hinv k hk).pow m)
  have hI : CoreArithmeticNs378 Ψ (sumDef_472 A B p x) := by
    unfold sumDef_472
    refine (core_arithmetic_eq_lem_2386 Ψ).add (sum_mem_lem_1094 _ _ fun k hk => ?_)
    exact ((log_height_le_lem_26 k hk _ 1 (core_arithmetic_eq_lem_6718 Ψ _)).core_arithmetic_eq_lem_216 (by rw [pow_one])).add
      (log_height_le_lem_26 k hk _ 2 ((core_arithmetic_prop_lem_3320 Ψ 2).mul (core_arithmetic_eq_lem_6718 Ψ _)))
  have hI' : CoreArithmeticNs378 Ψ (polyDerivDef_4 (sumDef_472 A B p x)) := by
    rw [sum_mem_lem_1050]
    refine (core_arithmetic_eq_lem_9862 Ψ 1 |>.core_arithmetic_eq_lem_216 (by simp)).add (sum_mem_lem_1094 _ _ fun k hk => ?_)
    exact (log_height_le_lem_26 k hk _ 2 (core_arithmetic_eq_lem_6718 Ψ _).mvpoly_poly_eq_lem_14).core_arithmetic_prop_lem_12
      (log_height_le_lem_26 k hk _ 3 ((core_arithmetic_prop_lem_3320 Ψ 4).mul (core_arithmetic_eq_lem_6718 Ψ _)))
  have hf : CoreArithmeticNs378 Ψ (abelianHeightsDef_666 A B) := by
    unfold abelianHeightsDef_666
    exact (((core_arithmetic_eq_lem_2386 Ψ).pow 3).add ((core_arithmetic_eq_lem_6718 Ψ A).mul (core_arithmetic_eq_lem_2386 Ψ))).add (core_arithmetic_eq_lem_6718 Ψ B)
  unfold IsCoreArithmeticIffPred22
  exact (hf.mul (hI'.pow 2)).core_arithmetic_prop_lem_12 ((((hI.pow 3).add ((core_arithmetic_eq_lem_6718 Ψ _).mul hI))).add
    (core_arithmetic_eq_lem_6718 Ψ _))

theorem core_arithmetic_eq_zero_of_deg_lem_2 (A B : L) (p : ℕ) (x : ℕ → L)
    (h_step_hyp_59630 : ∀ k ∈ Finset.Ico 1 p, (IsCoreArithmeticIffPred22 A B p x).denom.eval (x k) ≠ 0)
    (IsPolyCoeffNatDegLePred6 : (IsCoreArithmeticIffPred22 A B p x).num.degree < (IsCoreArithmeticIffPred22 A B p x).denom.degree) :
    IsCoreArithmeticIffPred22 A B p x = 0 := by
  set D := IsCoreArithmeticIffPred22 A B p x with hD
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  obtain ⟨n, q, hq⟩ := prod_mem_lem_280 A B p x
  have h_eq_hyp_3550 : Ψ ^ n ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => X_sub_C_ne_zero (x k))
  have h_step_hyp_40788 : algebraMap L[X] (RatFunc L) (Ψ ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr h_eq_hyp_3550
  have hdvd : D.denom ∣ Ψ ^ n :=
    (RatFunc.denom_dvd h_eq_hyp_3550).mpr ⟨q, (eq_div_iff h_step_hyp_40788).mpr hq⟩
  have hcop : IsCoprime D.denom (Ψ ^ n) := by
    refine IsCoprime.pow_right (IsCoprime.prod_right fun k hk => ?_)
    refine ((Polynomial.irreducible_X_sub_C (x k)).coprime_iff_not_dvd.mpr ?_).symm
    rw [Polynomial.dvd_iff_isRoot]
    exact h_step_hyp_59630 k hk
  have hunit : IsUnit D.denom := hcop.isUnit_of_dvd' dvd_rfl hdvd
  have h1 : D.denom = 1 := (RatFunc.monic_denom D).isUnit_iff.mp hunit
  rw [h1, Polynomial.degree_one] at IsPolyCoeffNatDegLePred6
  have hnum : D.num = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact absurd (Polynomial.zero_le_degree_iff.mpr coeff_ne_zero_of_val_lem) (not_le.mpr IsPolyCoeffNatDegLePred6)
  exact RatFunc.num_eq_zero_iff.mp hnum

end Corollaries
