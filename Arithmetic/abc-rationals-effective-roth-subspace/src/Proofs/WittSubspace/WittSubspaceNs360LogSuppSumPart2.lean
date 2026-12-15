import Proofs.CoreArithmetic.MatrixLinearNs12NormIff

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs430.MatrixLinearNs12.WittSubspaceNs360

private lemma log_supp_sum_eq_zero_lem {m p : ℕ} (h : p ∉ m.primeFactors) :
    m.factorization p = 0 :=
  Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])

private lemma log_sum_mem_lem_24 {m : ℕ} {S : Finset ℕ} (hS : m.primeFactors ⊆ S) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact (Finset.sum_subset hS fun p _ hp => by simp [log_supp_sum_eq_zero_lem hp]).symm

private lemma log_eq_of_prime_lem_2 (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    Real.log (padicNormAbsPrimeDef (some q) x) =
      ((x.den.factorization q : ℝ) - (x.num.natAbs.factorization q : ℝ)) * Real.log (q : ℕ) := by
  have hq : (q : ℕ).Prime := q.2
  simp only [padicNormAbsPrimeDef, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero hx, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
    padicValRat_def, Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  simp only [padicValInt]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

end ExplicitBounds.WittSubspaceNs430.MatrixLinearNs12.WittSubspaceNs360

namespace ExplicitBounds.WittSubspaceNs430.MatrixLinearNs12
open WittSubspaceNs360

theorem prime_abs_eq_lem : WittSubspaceNs188 := by
  refine ⟨fun w x => ?_, fun q => ?_, fun x hx => ?_⟩
  · cases w with
    | none => simp [norm_iff_lem, padicNormAbsPrimeDef]
    | some q => simp [norm_iff_lem, padicNormAbsPrimeDef]
  · haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    intro a b
    simp only [norm_iff_lem, Option.elim, Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean
  · set n := x.num.natAbs with h_step_hyp_57984
    set d := x.den with h_abs_hyp_130
    have hn : n ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx)
    have hd : d ≠ 0 := x.den_nz
    have hnd : n * d ≠ 0 := mul_ne_zero hn hd
    set S := (n * d).primeFactors with h_step_hyp_29150
    set T : Finset Nat.Primes := S.subtype Nat.Prime with h_step_hyp_58650
    have hnS : n.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right n d) hnd
    have h_step_hyp_20084 : d.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left d n) hnd
    set g : ℕ → ℝ := fun p => ((d.factorization p : ℝ) - (n.factorization p : ℝ)) * Real.log
        p with h_step_hyp_44526
    have hsome : ∀ q : Nat.Primes, Real.log (padicNormAbsPrimeDef (some q) x) = g q := fun q => log_eq_of_prime_lem_2 q hx
    have h_eq_hyp_6764 : Real.log (padicNormAbsPrimeDef none x) = Real.log n - Real.log d := by
      have hcast : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := Rat.cast_def x
      have hnum : (x.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hx)
      have hden : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
      have habs : (n : ℝ) = |(x.num : ℝ)| := by
        rw [h_step_hyp_57984, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      simp only [padicNormAbsPrimeDef, Option.elim, Real.log_abs]
      rw [hcast, Real.log_div hnum hden, habs, Real.log_abs]
    have h_step_hyp_43254 : ∀ h : ℕ → ℝ, ∑ q ∈ T, h q = ∑ p ∈ S, h p := fun h => by
      rw [h_step_hyp_58650]
      exact Finset.sum_subtype_of_mem h fun p hp => Nat.prime_of_mem_primeFactors hp
    have witt_subspace_eq_zero_lem_174 : ∀ p ∉ S, g p = 0 := fun p hp => by
      simp [h_step_hyp_44526, log_supp_sum_eq_zero_lem (fun h => hp (hnS h)),
        log_supp_sum_eq_zero_lem (fun h => hp (h_step_hyp_20084 h))]
    have hsupp : (Function.support fun w => Real.log (padicNormAbsPrimeDef w x)) ⊆ ↑(Finset.insertNone T) := by
      intro w hw
      cases w with
      | none => simp
      | some q =>
        rw [Finset.mem_coe, Finset.some_mem_insertNone, h_step_hyp_58650]
        exact Finset.mem_subtype.mpr (by_contra fun h => hw ((hsome q).trans (witt_subspace_eq_zero_lem_174 q h)))
    have h_log_supp_subset_hyp : (Function.support fun w => |Real.log (padicNormAbsPrimeDef w x)|) ⊆ ↑(Finset.insertNone T) :=
        fun w hw =>
      hsupp (by simpa [Function.mem_support] using hw)
    refine ⟨(Finset.insertNone T).finite_toSet.subset hsupp, ?_, ?_⟩
    · rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_insertNone, h_eq_hyp_6764]
      simp_rw [hsome]
      rw [h_step_hyp_43254 g, h_step_hyp_44526]
      simp only [sub_mul, Finset.sum_sub_distrib, log_sum_mem_lem_24 hnS,
          log_sum_mem_lem_24 h_step_hyp_20084]
      ring
    · rw [finsum_eq_sum_of_support_subset _ h_log_supp_subset_hyp, Finset.sum_insertNone, h_eq_hyp_6764]
      simp_rw [hsome]
      rw [h_step_hyp_43254 fun p => |g p|]
      have hbound : ∑ p ∈ S, |g p| ≤ Real.log d + Real.log n := by
        rw [← log_sum_mem_lem_24 h_step_hyp_20084, ← log_sum_mem_lem_24 hnS,
            ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        have hL : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        have ha : (0 : ℝ) ≤ d.factorization p := Nat.cast_nonneg _
        have hb : (0 : ℝ) ≤ n.factorization p := Nat.cast_nonneg _
        rw [h_step_hyp_44526, abs_mul, abs_of_nonneg hL, ← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) hL
      have h_eq_hyp_7622 : AbcStatement.ht x = Real.log (max (n : ℝ) (d : ℝ)) := by
        rw [h_step_hyp_57984, h_abs_hyp_130, AbcStatement.ht, Module.finrank_self, Nat.cast_one, div_one,
          Rat.logHeight₁_eq_log_max, Nat.cast_max]
      have hn1 : Real.log n ≤ AbcStatement.ht x := by
        rw [h_eq_hyp_7622]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) (le_max_left _ _)
      have core_arithmetic_eq_lem_3242 : Real.log d ≤ AbcStatement.ht x := by
        rw [h_eq_hyp_7622]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)) (le_max_right _ _)
      rcases abs_cases (Real.log n - Real.log d) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end ExplicitBounds.WittSubspaceNs430.MatrixLinearNs12
