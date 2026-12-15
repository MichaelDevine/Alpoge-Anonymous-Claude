import Proofs.MatrixLinear.AllDegreesFormMatrixLinearIdeal
import Proofs.WittSubspace.AllDegreesFormWittSubspaceNePart2

namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

section
variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem witt_subspace_eq_zero_of_prime_lem_4 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (matrix_linear_eq_lem_7668 : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) : A.matrixMatrixPrimeDef p (matrixDef_444 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := witt_subspace_eq_of_prime_lem_10 E S p hx hy0
  rw [← hy, padic_val_finrank_eq_of_prime_lem E S p hm, padicValInt.eq_zero_of_not_dvd matrix_linear_eq_lem_7668] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem witt_subspace_eq_of_prime_lem_106 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.matrixMatrixPrimeDef p (matrixDef_444 ω ι (x ^ k)) (E.st.e ι S) = k * A.matrixMatrixPrimeDef p (matrixDef_444 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := padic_val_finrank_eq_of_prime_lem E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, witt_subspace_eq_of_prime_lem_10 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem witt_subspace_eq_lem_1892 : IsWittSubspaceEqPred1268 := by
  intro char IsCombinatoricsGraphIffPred16 A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι a) (E.st.e ι S) = _
  have hw : A.ConvexMeasureNs104 (E.st.e ι S) := (IsCombinatoricsGraphIffPred16 A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have h_log_lt_hyp_50 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, h_mem_hyp_1648, hβ⟩ := matrix_linear_exists_of_prime_lem_2 (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have h_ne_zero_hyp_1696 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := witt_subspace_eq_zero_of_prime_lem_4 E S ℓ h_ne_zero_hyp_1696 hm h_mem_hyp_1648 hβ
  have h_ne_zero_hyp_190 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have h_dvd_hyp_226 : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.matrixMatrixPrimeDef p (matrixDef_444 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine witt_subspace_eq_zero_of_prime_lem_4 E S p hα0 h_ne_zero_hyp_190 ?_ h_dvd_hyp_226
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have h_dvd_hyp_122 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := h_dvd_hyp_226
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank,
      pow_mul]
  have h_finrank_dvd_hyp : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 h_dvd_hyp_122
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 h_finrank_dvd_hyp
  have h_padic_val_hyp : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have h_abs_hyp_72 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have h_step_hyp_38832 : logNorm α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [logNorm, artinGaloisDef, h_abs_hyp_72, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)), Real.log_pow]
  have hτ := finrank_eq_lem_166 E S char hw hα0
  rw [MatrixLinearNs110.tau_2, tsum_eq_single ℓ (fun p hp => by rw [MatrixLinearNs110.matrix_ne_lem_22, tα p hp, ENNReal.toReal_zero, mul_zero]),
    MatrixLinearNs110.matrix_ne_lem_22, h_step_hyp_38832] at hτ
  have hα' : (A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι α) (E.st.e ι S)).toReal = j * ConvexMeasureNs826.matrixLinearDef_900 S := by
    field_simp at hτ
    nlinarith [hτ]
  have deriv_coeff_nat_deg_le_lem_6 := witt_subspace_eq_of_prime_lem_106 E S ℓ ha h
  rw [hab, witt_subspace_eq_of_prime_lem_10 E S ℓ hα0 h_ne_zero_hyp_1696, tβ, add_zero] at deriv_coeff_nat_deg_le_lem_6
  have h_eq_hyp_6764 : (h : ℝ) * (A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι a) (E.st.e ι S)).toReal = j * ConvexMeasureNs826.matrixLinearDef_900 S := by
    rw [← hα', deriv_coeff_nat_deg_le_lem_6, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h_not_hyp_44 : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank]
    exact h_mem_hyp_1648 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have h_ne_zero_hyp_90 : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have core_arithmetic_eq_lem_15176 : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 h_ne_zero_hyp_1696), h_padic_val_hyp,
      padicValInt.eq_zero_of_not_dvd h_not_hyp_44, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * ConvexMeasureNs826.matrixLinearDef_900 S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast core_arithmetic_eq_lem_15176
    apply mul_left_cancel₀ hh'.ne'
    rw [h_eq_hyp_6764, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (witt_subspace_ne_of_prime_lem_4 E S hw ℓ a)]

end Arithmetic2.AllDegreesForm
