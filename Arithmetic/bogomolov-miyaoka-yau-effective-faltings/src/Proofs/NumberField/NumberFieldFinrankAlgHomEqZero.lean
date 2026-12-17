import Proofs.NumberField.NumberFieldSubmoduleIdeal
import Proofs.NumberField.NumberFieldMatrixFinrankEq10

namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

section
variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem aux_eq_zero_lem_2015 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (aux_sym_6094 : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) : A.matrixEnnrealNnrealDef_2 p (matrixDef_164 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := aux_lem_2499 E S p hx hy0
  rw [← hy, finrank_ennreal_lem_2 E S p hm, padicValInt.eq_zero_of_not_dvd aux_sym_6094] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem aux_lem_26155 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.matrixEnnrealNnrealDef_2 p (matrixDef_164 ω ι (x ^ k)) (E.st.e ι S) = k * A.matrixEnnrealNnrealDef_2 p (matrixDef_164 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := finrank_ennreal_lem_2 E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, aux_lem_2499 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem aux_lem_17686 : auxDef_11319 := by
  intro char aux_sym_4681 A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι a) (E.st.e ι S) = _
  have hw : A.AuxNs457 (E.st.e ι S) := (aux_sym_4681 A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have h_step_40409 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, h_step_20545, hβ⟩ := ne_zero_of_prime_lem (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have h_step_45916 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := aux_eq_zero_lem_2015 E S ℓ h_step_45916 hm h_step_20545 hβ
  have h_step_5829 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have h_step_48535 : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.matrixEnnrealNnrealDef_2 p (matrixDef_164 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine aux_eq_zero_lem_2015 E S p hα0 h_step_5829 ?_ h_step_48535
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have h_step_25345 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := h_step_48535
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank,
      pow_mul]
  have h_step_44637 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 h_step_25345
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 h_step_44637
  have h_step_1659 : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have h_step_25223 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have h_step_34304 : aux_sym_4393 α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [aux_sym_4393, aux_sym_17, h_step_25223, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)), Real.log_pow]
  have hτ := finrank_eq_lem_42 E S char hw hα0
  rw [aux_sym_279.aux_sym_358, tsum_eq_single ℓ (fun p hp => by rw [aux_sym_279.eq_of_matrix_lem_838, tα p hp, ENNReal.toReal_zero, mul_zero]),
    aux_sym_279.eq_of_matrix_lem_838, h_step_34304] at hτ
  have hα' : (A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι α) (E.st.e ι S)).toReal = j * aux_sym_3844.aux_sym_6360 S := by
    field_simp at hτ
    nlinarith [hτ]
  have aux_sym_5406 := aux_lem_26155 E S ℓ ha h
  rw [hab, aux_lem_2499 E S ℓ hα0 h_step_45916, tβ, add_zero] at aux_sym_5406
  have h_step_38824 : (h : ℝ) * (A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι a) (E.st.e ι S)).toReal = j * aux_sym_3844.aux_sym_6360 S := by
    rw [← hα', aux_sym_5406, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h_step_11470 : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank]
    exact h_step_20545 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have h_step_2520 : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have aux_sym_6589 : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 h_step_45916), h_step_1659,
      padicValInt.eq_zero_of_not_dvd h_step_11470, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * aux_sym_3844.aux_sym_6360 S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast aux_sym_6589
    apply mul_left_cancel₀ hh'.ne'
    rw [h_step_38824, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (aux_ne_lem_130 E S hw ℓ a)]

end aux_sym_5167.aux_sym_10058
