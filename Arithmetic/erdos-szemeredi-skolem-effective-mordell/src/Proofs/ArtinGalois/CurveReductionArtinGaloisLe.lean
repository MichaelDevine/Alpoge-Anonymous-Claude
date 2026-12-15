module
public import Proofs.ArtinGalois.CurveReductionArtinGalois962
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart16

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [CoreArithmeticNs2252 k L] {z t : L}

theorem artin_galois_le_lem_2110 (hz : IsDerivCoeffExistsPred2 k z) {P : CoreArithmeticNs226 k L} {f : L} (hf : P.1 f ≤ 1) :
    P.1 (matrixLinearDef_196 k z f) ≤ WithZero.exp (submoduleSuppDef k z P) := by
  rw [artin_galois_eq_lem_5720 hz (artin_galois_exists_lem_894 P) f, map_mul, artin_galois_eq_lem_2132 hz P]
  exact mul_le_of_le_one_right' (artin_galois_le_lem_686 P hf)

private theorem mvpoly_poly_exists_of_ideal_prime_lem_4 (hz : IsDerivCoeffExistsPred2 k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ matrixDef_200 (submoduleSuppDef k z)) {P : CoreArithmeticNs226 k L} (hP : P.1 t ≤ 1) :
    ∃ a ∈ artinGaloisDef_962 k t, P.1 a = 1 ∧ ∃ c ∈ artinGaloisDef_962 k t, ∃ b ∈ artinGaloisDef_962 k t,
      a * h = c * matrixLinearDef_196 k z b := by
  classical
  rcases eq_or_ne h 0 with rfl | h0
  · exact ⟨1, one_mem _, map_one _, 0, zero_mem _, 0, zero_mem _, by simp⟩
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  obtain ⟨m₀, hm₀⟩ := artin_galois_exists_lem_156 ht hP
  obtain ⟨b, hbL, -, hb1, -⟩ := hm₀ m₀ le_rfl ∅
  have h_mvpoly_poly_mem_hyp_4 : b ∈ artinGaloisDef_962 k t := ((artin_galois_iff_lem_774 t0 m₀).1 hbL).1
  obtain ⟨h_step_hyp_47146, -⟩ := artin_galois_ne_zero_lem_504 hz hb1
  have hdb := (artin_galois_ne_zero_lem_504 hz hb1).2
  obtain ⟨w, h_step_hyp_18508⟩ : ∃ w, w * matrixLinearDef_196 k z b = h := ⟨_, div_mul_cancel₀ h h_step_hyp_47146⟩
  have polynomial_rings_lt_lem_158 : w ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← h_step_hyp_18508, zero_mul])
  have hwP : 0 ≤ P.nat_deg_exists_lem w := by
    have h1 := (artin_galois_iff_lem_798 h0).1 hh P
    rw [← h_step_hyp_18508, P.artin_galois_ne_zero_lem_4 polynomial_rings_lt_lem_158 h_step_hyp_47146, hdb] at h1
    omega
  have hH : 0 < ((val_iff_lem_160 k t)⁻).degree := deg_lt_lem_38 ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (genus k L : ℤ) + ((val_iff_lem_160 k w)⁻).degree ≤ m :=
    ⟨2 * genus k L + ((val_iff_lem_160 k w)⁻).degree.toNat, by
      have := Int.self_le_toNat ((val_iff_lem_160 k w)⁻).degree
      push_cast
      linarith⟩
  have IsPolyCoeffNatDegLePred6 : 2 * (genus k L : ℤ) ≤ (m • (val_iff_lem_160 k t)⁻ - (val_iff_lem_160 k w)⁻).degree := by
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    have h1 : (m : ℤ) * 1 ≤ m * ((val_iff_lem_160 k t)⁻).degree :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg m)
    linarith
  obtain ⟨a, h_lt_hyp_154, a0, h_supp_mem_hyp_66⟩ := artin_galois_exists_of_deg_lem_2 IsPolyCoeffNatDegLePred6 {P}
  have h_eq_hyp_1648 := h_supp_mem_hyp_66 P (Finset.mem_singleton_self P)
  have h_step_hyp_12922 : (val_iff_lem_160 k w)⁻ P = 0 := by rw [artin_galois_eq_lem_10426, max_eq_right (by omega)]
  rw [Finsupp.sub_apply, Finsupp.smul_apply, artin_galois_iff_lem_302.2 hP, h_step_hyp_12922, smul_zero,
    sub_zero, neg_zero] at h_eq_hyp_1648
  have h_mem_hyp_1508 : a ∈ matrixDef_200 (m • (val_iff_lem_160 k t)⁻) := artin_galois_le_lem_3462 (sub_le_self _ (negPart_nonneg _)) h_lt_hyp_154
  have h_mem_hyp_1170 : a * w ∈ matrixDef_200 (m • (val_iff_lem_160 k t)⁻) := by
    refine (artin_galois_iff_lem_798 (mul_ne_zero a0 polynomial_rings_lt_lem_158)).2 fun Q => ?_
    have h1 := (artin_galois_iff_lem_798 a0).1 h_lt_hyp_154 Q
    rw [Finsupp.sub_apply, artin_galois_eq_lem_10426] at h1
    rw [Q.artin_galois_ne_zero_lem_4 a0 polynomial_rings_lt_lem_158]
    have h2 := le_max_left (-Q.nat_deg_exists_lem w) 0
    omega
  refine ⟨a, ((artin_galois_iff_lem_774 t0 m).1 h_mem_hyp_1508).1, by rw [P.sum_eq_zero_lem_206 a0, h_eq_hyp_1648, neg_zero,
                            WithZero.exp_zero], a * w, ((artin_galois_iff_lem_774 t0 m).1 h_mem_hyp_1170).1, b, h_mvpoly_poly_mem_hyp_4, ?_⟩
  rw [mul_assoc, h_step_hyp_18508]
theorem sum_exists_lem_146 (hz : IsDerivCoeffExistsPred2 k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ matrixDef_200 (submoduleSuppDef k z)) : ∃ (n : ℕ) (a b : Fin n → L), (∀ i, a i ∈ artinGaloisDef_962 k t) ∧
      (∀ i, b i ∈ artinGaloisDef_962 k t) ∧ h = ∑ i, a i * matrixLinearDef_196 k z (b i) := by
  classical
  let A := artinGaloisDef_962 k t
  let N : Submodule A L := Submodule.span A (matrixLinearDef_196 k z '' (A : Set L))
  let I : Ideal A := N.comap (LinearMap.toSpanSingleton A L h)
  have key (P : CoreArithmeticNs226 k L) (hP : P.1 t ≤ 1) : ∃ a ∈ I, P.1 (a : L) = 1 := by
    obtain ⟨a, ha, polynomial_rings_lt_lem_106, c, hc, b, hb, e⟩ := mvpoly_poly_exists_of_ideal_prime_lem_4 hz ht hh hP
    refine ⟨⟨a, ha⟩, ?_, polynomial_rings_lt_lem_106⟩
    change (⟨a, ha⟩ : A) • h ∈ N
    have e' : (⟨a, ha⟩ : A) • h = (⟨c, hc⟩ : A) • matrixLinearDef_196 k z b := e
    rw [e']
    exact N.smul_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  have htA : t ∈ A := fun _ hP => hP
  have hI : I = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨P₀, hP₀⟩ := prime_spectrum_ideal_prop_lem ht (0 : k)
    obtain ⟨a₀, ha₀, h_le_hyp_8520⟩ := key P₀ (by simpa using hP₀.le)
    have hbot : I ≠ ⊥ := fun e => by
      rw [e, Submodule.mem_bot] at ha₀
      rw [ha₀] at h_le_hyp_8520
      simp at h_le_hyp_8520
    obtain ⟨P, h_step_hyp_15192, h_mem_hyp_3946⟩ := artin_galois_le_of_ideal_lem_6 A I hbot coeff_ne_zero_of_val_lem
    obtain ⟨a, ha, polynomial_rings_lt_lem_106⟩ := key P (h_step_hyp_15192 t htA)
    exact (h_mem_hyp_3946 a ha).ne polynomial_rings_lt_lem_106
  have h1 : h ∈ N := by
    have h2 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using h2
  obtain ⟨n, f, g, e⟩ := Submodule.mem_span_set'.1 h1
  choose b hb hbg using fun i => (g i).2
  refine ⟨n, fun i => f i, b, fun i => (f i).2, hb, ?_⟩
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbg i]
  rfl

end Arithmetic2.CurveReduction
