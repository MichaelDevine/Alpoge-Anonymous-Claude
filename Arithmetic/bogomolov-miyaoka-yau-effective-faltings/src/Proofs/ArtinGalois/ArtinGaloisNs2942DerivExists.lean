import Proofs.ArtinGalois.ArtinGaloisNs2942ArtinGaloisMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2942
open ArtinGaloisNs1868.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] {m : ℕ}

omit [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] in
theorem deriv_exists_lem (c : ComplexAnalyticNs64 K L m) (d : Derivation K L L) (H : K[X][Y]) :
    ∃ α ∈ c.ring ⊤, d (c.val H) = α * d c.φ + c.val (derivative H) * d c.z := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨α, hα, e⟩ := hp
    obtain ⟨β, hβ, e'⟩ := hq
    refine ⟨α + β, add_mem hα hβ, ?_⟩
    simp only [ComplexAnalyticNs64.val, map_add] at e e' ⊢
    rw [e, e']
    ring
  | monomial n a =>
    have core_arithmetic_eq_lem_15176 : ∀ (k : ℕ) (b : K[X]), c.val (monomial k b) = aeval c.φ b * c.z ^ k := fun k b => by
      simp [matrix_linear_eq_lem_226]
    refine ⟨aeval c.φ (derivative a) * c.z ^ n, mul_mem (artin_galois_mem_of_mvpoly_poly_lem_112 (by simp) fun _ => trivial)
      (pow_mem (witt_subspace_mem_lem_370 (by simp)) _), ?_⟩
    rw [derivative_monomial, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] in
theorem artin_galois_mem_of_deriv_lem_4 (c : ComplexAnalyticNs64 K L m) (d : Derivation K L L) (hφ : d c.φ ≠ 0) (hG : c.val c.G = 0)
    (h_ne_zero_hyp_1506 : c.val (derivative c.G) ≠ 0) (h_step_hyp_8710 : (c.val (derivative c.G))⁻¹ ∈ c.ring ⊤) :
    ∀ y ∈ c.ring ⊤, d y / d c.φ ∈ c.ring ⊤ := by
  have hz : d c.z / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := deriv_exists_lem c d c.G
    rw [hG, map_zero] at e
    have : d c.z / d c.φ = -(α * (c.val (derivative c.G))⁻¹) := by
      field_simp
      linear_combination -e
    rw [this]
    exact neg_mem (mul_mem hα h_step_hyp_8710)
  have core_arithmetic_eq_lem_15176 : d (c.val c.h) / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := deriv_exists_lem c d c.h
    rw [e, add_div, mul_div_cancel_right₀ _ hφ, mul_div_assoc]
    exact add_mem hα (mul_mem (artin_galois_mem_lem_720 c fun _ _ => trivial) hz)
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, -, rfl⟩ | rfl | rfl | rfl
    · rw [Derivation.map_algebraMap, zero_div]
      exact zero_mem _
    · rw [div_self hφ]
      exact one_mem _
    · exact hz
    · rw [Derivation.leibniz_inv, smul_eq_mul, mul_div_assoc]
      exact mul_mem (neg_mem (pow_mem (witt_subspace_mem_lem_370 (by simp)) _)) core_arithmetic_eq_lem_15176
  | zero => rw [map_zero, zero_div]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero, zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, add_div]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg, neg_div]; exact neg_mem hx
  | mul x y IsMatrixLinearLePred76 my hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc]
    exact add_mem (mul_mem IsMatrixLinearLePred76 hy) (mul_mem my hx)

theorem artin_galois_exists_lem_684 (h : CoreArithmeticStruct40) {f : L} (hf : Transcendental K f) (P : CoreArithmeticNs226 K L) (hP : P.1 f ≤ 1) :
    ∃ w ∈ tendsto_eq_lem_112 (⊤ : Subring K) f, P.nat_deg_exists_lem w = 1 := by
  classical
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨R, hR⟩ := prime_spectrum_ideal_prop_lem (k := K) (t := f⁻¹) (fun e => hf (IsAlgebraic.inv_iff.1 e)) 0
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 linear_recurrence_eq_lem_96))] at hR
  have coeff_ne_zero_of_val_lem : ∀ Q : CoreArithmeticNs226 K L, Q.1 f ≤ 1 → Q ≠ R := fun Q hQ e => hR.not_ge (e ▸ hQ)
  let D : ℤ → CoreArithmeticNs1746 K L := fun n => Finsupp.single R (2 * (genus K L : ℤ) + 2) + Finsupp.single P (-n)
  have IsPolyCoeffNatDegLePred6 : ∀ n, (D n).degree = 2 * (genus K L : ℤ) + 2 - n := fun n => by
    simp only [D, map_add, Finsupp.degree_single]
    ring
  have hP' : ∀ n, D n P = -n := fun n => by simp [D, (coeff_ne_zero_of_val_lem P hP).symm]
  have hQ' : ∀ n Q, Q ≠ P → D n Q = D 1 Q := fun n Q hQ => by simp [D, Finsupp.single_apply, hQ.symm]
  have h_ne_zero_hyp_604 : ∀ Q, Q ≠ R → D 1 Q ≤ 0 := fun Q hQ => by
    simp only [D, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hQ.symm]
    split_ifs <;> simp
  have h1 := (h.IsAbsExistsPred204 K L).1 (D 1) (by rw [IsPolyCoeffNatDegLePred6]; omega)
  have h2 := (h.IsAbsExistsPred204 K L).1 (D 2) (by rw [IsPolyCoeffNatDegLePred6]; omega)
  rw [IsPolyCoeffNatDegLePred6] at h1 h2
  have hle : matrixDef_200 (D 2) ≤ matrixDef_200 (D 1) := artin_galois_le_lem_3462 fun Q => by
    by_cases e : Q = P
    · rw [e, hP', hP']; norm_num
    · rw [hQ' 2 Q e]
  have hlt : matrixDef_200 (D 2) < matrixDef_200 (D 1) := lt_of_le_of_ne hle fun e => by
    have : tensorLiouvilleDef_12 (D 2) = tensorLiouvilleDef_12 (D 1) := by rw [tensorLiouvilleDef_12, tensorLiouvilleDef_12, e]
    omega
  obtain ⟨w, hw, hw'⟩ := SetLike.exists_of_lt hlt
  have polynomial_rings_lt_lem_158 : w ≠ 0 := fun e => hw' (e ▸ zero_mem _)
  rw [artin_galois_iff_lem_798 polynomial_rings_lt_lem_158] at hw hw'
  refine ⟨w, ((h.closure K L ⊤ (fun _ => trivial) f hf).2.2.2.1 w).2 fun Q hQ => ?_, ?_⟩
  · have := hw Q
    have := h_ne_zero_hyp_604 Q (coeff_ne_zero_of_val_lem Q hQ)
    exact (Q.val_eq_zero_lem_16 w).1 (by omega)
  · have a := hw P
    rw [hP'] at a
    by_contra c
    refine hw' fun Q => ?_
    by_cases e : Q = P
    · rw [e, hP']; omega
    · rw [hQ' 2 Q e]; exact hw Q

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2942
