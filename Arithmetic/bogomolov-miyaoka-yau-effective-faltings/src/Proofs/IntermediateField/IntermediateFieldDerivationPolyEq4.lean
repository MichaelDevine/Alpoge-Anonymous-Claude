import Proofs.IntermediateField.IntermediateFieldPolyTraceEq10

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs6452
open aux_sym_6463.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L] {m : ℕ}

omit [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] in
theorem eq_of_derivation_poly_lem (c : AuxStruct121 K L m) (d : Derivation K L L) (H : K[X][Y]) :
    ∃ α ∈ c.ring ⊤, d (c.val H) = α * d c.φ + c.val (derivative H) * d c.z := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨α, hα, e⟩ := hp
    obtain ⟨β, hβ, e'⟩ := hq
    refine ⟨α + β, add_mem hα hβ, ?_⟩
    simp only [AuxStruct121.val, map_add] at e e' ⊢
    rw [e, e']
    ring
  | monomial n a =>
    have aux_sym_6589 : ∀ (k : ℕ) (b : K[X]), c.val (monomial k b) = aeval c.φ b * c.z ^ k := fun k b => by
      simp [aux_lem_611]
    refine ⟨aeval c.φ (derivative a) * c.z ^ n, mul_mem (aeval_mem_lem_26 (by simp) fun _ => trivial)
      (pow_mem (aux_sym_6336 (by simp)) _), ?_⟩
    rw [derivative_monomial, aux_sym_6589, aux_sym_6589, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] in
theorem mem_of_derivation_lem_58 (c : AuxStruct121 K L m) (d : Derivation K L L) (hφ : d c.φ ≠ 0) (hG : c.val c.G = 0)
    (h_step_41509 : c.val (derivative c.G) ≠ 0) (h_step_7652 : (c.val (derivative c.G))⁻¹ ∈ c.ring ⊤) :
    ∀ y ∈ c.ring ⊤, d y / d c.φ ∈ c.ring ⊤ := by
  have hz : d c.z / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := eq_of_derivation_poly_lem c d c.G
    rw [hG, map_zero] at e
    have : d c.z / d c.φ = -(α * (c.val (derivative c.G))⁻¹) := by
      field_simp
      linear_combination -e
    rw [this]
    exact neg_mem (mul_mem hα h_step_7652)
  have aux_sym_6589 : d (c.val c.h) / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := eq_of_derivation_poly_lem c d c.h
    rw [e, add_div, mul_div_cancel_right₀ _ hφ, mul_div_assoc]
    exact add_mem hα (mul_mem (aux_mem_lem_1421 c fun _ _ => trivial) hz)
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
      exact mul_mem (neg_mem (pow_mem (aux_sym_6336 (by simp)) _)) aux_sym_6589
  | zero => rw [map_zero, zero_div]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero, zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, add_div]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg, neg_div]; exact neg_mem hx
  | mul x y aux_sym_4537 my hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc]
    exact add_mem (mul_mem aux_sym_4537 hy) (mul_mem my hx)

theorem aux_lem_22089 (h : AuxStruct49) {f : L} (hf : Transcendental K f) (P : aux_sym_360 K L) (hP : P.1 f ≤ 1) :
    ∃ w ∈ aux_sym_2147 (⊤ : Subring K) f, P.aux_sym_61 w = 1 := by
  classical
  have aux_sym_1305 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨R, hR⟩ := aux_lem_5192 (k := K) (t := f⁻¹) (fun e => hf (IsAlgebraic.inv_iff.1 e)) 0
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 aux_sym_1305))] at hR
  have aux_sym_8036 : ∀ Q : aux_sym_360 K L, Q.1 f ≤ 1 → Q ≠ R := fun Q hQ e => hR.not_ge (e ▸ hQ)
  let D : ℤ → aux_sym_4569 K L := fun n => Finsupp.single R (2 * (aux_sym_2928 K L : ℤ) + 2) + Finsupp.single P (-n)
  have aux_sym_8921 : ∀ n, (D n).degree = 2 * (aux_sym_2928 K L : ℤ) + 2 - n := fun n => by
    simp only [D, map_add, Finsupp.degree_single]
    ring
  have hP' : ∀ n, D n P = -n := fun n => by simp [D, (aux_sym_8036 P hP).symm]
  have hQ' : ∀ n Q, Q ≠ P → D n Q = D 1 Q := fun n Q hQ => by simp [D, Finsupp.single_apply, hQ.symm]
  have h_step_17208 : ∀ Q, Q ≠ R → D 1 Q ≤ 0 := fun Q hQ => by
    simp only [D, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hQ.symm]
    split_ifs <;> simp
  have h1 := (h.aux_sym_5969 K L).1 (D 1) (by rw [aux_sym_8921]; omega)
  have h2 := (h.aux_sym_5969 K L).1 (D 2) (by rw [aux_sym_8921]; omega)
  rw [aux_sym_8921] at h1 h2
  have hle : aux_sym_2217 (D 2) ≤ aux_sym_2217 (D 1) := aux_le_lem_9854 fun Q => by
    by_cases e : Q = P
    · rw [e, hP', hP']; norm_num
    · rw [hQ' 2 Q e]
  have hlt : aux_sym_2217 (D 2) < aux_sym_2217 (D 1) := lt_of_le_of_ne hle fun e => by
    have : aux_sym_284 (D 2) = aux_sym_284 (D 1) := by rw [aux_sym_284, aux_sym_284, e]
    omega
  obtain ⟨w, hw, hw'⟩ := SetLike.exists_of_lt hlt
  have aux_sym_6643 : w ≠ 0 := fun e => hw' (e ▸ zero_mem _)
  rw [aux_iff_lem_1910 aux_sym_6643] at hw hw'
  refine ⟨w, ((h.closure K L ⊤ (fun _ => trivial) f hf).2.2.2.1 w).2 fun Q hQ => ?_, ?_⟩
  · have := hw Q
    have := h_step_17208 Q (aux_sym_8036 Q hQ)
    exact (Q.aux_lem_29087 w).1 (by omega)
  · have a := hw P
    rw [hP'] at a
    by_contra c
    refine hw' fun Q => ?_
    by_cases e : Q = P
    · rw [e, hP']; omega
    · rw [hQ' 2 Q e]; exact hw Q

end aux_sym_5167.AuxNs99.AuxNs6452
