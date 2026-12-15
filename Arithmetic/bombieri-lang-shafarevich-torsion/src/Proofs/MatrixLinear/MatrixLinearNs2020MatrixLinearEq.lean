import Proofs.ComplexAnalytic.CoreArithmeticNs2522ComplexAnalyticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEqPart3

namespace CoreArithmeticNs2522.AbelianHeightsNs4.MatrixLinearNs2020

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem matrix_linear_eq_zero_lem_1010 {z : V (Fin g)} (h : ∀ y, sym y z = 0) : z = 0 := by
  have e := h (z.2, -z.1)
  simp only [sym, neg_dotProduct, sub_neg_eq_add] at e
  have h₁ : 0 ≤ z.1 ⬝ᵥ z.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ z.2 ⬝ᵥ z.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

theorem matrix_linear_exists_lem_12 (he : ComplexAnalyticNs156 Ω e) {x : V (Fin g)} (h : ∀ y, sym (e y) x = 0) : e x = 0 :=
  matrix_linear_eq_zero_lem_1010 fun y => by rw [← he.adjoint]; exact h y

theorem matrix_linear_eq_zero_lem_820 {v : PolynomialRingsStruct384 (Fin g)} (core_arithmetic_eq_lem_15176 : v ≠ 0) : ∃ s : ℚ, s • v ∉ MatrixLinearNs2444 (Fin g) := by
  by_contra! h
  apply core_arithmetic_eq_lem_15176
  have det_eq_lem_278 : ∀ q : ℚ, (∀ s : ℚ, s * q ∈ AddSubgroup.zmultiples (1 : ℚ)) → q = 0 := fun q hq => by
    by_contra q₀
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (hq (2 * q)⁻¹)
    rw [zsmul_eq_mul, mul_one] at hz
    have : (z : ℚ) * 2 = 1 := by rw [hz]; field_simp
    have : z * 2 = 1 := by exact_mod_cast this
    omega
  ext i
  · exact det_eq_lem_278 _ fun s => (h s).1 i trivial
  · exact det_eq_lem_278 _ fun s => (h s).2 i trivial

theorem matrix_linear_eq_zero_of_submodule_lem_10 (he : ComplexAnalyticNs156 Ω e) {U : Submodule ℚ (PolynomialRingsStruct384 (Fin g))} (top : U ≠ ⊤)
    (hU : ∀ x, e x = x ↔ x ∈ Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' U)) :
    (∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l') ∧ ∃ u : PolynomialRingsStruct384 (Fin g), u ∉ MatrixLinearNs2444 (Fin g) ∧ e (linear_recurrence_eq_of_computable_lem u) = 0 := by
  classical
  have h_mem_hyp_2280 : ∀ u ∈ U, e (linear_recurrence_eq_of_computable_lem u) = linear_recurrence_eq_of_computable_lem u := fun u hu => (hU _).2 (Submodule.subset_span ⟨u, hu, rfl⟩)
  have matrix_linear_eq_zero_lem_1342 : ∀ x, (∀ u ∈ U, sym (linear_recurrence_eq_of_computable_lem u) x = 0) → ∀ w ∈ Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' U), sym w x = 0 := by
    intro x hx w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      exact hx u hu
    | zero => simp [sym]
    | add a b _ _ ha hb => rw [PolynomialRingsNs1402.matrix_linear_eq_lem_10454, ha, hb, add_zero]
    | smul t a _ ha => rw [PolynomialRingsNs1402.matrix_linear_eq_lem_5380, ha, mul_zero]
  have kill : ∀ x, (∀ u ∈ U, sym (linear_recurrence_eq_of_computable_lem u) x = 0) → e x = 0 := fun x hx =>
    matrix_linear_exists_lem_12 he fun y => matrix_linear_eq_zero_lem_1342 x hx _ ((hU _).1 (he.idempotent y))
  let B : LinearMap.BilinForm ℚ (PolynomialRingsStruct384 (Fin g)) := LinearMap.mk₂ ℚ IsMatrixSumEqPred2 core_arithmetic_eq_lem_9374
    (fun c a b => by rw [core_arithmetic_eq_lem_12608, smul_eq_mul]) core_arithmetic_eq_lem_18646 (fun c a b => by rw [core_arithmetic_eq_lem_8026, smul_eq_mul])
  have hB : ∀ a b, B a b = IsMatrixSumEqPred2 a b := fun _ _ => rfl
  have refl : B.IsRefl := fun a b hab => by rw [hB] at hab ⊢; rw [core_arithmetic_ne_zero_lem_744, hab, neg_zero]
  have zero : ∀ v : PolynomialRingsStruct384 (Fin g), (∀ u ∈ U, IsMatrixSumEqPred2 u v = 0) → e (linear_recurrence_eq_of_computable_lem v) = 0 := fun v core_arithmetic_eq_lem_15176 =>
    kill _ fun u hu => by rw [core_arithmetic_eq_lem_15624, core_arithmetic_eq_lem_15176 u hu, Rat.cast_zero]
  have hc : IsCompl U (B.orthogonal U) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx => Subtype.ext (inj_eq_lem_148 (by
        show linear_recurrence_eq_of_computable_lem (x : PolynomialRingsStruct384 (Fin g)) = linear_recurrence_eq_of_computable_lem 0
        rw [matrix_linear_eq_zero_lem_852, ← h_mem_hyp_2280 _ x.2]
        exact zero _ fun u hu => (hx ⟨u, hu⟩ : IsMatrixSumEqPred2 u x = 0))))
  have dec : ∀ a, ∃ b, e (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem b := fun a => by
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : a ∈ U ⊔ B.orthogonal U)
    exact ⟨u, by rw [matrix_linear_eq_zero_lem_906, map_add, h_mem_hyp_2280 u hu, zero v fun w hw =>
      (LinearMap.BilinForm.mem_orthogonal_iff.1 core_arithmetic_eq_lem_15176) w hw, add_zero]⟩
  have ne : B.orthogonal U ≠ ⊥ := fun h => top (by simpa [h] using hc.sup_eq_top)
  obtain ⟨v, core_arithmetic_eq_lem_15176, v₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨s, hs⟩ := matrix_linear_eq_zero_lem_820 v₀
  refine ⟨?_, s • v, hs, by rw [core_arithmetic_lt_lem_550, map_smul, zero v fun w hw =>
    (LinearMap.BilinForm.mem_orthogonal_iff.1 core_arithmetic_eq_lem_15176) w hw, smul_zero]⟩
  have artin_galois_eq_lem_548 : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l' := fun l => by
    obtain ⟨b, hb⟩ := dec (coreArithmeticDef_1954 l)
    obtain ⟨n, n₀, hn⟩ := core_arithmetic_exists_lem_90 b
    obtain ⟨l', hl'⟩ := core_arithmetic_iff_lem_522.1 hn
    exact ⟨n, n₀, l', by rw [← core_arithmetic_iff_lem_200, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← core_arithmetic_lt_lem_812, hl', core_arithmetic_iff_lem_200]⟩
  choose n hn m hm using artin_galois_eq_lem_548
  obtain ⟨S, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ S, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (S : Set _)) using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by rw [hk, mul_nsmul, hm, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [PolynomialRingsNs1402.matrix_linear_eq_zero_lem_854]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [PolynomialRingsNs1402.matrix_linear_lt_lem_124, PolynomialRingsNs1402.matrix_linear_lt_lem_124, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, map_smul, smul_comm, hk]⟩

end CoreArithmeticNs2522.AbelianHeightsNs4.MatrixLinearNs2020
