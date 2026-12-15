module
public import Proofs.PolynomialRings.BinaryValuesMatrixLinear1226

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
namespace PolynomialRingsNs784
open MvPolynomial

variable {K : Type*} [Field K]

def polynomialRingsDef_1234 (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem polynomial_rings_eq_lem_536 (i j : ℕ) : polynomialRingsDef_1234 i j 0 = i := by simp [polynomialRingsDef_1234]

@[simp] theorem inj_eq_lem_392 (i j : ℕ) : polynomialRingsDef_1234 i j 1 = j := by simp [polynomialRingsDef_1234]

theorem mvpoly_poly_lt_lem_32 (m : Fin 2 →₀ ℕ) : m = polynomialRingsDef_1234 (m 0) (m 1) := by
  ext i; fin_cases i <;> simp

theorem mvpoly_poly_eq_lem_2056 (r : K) (n : ℕ) :
    C r * (X 0 * X 1 : MvPolynomial (Fin 2) K) ^ n = monomial (polynomialRingsDef_1234 n n) r := by
  rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial,
    mul_one, mul_one]
  rfl

theorem mvpoly_poly_tot_deg_le_lem_178 (x y z : K) :
    (C x * X 0 + C y * X 1 + C z : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

theorem tot_deg_le_of_mvpoly_poly_lem_132 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    (mvpolyPolyDef_990 α α' b b' G).totalDegree ≤ G.totalDegree := by
  apply tot_deg_le_of_mvpoly_poly_lem_124
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have : (C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹ * α') * X 0 + C (-((α' - α)⁻¹ * α)) * X 1 +
          C ((α' - α)⁻¹ * (α' * b - α * b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_zero]
    rw [this]; exact mvpoly_poly_tot_deg_le_lem_178 _ _ _
  · have : (C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹) * X 0 + C (-(α' - α)⁻¹) * X 1 + C ((α' - α)⁻¹ * (b - b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [this]; exact mvpoly_poly_tot_deg_le_lem_178 _ _ _

theorem matrix_linear_prop_of_matrix_lem [CharZero K] (τ : K →+* K) (α α' : K) (hαα' : α ≠ α') (h_exists_hyp_336 : τ α = α')
    (h_mem_hyp_2746 : ∀ x, τ (τ x) = x) (hfix : ∀ x, τ x = x → x ∈ Set.range (algebraMap ℚ K))
    (f : BinaryPolynomial) (k : ℕ) (hk : 2 ≤ k) (c : ℚ) (hc : c ≠ 0) (R : MvPolynomial (Fin 2) K)
    (hR : R.totalDegree < 2 * k)
    (hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k + R) :
    CoreArithmeticNs198 f ∨ ∃ (F : MvPolynomial (Fin 2) K) (b : K),
      map (algebraMap ℚ K) f = matrixLinearDef_1226 α α' b (τ b) F ∧
      (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
      (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1 := by
  set ι := algebraMap ℚ K with hι
  have hc' : ι c ≠ 0 := by simpa [hι] using hc
  have core_arithmetic_exists_lem_758 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_step_hyp_35980 : τ α' = α := by rw [← h_exists_hyp_336, h_mem_hyp_2746]
  set MatrixLinearNs1918 := mvpolyPolyDef_990 α α' 0 0 R with h_step_hyp_58482
  have h_step_hyp_14068 : MatrixLinearNs1918.totalDegree < 2 * k := (tot_deg_le_of_mvpoly_poly_lem_132 _ _ _ _ R).trans_lt hR
  set artinGaloisDef_144 := monomial (polynomialRingsDef_1234 k k) (ι c) + MatrixLinearNs1918 with h_step_hyp_678
  have hF0 : matrixLinearDef_1226 α α' 0 0 artinGaloisDef_144 = map ι f := by
    rw [h_step_hyp_678, map_add, h_step_hyp_58482, polynomial_rings_eq_of_mvpoly_poly_lem_1144 hαα', hf, ← mvpoly_poly_eq_lem_2056]
    simp [matrixLinearDef_1226]
  have h_tot_deg_le_hyp_26 : artinGaloisDef_144.totalDegree ≤ 2 * k := by
    refine (totalDegree_add _ _).trans (max_le ?_ h_step_hyp_14068.le)
    rw [totalDegree_monomial _ hc']
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, polynomial_rings_eq_lem_536, inj_eq_lem_392]
    omega
  set ρ := MatrixLinearNs1918.coeff (polynomialRingsDef_1234 (k - 1) k) with hρ
  set b : K := -ρ / (ι c * k) with hb
  set F := shift b (τ b) artinGaloisDef_144 with h_step_hyp_33128
  have hF : map ι f = matrixLinearDef_1226 α α' b (τ b) F := by rw [h_step_hyp_33128, polynomial_rings_eq_of_mvpoly_poly_lem_1316, hF0]
  have h_le_hyp_12194 : ∀ m : Fin 2 →₀ ℕ, 2 * k ≤ m 0 + m 1 →
      F.coeff m = if polynomialRingsDef_1234 k k = m then ι c else 0 := by
    intro m hm
    rw [h_step_hyp_33128, coeff_eq_of_mvpoly_poly_lem_210 _ _ _ _ (h_tot_deg_le_hyp_26.trans hm), h_step_hyp_678,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      coeff_eq_zero_of_totalDegree_lt (h_step_hyp_14068.trans_le ?_), add_zero]
    change 2 * k ≤ m.degree
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have h_irred_hyp_62 : F.coeff (polynomialRingsDef_1234 (k - 1) k) = 0 := by
    rw [h_step_hyp_33128, h_step_hyp_678, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_eq_lem_320,
      coeff_eq_of_mvpoly_poly_lem_210 _ _ _ _ (by simp only [polynomial_rings_eq_lem_536, inj_eq_lem_392]; omega)]
    simp only [polynomial_rings_eq_lem_536, inj_eq_lem_392, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rw [show k - (k - 1) = 1 by omega, pow_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1), Nat.choose_one_right, ← hρ, hb]
    field_simp
    ring
  have h_step_hyp_12402 : map τ (map ι f) = map ι f := by
    have h : τ.comp ι = ι := RingHom.ext_rat _ _
    rw [map_map, h]
  have hsym : F = rename (Equiv.swap 0 1) (map τ F) := by
    apply (show Function.Injective (matrixLinearDef_1226 α α' b (τ b)) from
      fun p q hpq => by
        simpa [polynomial_rings_eq_of_mvpoly_poly_lem_722 hαα'] using congrArg (mvpolyPolyDef_990 α α' b (τ b)) hpq)
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_322 τ α α' b (τ b) F
    rw [h_exists_hyp_336, h_step_hyp_35980, h_mem_hyp_2746, ← hF, h_step_hyp_12402] at h
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1312, ← hF, h]
  have hswap : ∀ m : Fin 2 →₀ ℕ,
      F.coeff (Finsupp.mapDomain (Equiv.swap 0 1) m) = τ (F.coeff m) := by
    intro m
    conv_lhs => rw [hsym]
    rw [coeff_rename_mapDomain _ (Equiv.injective _), coeff_map]
  have h_step_hyp_11346 : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 0 = m 1 := by
    intro m
    simp
  have h_step_hyp_12554 : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 1 = m 0 := by
    intro m
    simp
  have h_le_hyp_916 : F.coeff (polynomialRingsDef_1234 k k) = ι c := by
    rw [h_le_hyp_12194 _ (by simp only [polynomial_rings_eq_lem_536, inj_eq_lem_392]; omega)]
    simp
  by_cases hlt : ∃ m ∈ F.support, m 0 < m 1
  · refine Or.inr ⟨F, b, hF, fun m hm => ⟨?_, ?_⟩, ⟨polynomialRingsDef_1234 k k, ?_, by simp⟩, hlt⟩
    · by_contra hcon
      push Not at hcon
      have coeff_ne_zero_of_val_lem : polynomialRingsDef_1234 k k ≠ m := fun h => by
        have := hcon.2; rw [← h] at this; simp at this
      rw [mem_support_iff, h_le_hyp_12194 m hcon.1] at hm
      simp [coeff_ne_zero_of_val_lem] at hm
    · rintro ⟨h0, h1⟩
      rw [mem_support_iff, mvpoly_poly_lt_lem_32 m, h1, show m 0 = k - 1 by omega, h_irred_hyp_62] at hm
      exact hm rfl
    · rw [mem_support_iff, h_le_hyp_916]; exact hc'
  · left
    push Not at hlt
    have hdiag : ∀ m ∈ F.support, m 0 = m 1 := by
      intro m hm
      refine le_antisymm (not_lt.mp fun h => ?_) (hlt m hm)
      have hm' : Finsupp.mapDomain (Equiv.swap 0 1) m ∈ F.support := by
        rw [mem_support_iff, hswap]
        exact (map_ne_zero τ).mpr (mem_support_iff.mp hm)
      have := hlt _ hm'
      rw [h_step_hyp_11346, h_step_hyp_12554] at this
      omega
    have h_step_hyp_42746 : ∀ m ∈ F.support, τ (F.coeff m) = F.coeff m := by
      intro m hm
      rw [← hswap]
      congr 1
      ext i
      fin_cases i
      · simp [h_step_hyp_11346, hdiag m hm]
      · simp [h_step_hyp_12554, hdiag m hm]
    set MatrixLinearSpanNs2 : Polynomial K := ∑ m ∈ F.support, Polynomial.monomial (m 0) (F.coeff m) with hPK
    have h_poly_hyp_70 : Polynomial.aeval (X 0 * X 1 : MvPolynomial (Fin 2) K) MatrixLinearSpanNs2 = F := by
      rw [hPK, map_sum]
      conv_rhs => rw [← F.support_sum_monomial_coeff]
      refine Finset.sum_congr rfl fun m hm => ?_
      have e : polynomialRingsDef_1234 (m 0) (m 0) = m := by
        ext i; fin_cases i <;> simp [hdiag m hm]
      rw [Polynomial.aeval_monomial, algebraMap_eq, mvpoly_poly_eq_lem_2056, e]
    have h_step_hyp_46248 : ∀ n, τ (MatrixLinearSpanNs2.coeff n) = MatrixLinearSpanNs2.coeff n := by
      intro n
      rw [hPK, Polynomial.finsetSum_coeff, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.coeff_monomial]
      split_ifs <;> simp [h_step_hyp_42746 m hm]
    obtain ⟨P, hP⟩ : ∃ P : Polynomial ℚ, P.map ι = MatrixLinearSpanNs2 := by
      rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
      exact fun n => hfix _ (h_step_hyp_46248 n)
    have h_mem_hyp_1110 : MatrixLinearSpanNs2.coeff k = ι c := by
      rw [hPK, Polynomial.finsetSum_coeff, Finset.sum_eq_single (polynomialRingsDef_1234 k k)]
      · simp [h_le_hyp_916]
      · intro m hm coeff_ne_zero_of_val_lem
        rw [Polynomial.coeff_monomial]
        split_ifs with h
        · exact absurd (by ext i; fin_cases i <;> simp [← h, hdiag m hm]) coeff_ne_zero_of_val_lem
        · rfl
      · intro h
        exact absurd (mem_support_iff.mpr (by rw [h_le_hyp_916]; exact hc')) h
    have hPdeg : 2 ≤ P.natDegree := by
      refine hk.trans (Polynomial.le_natDegree_of_ne_zero fun h0 => hc' ?_)
      rw [← h_mem_hyp_1110, ← hP, Polynomial.coeff_map, h0, map_zero]
    set st := matrixLinearDef_1226 α α' b (τ b) (X 0 * X 1) with hst
    have h_step_hyp_16088 : map τ st = st := by
      rw [hst, polynomial_rings_eq_of_mvpoly_poly_lem_322, h_exists_hyp_336, h_step_hyp_35980, h_mem_hyp_2746]
      simp only [matrixLinearDef_1226, map_mul, map_X, aeval_X]
      simp [mul_comm]
    obtain ⟨Q, hQ⟩ : st ∈ Set.range (map ι) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro x hx
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hx
      exact hfix _ (by rw [← coeff_map, h_step_hyp_16088])
    refine Or.inl ⟨P, Q, hPdeg, map_injective ι ι.injective ?_⟩
    rw [hF, ← h_poly_hyp_70, ← Polynomial.aeval_algHom_apply, ← hst, ← hQ, ← hP]
    exact (Polynomial.map_aeval_eq_aeval_map (RingHom.ext_rat _ _) P Q).symm

end PolynomialRingsNs784
end Arithmetic2.Deduction.BinaryValues
