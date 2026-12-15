import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.MatrixLinear.MatrixLinearNs1024SubmoduleSumEq

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix PolynomialRingsNs1366

namespace MatrixLinearNs1024

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem bij_eq_lem_36 (h : MatrixLinearNs1282 Ω) : Function.Bijective (convex_measure_exists_lem_240 Ω) := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  exact hP ▸ P.bijective

theorem matrix_linear_eq_lem_12530 (h : MatrixLinearNs1282 Ω) (n : ℕ) (z : V (Fin g)) : convex_measure_exists_lem_240 Ω (n • z) = n • convex_measure_exists_lem_240 Ω z := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  rw [← hP]
  exact map_nsmul P n z

theorem matrix_linear_exists_lem_266 (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ q ∈ MatrixLinearNs2444 (Fin g), linear_recurrence_eq_of_computable_lem q = polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  have e : linear_recurrence_eq_of_computable_lem ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) = polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [linear_recurrence_eq_of_computable_lem, polynomial_rings_ne_zero_of_matrix_abs_lem]
  exact ⟨_, CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, e⟩, e⟩

variable {g' k' k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Y : PolynomialRingsNs1366 g' k' Γ} {X : PolynomialRingsNs1366 g k Γ}

theorem inj_eq_zero_lem_18 {φ : Hom Y X} (h : φ.CoreArithmeticNs222) : Function.Injective φ.real := by
  refine (injective_iff_map_eq_zero φ.real).2 fun a ha => ?_
  have key : ∀ b, sym a b = 0 := fun b => by rw [← h.isometry, ha]; simp [sym]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [sym, dotProduct, Pi.single_apply] using key (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using key (Pi.single i 1, 0)

end MatrixLinearNs1024

theorem matrix_linear_eq_lem_68 : MatrixLinearNs2020 → MatrixLinearNs1024 := by
  intro cut g k Γ X G W ψ χ g' k' Y φ a b ν hψ h_step_hyp_27694 hφ hν hsep hab
  classical
  obtain ⟨h_step_hyp_48294, h_step_hyp_39418⟩ := ψ.linear
  obtain ⟨h_step_hyp_28972, h_lin_indep_hyp_14⟩ := φ.linear
  obtain ⟨h_step_hyp_17848, h_step_hyp_29544⟩ := χ.linear
  have mvpoly_poly_eq_lem_126 := MatrixLinearNs1024.bij_eq_lem_36 X.absDef_314
  have coreArithmeticDef_1234 := MatrixLinearNs1024.bij_eq_lem_36 Y.absDef_314
  have combinatoricsGraphDef_180 := MatrixLinearNs1024.bij_eq_lem_36 W.absDef_314
  have full : (LinearMap.range φ.nat_deg_ne_zero_of_coeff_lem).comap ψ.nat_deg_ne_zero_of_coeff_lem = ⊤ := by
    by_contra hU
    set U := (LinearMap.range φ.nat_deg_ne_zero_of_coeff_lem).comap ψ.nat_deg_ne_zero_of_coeff_lem with h_step_hyp_7584
    have sub : Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' (U : Set (PolynomialRingsStruct384 (Fin g)))) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hu)
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨linear_recurrence_eq_of_computable_lem y, by rw [φ.prop_fld_2090, hy, ψ.prop_fld_2090]⟩)
    have hcx : IsSubmoduleSubmoduleMatrixMemPred X.Ω U := by
      intro v core_arithmetic_eq_lem_15176 w hw
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 (sub core_arithmetic_eq_lem_15176))
      obtain ⟨y', hy'⟩ := coreArithmeticDef_1234.2 (Complex.I • convex_measure_exists_lem_240 Y.Ω y)
      refine MatrixLinearNs1024.submodule_mem_lem_364 ψ.nat_deg_ne_zero_of_coeff_lem ψ.real ψ.prop_fld_2090 φ.nat_deg_ne_zero_of_coeff_lem φ.real φ.prop_fld_2090 w y' (combinatoricsGraphDef_180.1 ?_)
      rw [h_step_hyp_39418, hw, Matrix.mulVec_smul, ← h_step_hyp_39418, ← hy, h_lin_indep_hyp_14, h_lin_indep_hyp_14, hy', Matrix.mulVec_smul]
    obtain ⟨w, -, hw⟩ := CoreArithmeticNs2522.PolynomialRingsNs1366.matrix_iff_lem_8.1 hab
    obtain ⟨x₀, y₀, h₀⟩ := MatrixLinearNs1024.matrix_linear_exists_lem_1426 ψ.nat_deg_ne_zero_of_coeff_lem ψ.real ψ.prop_fld_2090 φ.nat_deg_ne_zero_of_coeff_lem φ.real
      φ.prop_fld_2090 w (ν • a) b (by rw [map_nsmul, hw])
    have hE : ν • a - linear_recurrence_eq_of_computable_lem x₀ ∈ Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' (U : Set (PolynomialRingsStruct384 (Fin g)))) := by
      refine MatrixLinearNs1024.submodule_mem_lem_364 ψ.nat_deg_ne_zero_of_coeff_lem ψ.real ψ.prop_fld_2090 φ.nat_deg_ne_zero_of_coeff_lem φ.real φ.prop_fld_2090 _ (b - linear_recurrence_eq_of_computable_lem y₀) ?_
      have e₁ : linear_recurrence_eq_of_computable_lem (ψ.nat_deg_ne_zero_of_coeff_lem x₀) = linear_recurrence_eq_of_computable_lem (φ.nat_deg_ne_zero_of_coeff_lem y₀) + linear_recurrence_eq_of_computable_lem w := by
        rw [← h₀]
        exact (congrArg linear_recurrence_eq_of_computable_lem (add_sub_cancel (φ.nat_deg_ne_zero_of_coeff_lem y₀) (ψ.nat_deg_ne_zero_of_coeff_lem x₀))).symm.trans
          (map_add matrixLinearDef_536 (φ.nat_deg_ne_zero_of_coeff_lem y₀) (ψ.nat_deg_ne_zero_of_coeff_lem x₀ - φ.nat_deg_ne_zero_of_coeff_lem y₀))
      rw [map_sub, map_sub, map_nsmul, ψ.prop_fld_2090, φ.prop_fld_2090, e₁, hw]
      abel
    obtain ⟨m, hm, h_log_supp_eq_hyp_4⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 x₀
    have hν' : k * m * ν ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero X.ne_zero hm) hν
    obtain ⟨r, hr, core_arithmetic_eq_of_has_deriv_lem_2, F, hF0, hF, h_mem_hyp_1406⟩ := cut g k Γ X U (k * m * ν) hU hν' hcx
    refine hF0 (hsep r hr core_arithmetic_eq_of_has_deriv_lem_2 F hF ?_)
    rintro _ ⟨j, rfl⟩
    have core_arithmetic_eq_lem_15176 : j • ((k * m) • (ν • a - linear_recurrence_eq_of_computable_lem x₀)) ∈ Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' (U : Set (PolynomialRingsStruct384 (Fin g)))) :=
      zsmul_mem (nsmul_mem hE _) j
    refine h_mem_hyp_1406 (j • a) _ core_arithmetic_eq_lem_15176 (CoreArithmeticNs2522.PolynomialRingsNs1366.matrix_iff_lem_8.2
      ⟨j • (k • (m • x₀)), zsmul_mem (X.exponent _ h_log_supp_eq_hyp_4) j, ?_⟩)
    have e : linear_recurrence_eq_of_computable_lem (j • (k • (m • x₀))) = j • (k • (m • linear_recurrence_eq_of_computable_lem x₀)) := by
      change matrixLinearDef_536 _ = _
      rw [map_zsmul, map_nsmul, map_nsmul]
      rfl
    rw [e]
    module
  have h_exists_hyp_162 : ∀ u, ∃ y, φ.nat_deg_ne_zero_of_coeff_lem y = ψ.nat_deg_ne_zero_of_coeff_lem u := fun u =>
    LinearMap.mem_range.1 (Submodule.mem_comap.1 (full.ge Submodule.mem_top))
  have h_exists_hyp_374 : ∀ x, ∃ y, φ.real y = ψ.real x := by
    have hle : Submodule.span ℝ (Set.range linear_recurrence_eq_of_computable_lem) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, rfl⟩
      obtain ⟨y, hy⟩ := h_exists_hyp_162 u
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨linear_recurrence_eq_of_computable_lem y, by rw [φ.prop_fld_2090, hy, ψ.prop_fld_2090]⟩)
    exact fun x => LinearMap.mem_range.1 (Submodule.mem_comap.1 (hle (MatrixLinearNs1024.submodule_sum_eq_lem_10.ge Submodule.mem_top)))
  have h_inj_hyp_288 : Function.Injective h_step_hyp_28972.mulVecLin := by
    intro z z' hz
    obtain ⟨y, rfl⟩ := coreArithmeticDef_1234.2 z
    obtain ⟨y', rfl⟩ := coreArithmeticDef_1234.2 z'
    simp only [Matrix.mulVecLin_apply, ← h_lin_indep_hyp_14] at hz
    rw [MatrixLinearNs1024.inj_eq_zero_lem_18 hφ (combinatoricsGraphDef_180.1 hz)]
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective h_step_hyp_28972.mulVecLin (LinearMap.ker_eq_bot.2 h_inj_hyp_288)
  have h_eq_zero_hyp_102 : ∀ z, LinearMap.toMatrix' P *ᵥ (h_step_hyp_28972 *ᵥ z) = z := fun z => by
    rw [LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hP z
  refine ⟨LinearMap.toMatrix' P * h_step_hyp_48294, k' • (h_step_hyp_17848 * h_step_hyp_28972), ?_, ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨x, rfl⟩ := mvpoly_poly_eq_lem_126.2 v
    obtain ⟨y, hy⟩ := h_exists_hyp_374 x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h_step_hyp_39418, ← hy, h_lin_indep_hyp_14,
      h_eq_zero_hyp_102, ← h_lin_indep_hyp_14, hy, ← h_step_hyp_29544, h_step_hyp_27694]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := CoreArithmeticNs2522.PolynomialRingsNs1366.matrix_iff_lem_8.1 hx
    obtain ⟨y, hy⟩ := h_exists_hyp_162 u
    have hyL : y ∈ Y.lattice := hφ.reflects y (by rw [hy]; exact ψ.lattice u hu)
    obtain ⟨l, hl⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 (Y.le hyL)
    refine ⟨l, ?_⟩
    rw [← Matrix.mulVec_mulVec, ← h_step_hyp_39418, ψ.prop_fld_2090, ← hy, ← φ.prop_fld_2090, h_lin_indep_hyp_14, h_eq_zero_hyp_102, hl]
  · intro l
    obtain ⟨q, hq, h_step_hyp_20832⟩ := MatrixLinearNs1024.matrix_linear_exists_lem_266 l
    refine ⟨linear_recurrence_eq_of_computable_lem (χ.nat_deg_ne_zero_of_coeff_lem (φ.nat_deg_ne_zero_of_coeff_lem (k' • q))),
      CoreArithmeticNs2522.PolynomialRingsNs1366.matrix_iff_lem_8.2 ⟨_, χ.lattice _ (φ.lattice _ (Y.exponent q hq)), rfl⟩, ?_⟩
    have e : linear_recurrence_eq_of_computable_lem (k' • q) = k' • linear_recurrence_eq_of_computable_lem q := map_nsmul matrixLinearDef_536 k' q
    rw [← χ.prop_fld_2090, ← φ.prop_fld_2090, e, map_nsmul, map_nsmul, MatrixLinearNs1024.matrix_linear_eq_lem_12530 X.absDef_314, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← h_step_hyp_20832, ← h_lin_indep_hyp_14, ← h_step_hyp_29544]

end CoreArithmeticNs2522.AbelianHeightsNs4
