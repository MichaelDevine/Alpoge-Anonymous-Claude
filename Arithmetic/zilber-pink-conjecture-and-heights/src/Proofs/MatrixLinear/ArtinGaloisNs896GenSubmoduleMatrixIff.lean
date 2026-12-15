import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.MatrixLinear.RMatrixLinearLePart2
import Proofs.ArtinGalois.ArtinGaloisNs896MatAbsMem278

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896
open Matrix

section Gen
open PureShimura.L PureShimura.LT PureShimura.E.MatrixLinearNs1048 PureShimura.PolynomialRingsNs606.R
variable {D : PolynomialRingsNs280}

theorem submodule_matrix_iff_lem_30 {W : MatrixLinearNs1520 D.n} {w : IsPolynomialRingsEqPred490 D.n ℚ} : w ∈ D.cen W ↔ ∀ x ∈ W, ad D.L ℚ x *ᵥ w = 0 := by
  simp only [PolynomialRingsNs280.cen, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem matrix_linear_iff_lem_660 {U : MatrixLinearNs1520 D.n} {t : IsPolynomialRingsEqPred490 D.n ℤ} {w : IsPolynomialRingsEqPred490 D.n ℚ} :
    w ∈ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t ↔ w ∈ D.cen U ∧ ad D.L ℚ (submoduleDef_248 t) *ᵥ w = 0 := by
  simp only [PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem matrix_linear_eq_zero_lem_1096 {v : IsPolynomialRingsEqPred490 D.n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ⇑φ ∘ v = 0) : v = 0 := by
  funext i; exact (Module.forall_dual_apply_eq_zero_iff ℚ (v i)).1 fun φ => congrFun (h φ) i

theorem matrix_linear_eq_zero_lem_150 (a b : IsPolynomialRingsEqPred490 D.n ℚ) : matrix_linear_prop_of_prime_lem_26 (a + b) = matrix_linear_prop_of_prime_lem_26 a + matrix_linear_prop_of_prime_lem_26 b := by funext i; simp [matrix_linear_prop_of_prime_lem_26]

theorem matrix_linear_mem_lem_2310 {U : MatrixLinearNs1520 D.n} {t : IsPolynomialRingsEqPred490 D.n ℤ}
    (hsub : ∀ a ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U, ∀ b ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U, ad D.L ℚ a *ᵥ b ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U)
    (hc : ∀ s ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U, ∀ w ∈ D.cen U, ad D.L ℚ s *ᵥ w = 0)
    (hab : ∀ w ∈ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ∀ w' ∈ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ad D.L ℚ w *ᵥ w' = 0) :
    ∀ a ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ∀ b ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t,
      ad D.L ℚ a *ᵥ b ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U := by
  intro a ha b hb
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨s', hs', w', hw', rfl⟩ := Submodule.mem_sup.1 hb
  have e1 : ad D.L ℚ s *ᵥ w' = 0 := hc s hs w' (matrix_linear_iff_lem_660.1 hw').1
  have e2 : ad D.L ℚ w *ᵥ s' = 0 := by rw [matrix_eq_lem_1910, hc s' hs' w (matrix_linear_iff_lem_660.1 hw).1, neg_zero]
  rw [matrix_linear_eq_lem_7480, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, e1, e2, hab w hw w' hw', add_zero, add_zero, add_zero]
  exact hsub s hs s' hs'

theorem matrix_linear_eq_lem_2476 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ matrix_linear_nonempty_lem_12 D.L) : D.artinGaloisDef_152 y * D.pm y = -Complex.I • D.pm y := by
  have a3 : D.artinGaloisDef_152 y ^ 3 = -D.artinGaloisDef_152 y := matrix_linear_eq_lem_2648 hy
  simp only [PolynomialRingsNs280.pm]
  calc D.artinGaloisDef_152 y * ((2 : ℂ)⁻¹ • (Complex.I • D.artinGaloisDef_152 y - D.artinGaloisDef_152 y ^ 2))
        = (2 : ℂ)⁻¹ • (Complex.I • (D.artinGaloisDef_152 y * D.artinGaloisDef_152 y) - D.artinGaloisDef_152 y * D.artinGaloisDef_152 y ^ 2) := by
          rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul]
    _ = (2 : ℂ)⁻¹ • (Complex.I • D.artinGaloisDef_152 y ^ 2 + D.artinGaloisDef_152 y) := by rw [← pow_two, ← pow_succ', a3, sub_neg_eq_add]
    _ = -Complex.I • ((2 : ℂ)⁻¹ • (Complex.I • D.artinGaloisDef_152 y - D.artinGaloisDef_152 y ^ 2)) := by
          rw [smul_comm, smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add,
            add_comm]

theorem matrix_linear_eq_zero_lem_1132 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (y : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ)
    (h : PureShimura.PolynomialRingsNs606.CoreArithmeticNs4008 D y U t B) :
    (D.ConvexMeasureNs1540 (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) y ∧ submoduleDef_248 t ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t ∧
      (∀ a ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ad D.L ℚ (submoduleDef_248 t) *ᵥ a = 0) ∧
      (∀ a ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, (∀ a' ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ad D.L ℚ a *ᵥ a' = 0) →
        ∀ b, ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0)) ∧
    D.deriv_sum_eq_of_coeff_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) = PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ∧
    ∀ x, D.ConvexMeasureNs1540 (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) x → x ∈ D.submoduleAbsDef (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) y := by
  have hT : D.CoreArithmeticNs236 U y := h.IsSumPrimeExistsPred2.1.1
  have hN : D.ArtinGaloisNs1668 U y := hT.1
  have h_supp_mem_hyp_60 : D.ArtinGaloisNs1668 (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) y := (PureShimura.PolynomialRingsNs606.R.submodule_eq_lem_126 hT).1
  have prop_fld_860 : D.cen (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) = D.cen U := (artin_galois_eq_lem_5126 D U y hT).2.1
  have ht : submoduleDef_248 t ∈ D.cen U := h.core_arithmetic_eq_lem_13896.1.1
  have hc : ∀ s ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U, ∀ w ∈ D.cen U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    submodule_matrix_iff_lem_30.1 (prop_fld_860 ▸ hw) s hs
  have hab : ∀ w ∈ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ∀ w' ∈ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.core_arithmetic_eq_lem_13896.2.2 w hw w' (matrix_linear_iff_lem_660.1 hw').2
  have hy0 : ∀ w ∈ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 w = 0 := fun w hw =>
    h.core_arithmetic_eq_lem_13896.1.2 w (matrix_linear_iff_lem_660.1 hw).1 (by rw [matrix_eq_lem_1910, (matrix_linear_iff_lem_660.1 hw).2, neg_zero])
  have hsub : ∀ a ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U, ∀ b ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U, ad D.L ℚ a *ᵥ b ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U := h_supp_mem_hyp_60.2.1
  have h_step_hyp_47926 := matrix_linear_mem_lem_2310 hsub hc hab
  have hSub : D.Sub (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) := fun a ha b hb =>
    Submodule.mem_sup_left (h_step_hyp_47926 a ha b hb)
  have h_mem_hyp_866 : submoduleDef_248 t ∈ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t := matrix_linear_iff_lem_660.2 ⟨ht, matrix_linear_eq_zero_lem_986 _⟩
  have hyV : y ∈ matrixLinearDef_666 (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) := by
    obtain ⟨a, ha, hz⟩ := (core_arithmetic_le_lem_6338 D U y hN).2.2.1
    have hat : ad D.L ℝ a *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 := matrix_linear_eq_zero_lem_1096 fun φ => by
      rw [submodule_mem_lem_92]; exact (submodule_matrix_iff_lem_30.1 ht) _ (matrix_linear_iff_lem_1258.1 ha φ)
    have polynomial_rings_le_lem_1006 : ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 := h.core_arithmetic_eq_lem_13896.1.2 _ ht (matrix_linear_eq_zero_lem_986 _)
    have hz' : y - a ∈ matrixLinearDef_666 (PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) := matrix_linear_iff_lem_1258.2 fun φ => matrix_linear_iff_lem_660.2 ⟨matrix_linear_iff_lem_1258.1 hz φ, by
      rw [matrix_eq_lem_1910, ← submodule_mem_lem_92, matrix_linear_eq_lem_7996, Matrix.sub_mulVec, polynomial_rings_le_lem_1006, hat, sub_zero]; funext i; simp⟩
    have : y = a + (y - a) := by abel
    rw [this]
    exact add_mem (matrix_linear_iff_lem_238.2 (PureShimura.PolynomialRingsNs606.R.matrix_linear_le_lem_1296.trans le_sup_left) ha) (matrix_linear_iff_lem_238.2 le_sup_right hz')
  have h_step_hyp_21172 : ∀ s ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U, (∀ a ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U, ad D.L ℚ s *ᵥ a = 0) → s = 0 := by
    intro s hs hk
    refine PureShimura.WittSubspaceNs26.matrix_linear_eq_zero_lem_812 h_supp_mem_hyp_60 hs fun a ha => ?_
    have hd : D.deriv_sum_eq_of_coeff_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) = PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U := ((val_fld_3346 D (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) y).2 (PureShimura.PolynomialRingsNs606.R.submodule_eq_lem_126 hT)).2.1
    rw [← hd] at ha
    refine Submodule.span_induction (p := fun a _ => s ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ a = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      have := matrix_eq_lem_1636 (L := D.L) x s x'
      rw [matrix_eq_lem_1910, hk x hx, neg_zero, zero_dotProduct] at this
      exact neg_eq_zero.1 this.symm
    · simp
    · intro a b _ _ ha hb; rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha; rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  refine ⟨⟨⟨hN.1, hSub, hyV⟩, Submodule.mem_sup_right h_mem_hyp_866, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    rw [Matrix.mulVec_add, matrix_eq_lem_1910, hc s hs _ ht, neg_zero, (matrix_linear_iff_lem_660.1 hw).2, add_zero]
  · intro a ha hk b hb
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    have hs0 : s = 0 := h_step_hyp_21172 s hs fun a' ha' => by
      have := hk a' (Submodule.mem_sup_left ha')
      rw [matrix_linear_eq_lem_7480, Matrix.add_mulVec, matrix_eq_lem_1910 w, hc a' ha' w (matrix_linear_iff_lem_660.1 hw).1, neg_zero, add_zero] at this
      exact this
    rw [hs0, zero_add]
    exact h.core_arithmetic_eq_lem_13896.2.2 w hw b hb
  · apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact h_step_hyp_47926 a ha b hb
    · have hd : D.deriv_sum_eq_of_coeff_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) = PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U := ((val_fld_3346 D (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) y).2 (PureShimura.PolynomialRingsNs606.R.submodule_eq_lem_126 hT)).2.1
      calc PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U = D.deriv_sum_eq_of_coeff_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) := hd.symm
        _ ≤ _ := Submodule.span_mono (by
          rintro z ⟨a, ha, b, hb, e⟩; exact ⟨a, Submodule.mem_sup_left ha, b, Submodule.mem_sup_left hb, e⟩)
  · intro x hx
    have h_step_hyp_50254 : D.ArtinGaloisNs1668 (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) y := ⟨hN.1, hSub, fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
      rw [matrix_linear_eq_zero_lem_150, Matrix.mulVec_add, hy0 w hw, add_zero]
      exact matrix_linear_iff_lem_238.2 le_sup_left (h_supp_mem_hyp_60.2.2 s hs)⟩
    have h_eq_hyp_938 := (core_arithmetic_le_lem_6338 D _ y h_step_hyp_50254).2.2.2.2.2.1
    have h_eq_hyp_3146 := (core_arithmetic_le_lem_6338 D _ y h_supp_mem_hyp_60).2.2.2.2.2.1
    have hxV : x ∈ D.submoduleAbsDef (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) y := ⟨hx.1, sub_mem hx.2.2 hyV⟩
    have hac : ∀ a, D.artinGaloisDef_152 y *ᵥ matrixLinearDef_828 D.n a = mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a) := fun a => by
      rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_lem_13572, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158]
    have polynomial_rings_eq_lem_5442 : D.slice (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) y ≤ D.slice (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) y := by
      intro z hz
      obtain ⟨hzV, v, core_arithmetic_eq_lem_15176⟩ := Submodule.mem_inf.1 hz
      have hle : core_arithmetic_le_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) ≤ core_arithmetic_le_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) ⊔ core_arithmetic_le_lem (PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) :=
        PureShimura.PolynomialRingsNs606.R.submodule_le_lem_38.2 fun a ha => by
          obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
          rw [map_add]
          exact add_mem (Submodule.mem_sup_left (PureShimura.PolynomialRingsNs606.R.submodule_le_lem_132 hs)) (Submodule.mem_sup_right (PureShimura.PolynomialRingsNs606.R.submodule_le_lem_132 hw))
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (hle hzV)
      have hw0 : D.artinGaloisDef_152 y *ᵥ w = 0 := by
        have := PureShimura.PolynomialRingsNs606.R.artin_galois_iff_lem_156 (V := ⊥) (A := D.artinGaloisDef_152 y) (fun a ha => by
          rw [hac, hy0 a ha, Submodule.mem_bot]; funext i; simp [mvpoly_poly_eq_lem_10]) w hw
        exact (Submodule.mem_bot ℂ).1 this
      have hu1 : D.artinGaloisDef_152 y *ᵥ u ∈ core_arithmetic_le_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) :=
        PureShimura.PolynomialRingsNs606.R.artin_galois_iff_lem_156 (A := D.artinGaloisDef_152 y) (fun a ha => by rw [hac]; exact PureShimura.PolynomialRingsNs606.R.matrix_linear_iff_lem_426 (h_supp_mem_hyp_60.2.2 a ha)) u hu
      have matrix_linear_eq_lem_13028 : D.artinGaloisDef_152 y *ᵥ z = -Complex.I • z := by
        rw [← core_arithmetic_eq_lem_15176, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, matrix_linear_eq_lem_2476 (PureShimura.WittSubspaceNs26.matrix_mem_lem_114 hN.1), Matrix.smul_mulVec]
      rw [← huw, Matrix.mulVec_add, hw0, add_zero] at matrix_linear_eq_lem_13028
      have hw1 : w = Complex.I • (D.artinGaloisDef_152 y *ᵥ u + Complex.I • u) := by
        rw [matrix_linear_eq_lem_13028, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_smul, one_smul]; abel
      refine Submodule.mem_inf.2 ⟨?_, v, core_arithmetic_eq_lem_15176⟩
      rw [← huw, hw1]
      exact add_mem hu (Submodule.smul_mem _ _ (add_mem hu1 (Submodule.smul_mem _ _ hu)))
    exact (h_eq_hyp_3146 x hx.1).2 (polynomial_rings_eq_lem_5442 ((h_eq_hyp_938 x hx.1).1 hxV))
theorem matrix_linear_eq_zero_lem_1190 {n : ℕ} (A T : CoreArithmeticNs1920 n ℚ) (hc : A * T = T * A) (hss : ∀ v, T *ᵥ (T *ᵥ v) = 0 → T *ᵥ v = 0) :
    ∃ m : ℕ, ∀ b, (A + (m : ℚ) • T) *ᵥ b = 0 → A *ᵥ b = 0 ∧ T *ᵥ b = 0 := by
  let CoreArithmeticNs1994 := T.mulVecLin
  let R := LinearMap.range CoreArithmeticNs1994
  have hTR : ∀ x ∈ R, CoreArithmeticNs1994 x ∈ R := fun x _ => LinearMap.mem_range_self CoreArithmeticNs1994 x
  have h_step_hyp_11562 : ∀ x ∈ R, A.mulVecLin x ∈ R := by
    rintro _ ⟨u, rfl⟩
    exact ⟨A *ᵥ u, by simp only [CoreArithmeticNs1994, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hc]⟩
  have h_mem_hyp_4110 : ∀ x ∈ R, T *ᵥ x = 0 → x = 0 := by
    rintro _ ⟨u, rfl⟩ h0; exact hss u h0
  let ArtinGaloisNs3102 : R →ₗ[ℚ] R := CoreArithmeticNs1994.restrict hTR
  let MatrixLinearNs1842 : R →ₗ[ℚ] R := A.mulVecLin.restrict h_step_hyp_11562
  have inj : Function.Injective ArtinGaloisNs3102 := by
    intro x y hxy
    have : T *ᵥ ((x : IsPolynomialRingsEqPred490 n ℚ) - y) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hxy)
    exact Subtype.ext (sub_eq_zero.1 (h_mem_hyp_4110 _ (sub_mem x.2 y.2) this))
  let e := LinearEquiv.ofInjectiveEndo ArtinGaloisNs3102 inj
  let C : Module.End ℚ R := e.symm.toLinearMap ∘ₗ MatrixLinearNs1842
  have hp : minpoly ℚ C ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral C)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective (f := fun m : ℕ => -(m : ℚ))
    (fun a b h => by simpa using h)).exists_notMem_finset (minpoly ℚ C).roots.toFinset
  refine ⟨m, fun b hb => ?_⟩
  obtain ⟨r, hr⟩ := e.surjective ⟨T *ᵥ b, ⟨b, rfl⟩⟩
  have hr' : T *ᵥ (r : IsPolynomialRingsEqPred490 n ℚ) = T *ᵥ b := congrArg Subtype.val hr
  have hb' : A *ᵥ b + (m : ℚ) • (T *ᵥ b) = 0 := by rw [← hb, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hx : A *ᵥ (b - r) = -(A *ᵥ (r : IsPolynomialRingsEqPred490 n ℚ) + (m : ℚ) • (T *ᵥ (r : IsPolynomialRingsEqPred490 n ℚ))) := by
    rw [Matrix.mulVec_sub, hr']; linear_combination (norm := module) hb'
  have hxR : A *ᵥ (b - r) ∈ R := by
    rw [hx]; exact neg_mem (add_mem (h_step_hyp_11562 _ r.2) (Submodule.smul_mem _ _ (hTR _ r.2)))
  have h_step_hyp_20156 : T *ᵥ (A *ᵥ (b - r)) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hr', sub_self, Matrix.mulVec_zero]
  have hx0 := h_mem_hyp_4110 _ hxR h_step_hyp_20156
  have h_step_hyp_28524 : A *ᵥ (r : IsPolynomialRingsEqPred490 n ℚ) + (m : ℚ) • (T *ᵥ (r : IsPolynomialRingsEqPred490 n ℚ)) = 0 := by
    rw [hx0] at hx; exact neg_eq_zero.1 hx.symm
  have hr0 : r = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have h_mem_hyp_258 : C r = (-(m : ℚ)) • r := by
      have h1 : MatrixLinearNs1842 r = e ((-(m : ℚ)) • r) := by
        apply Subtype.ext
        show A *ᵥ (r : IsPolynomialRingsEqPred490 n ℚ) = T *ᵥ ((-(m : ℚ)) • (r : IsPolynomialRingsEqPred490 n ℚ))
        rw [Matrix.mulVec_smul, neg_smul, ← sub_eq_zero, sub_neg_eq_add, h_step_hyp_28524]
      show e.symm (MatrixLinearNs1842 r) = _
      rw [h1, LinearEquiv.symm_apply_apply]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : C.HasEigenvalue (-(m : ℚ)) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h_mem_hyp_258, coeff_ne_zero_of_val_lem⟩
    exact hm (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 (Module.End.hasEigenvalue_iff_isRoot.1 matrix_linear_eq_of_mvpoly_poly_lem_12)))
  have h_ne_zero_hyp_450 : (r : IsPolynomialRingsEqPred490 n ℚ) = 0 := by rw [hr0]; rfl
  rw [h_ne_zero_hyp_450, Matrix.mulVec_zero] at hr'
  refine ⟨?_, hr'.symm⟩
  rw [h_ne_zero_hyp_450, sub_zero] at hx0; exact hx0

theorem matrix_linear_eq_zero_lem_220 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (t : IsPolynomialRingsEqPred490 D.n ℚ) (polynomial_rings_le_lem_1006 : ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 t = 0) :
    ∀ v, ad D.L ℚ t *ᵥ (ad D.L ℚ t *ᵥ v) = 0 → ad D.L ℚ t *ᵥ v = 0 := by
  intro v core_arithmetic_eq_lem_15176
  have h_le_hyp_2628 : ∀ u : IsPolynomialRingsEqPred490 D.n ℚ, matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ t *ᵥ u) = ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 t) *ᵥ matrix_linear_prop_of_prime_lem_26 u := fun u => by rw [PureShimura.WittSubspaceNs26.matrix_eq_lem_2154, PureShimura.WittSubspaceNs26.matrix_eq_lem_522]
  have hw : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 t) *ᵥ matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ t *ᵥ v) = 0 := by rw [← h_le_hyp_2628, core_arithmetic_eq_lem_15176]; funext i; simp [matrix_linear_prop_of_prime_lem_26]
  have hcomm : Commute (ad D.L ℝ y) (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 t)) := by
    have := matrix_linear_eq_lem_4996 (L := D.L) y (matrix_linear_prop_of_prime_lem_26 t); rw [polynomial_rings_le_lem_1006, sum_eq_zero_lem_176] at this; exact (sub_eq_zero.1 this.symm)
  have htc : Commute (matrixDef_210 D.L y) (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 t)) :=
    show Commute (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) _ from (Commute.one_left _).add_left ((hcomm.pow_left 2).smul_left _)
  have key : matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ t *ᵥ v) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrixDef_210 D.L y *ᵥ (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 t) *ᵥ matrix_linear_prop_of_prime_lem_26 v) = 0 := by
    rw [Matrix.mulVec_mulVec (matrix_linear_prop_of_prime_lem_26 v) (matrixDef_210 D.L y), htc.eq, ← Matrix.mulVec_mulVec]
    have := matrix_eq_lem_1636 (L := D.L) (matrix_linear_prop_of_prime_lem_26 t) (matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ t *ᵥ v)) (matrixDef_210 D.L y *ᵥ matrix_linear_prop_of_prime_lem_26 v)
    rw [hw, zero_dotProduct] at this
    exact neg_eq_zero.1 this.symm
  have h0 : matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ t *ᵥ v) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ t *ᵥ v) = 0 := by
    rw [PureShimura.WittSubspaceNs26.matrix_linear_mem_lem_2632, show matrixDef_210 D.L y *ᵥ matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ t *ᵥ v) = matrixDef_210 D.L y *ᵥ (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 t) *ᵥ matrix_linear_prop_of_prime_lem_26 v) by rw [h_le_hyp_2628],
      key, neg_zero]
  by_contra coeff_ne_zero_of_val_lem
  have hne' : matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ t *ᵥ v) ≠ 0 := fun h_deriv_hyp_28 => coeff_ne_zero_of_val_lem (funext fun i => by
    have := congrFun h_deriv_hyp_28 i; simpa [matrix_linear_prop_of_prime_lem_26] using this)
  have := (PureShimura.WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).dotProduct_mulVec_pos hne'
  rw [star_trivial, h0] at this
  exact lt_irrefl _ this

theorem matrix_linear_exists_lem_1252 (artin_galois_eq_lem_5126 : IsAbsMemPred40) (y : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ) (h : PureShimura.PolynomialRingsNs606.CoreArithmeticNs4008 D y U t B)
    (h_le_hyp_10594 : PureShimura.E.IsMatrixLinearExistsPred124 D (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U)) :
    ∃ a ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t := by
  have hT : D.CoreArithmeticNs236 U y := h.IsSumPrimeExistsPred2.1.1
  have hN : D.ArtinGaloisNs1668 U y := hT.1
  have prop_fld_860 : D.cen (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) = D.cen U := (artin_galois_eq_lem_5126 D U y hT).2.1
  have ht : submoduleDef_248 t ∈ D.cen U := h.core_arithmetic_eq_lem_13896.1.1
  have ht' : submoduleDef_248 t ∈ D.cen (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) := prop_fld_860.symm ▸ ht
  obtain ⟨a₀, ha₀, hreg⟩ := h_le_hyp_10594
  have hat : ad D.L ℚ a₀ *ᵥ submoduleDef_248 t = 0 := submodule_matrix_iff_lem_30.1 ht' a₀ ha₀
  have hcomm : ad D.L ℚ a₀ * ad D.L ℚ (submoduleDef_248 t) = ad D.L ℚ (submoduleDef_248 t) * ad D.L ℚ a₀ := by
    have := matrix_linear_eq_lem_4996 (L := D.L) a₀ (submoduleDef_248 t); rw [hat, sum_eq_zero_lem_176] at this; exact sub_eq_zero.1 this.symm
  have polynomial_rings_le_lem_1006 : ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 := h.core_arithmetic_eq_lem_13896.1.2 _ ht (matrix_linear_eq_zero_lem_986 _)
  obtain ⟨m, hm⟩ := matrix_linear_eq_zero_lem_1190 _ _ hcomm (matrix_linear_eq_zero_lem_220 hN.1 (submoduleDef_248 t) polynomial_rings_le_lem_1006)
  refine ⟨a₀ + (m : ℚ) • submoduleDef_248 t, add_mem (Submodule.mem_sup_left ha₀)
    (Submodule.smul_mem _ _ (Submodule.mem_sup_right (matrix_linear_iff_lem_660.2 ⟨ht, matrix_linear_eq_zero_lem_986 _⟩))), fun b hb => ?_⟩
  rw [matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314] at hb
  obtain ⟨hA, h_le_hyp_12414⟩ := hm b hb
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (hreg b hA)
  have primeSpectrumIdealPrimeDef : ad D.L ℚ (submoduleDef_248 t) *ᵥ s = 0 := by rw [matrix_eq_lem_1910, submodule_matrix_iff_lem_30.1 ht' s hs, neg_zero]
  refine Submodule.mem_sup.2 ⟨s, hs, c, matrix_linear_iff_lem_660.2 ⟨prop_fld_860 ▸ hc, ?_⟩, rfl⟩
  rw [Matrix.mulVec_add, primeSpectrumIdealPrimeDef, zero_add] at h_le_hyp_12414; exact h_le_hyp_12414
theorem matrix_linear_prop_lem_346 {P Q : MatrixLinearNs1520 D.n} {N₁ N₂ : ℕ} (hPQ : ∀ p ∈ P, ∀ q ∈ Q, p ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ q = 0)
    (d1 : D.SchemesCurvesNs30 P N₁) (d2 : D.SchemesCurvesNs30 Q N₂) : D.SchemesCurvesNs30 (P ⊔ Q) (N₁ * N₂) := by
  refine ⟨Nat.mul_pos d1.1 d2.1, fun a => ?_⟩
  obtain ⟨b₁, hb₁, o₁⟩ := d1.2 a
  obtain ⟨b₂, hb₂, o₂⟩ := d2.2 a
  have hcz : submoduleDef_248 ((N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂) = (N₂ : ℚ) • submoduleDef_248 b₁ + (N₁ : ℚ) • submoduleDef_248 b₂ := by
    funext i; simp [submoduleDef_248]
  refine ⟨(N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂, ?_, fun x hx => ?_⟩
  · rw [hcz]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ hb₁)) (Submodule.mem_sup_right (Submodule.smul_mem _ _ hb₂))
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
  have hsym : ∀ u v : IsPolynomialRingsEqPred490 D.n ℚ, u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ v = v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ u := fun u v => matrix_linear_eq_lem_2948 (L := D.L) u v
  have e1 := o₁ p hp
  have e2 := o₂ q hq
  have matrix_linear_eq_lem_9940 : submoduleDef_248 b₂ ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ p = 0 := by rw [hsym]; exact hPQ p hp _ hb₂
  have matrix_linear_eq_lem_662 : submoduleDef_248 b₁ ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ q = 0 := hPQ _ hb₁ q hq
  rw [hcz, Matrix.mulVec_add, dotProduct_add]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at e1 e2 ⊢
  push_cast
  linear_combination (N₂ : ℚ) * e1 - (N₁ : ℚ) * matrix_linear_eq_lem_9940 + (N₁ : ℚ) * e2 - (N₂ : ℚ) * matrix_linear_eq_lem_662

theorem matrix_linear_exists_lem_1268 (val_fld_3346 : F.PolynomialRingsNs1912) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (c : ℕ)
    (hc : ∀ (U : MatrixLinearNs1520 D.n) (X : ℕ), PureShimura.MatrixLinearNs806.MatrixLinearNs1724 U X → (∀ y, D.ArtinGaloisNs1668 U y → ∃ N ≤ (X + 2) ^ c, D.SchemesCurvesNs30 U N) ∧
      ∀ V, PureShimura.MatrixLinearNs806.MatrixLinearNs1724 V X → PureShimura.MatrixLinearNs806.MatrixLinearNs1724 (U ⊓ V) ((X + 2) ^ c) ∧ PureShimura.MatrixLinearNs806.MatrixLinearNs1724 (PureShimura.MatrixLinearNs806.matrixLinearDef_916 D U V) ((X + 2) ^ c))
    (y : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ) (h : PureShimura.PolynomialRingsNs606.CoreArithmeticNs4008 D y U t B) :
    ∃ N ≤ (B + 2) ^ (((c + 1) * c + 1) * c + 1), D.SchemesCurvesNs30 (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ⊔ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) N := by
  have hT : D.CoreArithmeticNs236 U y := h.IsSumPrimeExistsPred2.1.1
  have hN : D.ArtinGaloisNs1668 U y := hT.1
  have prop_fld_860 : D.cen (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) = D.cen U := (artin_galois_eq_lem_5126 D U y hT).2.1
  have ht : submoduleDef_248 t ∈ D.cen U := h.core_arithmetic_eq_lem_13896.1.1
  have hcs : ∀ s ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U, ∀ w ∈ D.cen U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    submodule_matrix_iff_lem_30.1 (prop_fld_860 ▸ hw) s hs
  have hab : ∀ w ∈ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ∀ w' ∈ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.core_arithmetic_eq_lem_13896.2.2 w hw w' (matrix_linear_iff_lem_660.1 hw').2
  have hy0 : ∀ w ∈ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 w = 0 := fun w hw =>
    h.core_arithmetic_eq_lem_13896.1.2 w (matrix_linear_iff_lem_660.1 hw).1 (by rw [matrix_eq_lem_1910, (matrix_linear_iff_lem_660.1 hw).2, neg_zero])
  set Z := PureShimura.MatrixLinearNs806.matrixLinearDef_916 D (Submodule.span ℚ {submoduleDef_248 t}) ⊥ with IsConvexMeasureExistsPred82
  have h_step_hyp_47952 : ∀ b, b ∈ Z ↔ ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 := by
    intro b
    simp only [IsConvexMeasureExistsPred82, PureShimura.MatrixLinearNs806.matrixLinearDef_916, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb; exact hb _ (Submodule.mem_span_singleton_self _)
    · intro hb x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [matrix_linear_eq_zero_lem_1314, Matrix.smul_mulVec, hb, smul_zero]
  have h_step_hyp_14786 : PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t = PureShimura.MatrixLinearNs806.matrixLinearDef_916 D Z ⊥ := by
    ext b
    simp only [PureShimura.MatrixLinearNs806.matrixLinearDef_916, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb x hx
      rw [matrix_eq_lem_1910, h.core_arithmetic_eq_lem_13896.2.2 b hb x ((h_step_hyp_47952 x).1 hx), neg_zero]
    · intro hb
      refine matrix_linear_iff_lem_660.2 ⟨submodule_matrix_iff_lem_30.2 fun u hu => hb u ((h_step_hyp_47952 u).2 ?_), hb _ ((h_step_hyp_47952 _).2 (matrix_linear_eq_zero_lem_986 _))⟩
      rw [matrix_eq_lem_1910, submodule_matrix_iff_lem_30.1 ht u hu, neg_zero]
  obtain ⟨N₁, h_step_hyp_5098, core_arithmetic_eq_lem_3242⟩ := h.IsSumPrimeExistsPred2.2
  have h_step_hyp_13622 : PureShimura.MatrixLinearNs806.MatrixLinearNs1724 (Submodule.span ℚ {submoduleDef_248 t}) B := Submodule.span_le.2 (Set.singleton_subset_iff.2
    (Submodule.subset_span ⟨Submodule.mem_span_singleton_self _, t, rfl, h.core_arithmetic_eq_lem_13896.2.1⟩))
  have h_step_hyp_43688 : ∀ X, PureShimura.MatrixLinearNs806.MatrixLinearNs1724 (⊥ : MatrixLinearNs1520 D.n) X := fun X => bot_le
  have sZ := ((hc _ B h_step_hyp_13622).2 ⊥ (h_step_hyp_43688 B)).2
  have h_step_hyp_38604 := ((hc Z _ sZ).2 ⊥ (h_step_hyp_43688 _)).2
  rw [← h_step_hyp_14786] at h_step_hyp_38604
  have h_step_hyp_10484 : D.ArtinGaloisNs1668 (PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t) y := ⟨hN.1, fun a ha b hb => by rw [hab a ha b hb]; exact zero_mem _,
    fun x hx => by rw [hy0 x hx]; exact zero_mem _⟩
  obtain ⟨N₂, hN₂, has_deriv_eq_lem_62⟩ := (hc _ _ h_step_hyp_38604).1 y h_step_hyp_10484
  have hPQ : ∀ p ∈ PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U, ∀ q ∈ PureShimura.PolynomialRingsNs606.prod_eq_of_matrix_sum_lem D U t, p ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ q = 0 := by
    intro p hp q hq
    have hd : D.deriv_sum_eq_of_coeff_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) = PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U := ((val_fld_3346 D (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) y).2 (PureShimura.PolynomialRingsNs606.R.submodule_eq_lem_126 hT)).2.1
    rw [← hd] at hp
    refine Submodule.span_induction (p := fun p _ => p ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ q = 0) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      rw [matrix_eq_lem_1636, hcs x (hd ▸ hx) q (matrix_linear_iff_lem_660.1 hq).1, Matrix.mulVec_zero, dotProduct_zero, neg_zero]
    · simp
    · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
    · intro r a _ ha; rw [smul_dotProduct, ha, smul_zero]
  refine ⟨N₁ * N₂, ?_, matrix_linear_prop_lem_346 hPQ core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62⟩
  have hq3 : 3 ≤ B + 2 := by have := core_arithmetic_eq_lem_3242.1; omega
  have aux : ∀ k X : ℕ, X ≤ (B + 2) ^ k → X + 2 ≤ (B + 2) ^ (k + 1) := by
    intro k X hX
    have h1 : 1 ≤ (B + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; nlinarith
  have s1 := aux c ((B + 2) ^ c) le_rfl
  have s2 : ((B + 2) ^ c + 2) ^ c ≤ (B + 2) ^ ((c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left s1 c
  have witt_subspace_eq_lem_2272 := aux _ _ s2
  have witt_subspace_eq_lem_3180 : (((B + 2) ^ c + 2) ^ c + 2) ^ c ≤ (B + 2) ^ (((c + 1) * c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left witt_subspace_eq_lem_2272 c
  calc N₁ * N₂ ≤ (B + 2) * (B + 2) ^ (((c + 1) * c + 1) * c) :=
        Nat.mul_le_mul (by omega) (hN₂.trans witt_subspace_eq_lem_3180)
    _ = (B + 2) ^ (((c + 1) * c + 1) * c + 1) := by rw [pow_succ, mul_comm]
end Gen

theorem IsMatrixLinearEqPred454 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (matrix_linear_le_lem_2338 : PureShimura.MatrixLinearNs806.IsMatrixLinearExistsPred296) : PolynomialRingsNs1888 := by
  intro D
  obtain ⟨c, hc⟩ := matrix_linear_le_lem_2338 D
  refine ⟨((c + 1) * c + 1) * c + 1, fun y U t B h h_le_hyp_10594 => ?_⟩
  have r := matrix_linear_eq_zero_lem_1132 core_arithmetic_le_lem_6338 val_fld_3346 artin_galois_eq_lem_5126 y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, matrix_linear_exists_lem_1252 artin_galois_eq_lem_5126 y U t B h h_le_hyp_10594⟩, matrix_linear_exists_lem_1268 val_fld_3346 artin_galois_eq_lem_5126 c hc y U t B h, r.2.1, r.2.2⟩

theorem matrix_linear_eq_lem_13034 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (matrix_linear_le_lem_2338 : PureShimura.MatrixLinearNs806.IsMatrixLinearExistsPred296) : PolynomialRingsNs1888 := IsMatrixLinearEqPred454 core_arithmetic_le_lem_6338 val_fld_3346 (IsMatrixLinearEqPred868 val_fld_3346) matrix_linear_le_lem_2338

end PureShimura.ArtinGaloisNs896
