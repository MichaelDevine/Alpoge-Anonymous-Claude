import Proofs.ArtinGalois.LLogHeightFinrank
import Proofs.CoreArithmetic.CoreArithmeticNs20CoreArithmeticLe
import Proofs.ArtinGalois.PolynomialRingsNs556Lift
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C Set Module

namespace ProjectiveVarieties.L

theorem polynomial_rings_eq_lem_1982 : PolynomialRingsStruct340 → IsLogHeightFinrankLePred10 := by
  intro o
  obtain ⟨q, matrix_linear_prop_of_prime_lem_26, hq⟩ := o.val_fld_438
  have ad := fun {f g} a b => ((o.val_fld_2690 f g).2 a b).1
  refine ⟨fun s => (s + 2) * (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) + q (s + 1) * s + (q (s + 1) + (s + 1 + 1)),
    ad (C.PolynomialRingsNs556.computable_eq_lem_48 o.val_fld_2690 matrix_linear_prop_of_prime_lem_26) (ad (matrix_linear_prop_of_prime_lem_26.comp Computable.succ) (Computable.succ.comp Computable.succ)), ?_⟩
  rintro s N n d k T p K J _ _ _ φ G y τ B l b ⟨lin_indep_exists_lem, R₀, _, _, x₀, h_step_hyp_28020, -, polynomial_rings_eq_lem_2166, -⟩ ⟨e, -, χ, a, f, prop_fld_28, hχ, ha, hf, h, h'⟩ hτ
  obtain ⟨A, rfl⟩ : ∃ A : Algebra K ℂ, @algebraMap K ℂ _ _ A = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨L, a', f', fd, dg, rfl, rfl⟩ := C.PolynomialRingsNs556.finrank_exists_of_card_abs_lem (s := s + 2) ⟨by omega, by omega, by omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega⟩
    (fun i => (ha i).2) hf
  obtain ⟨χ', rfl, h_eq_hyp_5502, norm_le_lem_1006⟩ := C.PolynomialRingsNs556.coeff_tot_deg_le_of_abs_lem o.val_fld_1402 hχ
  have sum_exists_of_lin_indep_lem := NumberField.of_module_finite K L
  obtain ⟨⟨R, _, _, j, li⟩, up⟩ := (o.val_fld_4734 N d K R₀ J G x₀ lin_indep_exists_lem.1 h_step_hyp_28020).2.2.2 L (algebraMap K L)
  obtain ⟨polynomial_rings_eq_lem_4404, -⟩ := up R j polynomial_rings_eq_lem_2166 li
  obtain ⟨g₁, -, -, g₂⟩ := (o.gen N K J G).2.2.2 L (algebraMap K L)
  have prop_fld_1548 := g₂ n d 0 0 lin_indep_exists_lem
  have mm : ∀ (M : ℕ) (P : CombinatoricsGraphNs8 M K), map (algebraMap K ℂ) P = map (algebraMap L ℂ) (map (algebraMap K L) P) := fun M P => by
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  have matrix_det_ne_zero_of_lin_indep_lem_4 : complexAnalyticDef_134 (algebraMap K ℂ) G = complexAnalyticDef_134 (algebraMap L ℂ) (complexAnalyticDef_134 (algebraMap K L) G) := funext fun i => mm N (G i)
  have ev : ∀ (M : ℕ) (P : CombinatoricsGraphNs8 M L) (u : Fin M → ℂ), eval u (map (algebraMap L ℂ) P) = aeval u P := fun M P u => eval_map _ u P
  rw [matrix_det_ne_zero_of_lin_indep_lem_4] at h h'
  rw [mm] at h
  simp only [ev] at h h'
  have on : ArtinGaloisNs2186 (gen (complexAnalyticDef_134 (algebraMap K L) G)) (algebraMap L R) (j ∘ x₀) := (o.val_fld_4734 N d L R J _ _ prop_fld_1548.1 polynomial_rings_eq_lem_4404).1.1
  obtain ⟨t, t₁, t₂⟩ := C.PolynomialRingsNs556.artin_galois_prop_of_mvpoly_poly_lem_186 (a := a') (fun i => (ha i).1.of_map (algebraMap L ℂ).injective) polynomial_rings_eq_lem_4404.1.1 polynomial_rings_eq_lem_4404.2
    (fun H u => (((o.sat N L _).2.2.2.1 R _ _).1.2 on).2 H ((C.PolynomialRingsNs556.matrix_det_eq_lem_252 o.toCoreArithmeticNs14 prop_fld_1548.2.1 H).2 u)) (fun H m u z => (C.PolynomialRingsNs556.matrix_det_eq_lem_252 o.toCoreArithmeticNs14 prop_fld_1548.2.1 H).1 ((polynomial_rings_eq_lem_4404.1.2 H m u).2 z)) h h'
  have pos : 0 < (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) := Nat.pow_pos (by omega)
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  beta_reduce
  generalize (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) = E at pos dg ⊢
  have coreArithmeticDef_222 : E ≤ (s + 2) * E := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨L, R, inferInstance, sum_exists_of_lin_indep_lem, inferInstance, inferInstance, inferInstance, j ∘ x₀, t, χ', ?_, ⟨fun H m u => ?_, polynomial_rings_eq_lem_4404.2⟩, t₁,
    fun z => prop_fld_28 (by rw [z, map_zero]), t₂, h_eq_hyp_5502.trans ((CoreArithmeticNs20.core_arithmetic_le_lem r2 k).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun α => (C.PolynomialRingsNs556.abelian_heights_le_lem_14 (A := 0) (s := s + finrank ℚ K) (by omega) b hτ (hq (s + 1) (k + 1) p K τ _ (by omega) (norm_le_lem_1006 α))).trans
      (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans b))⟩
  · exact (finrank_mul_finrank ℚ K L).ge.trans ((CoreArithmeticNs20.core_arithmetic_le_lem_90 (CoreArithmeticNs20.core_arithmetic_le_lem_14 _) (dg.trans (CoreArithmeticNs20.core_arithmetic_le_lem r2 E))).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [← (o.field N K L _).2.1, ← g₁]
    exact polynomial_rings_eq_lem_4404.1.2 H m u
  · rw [zero_add]
    exact_mod_cast (CoreArithmeticNs20.core_arithmetic_le_lem_90 (CoreArithmeticNs20.core_arithmetic_le_lem r2 _) (CoreArithmeticNs20.ad r2 (CoreArithmeticNs20.core_arithmetic_le_lem r2 s) (CoreArithmeticNs20.core_arithmetic_le_lem_14 _))).trans (Nat.pow_le_pow_right (by omega) (by omega))

end ProjectiveVarieties.L
