import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.ArtinGalois.ArtinGaloisNs642CoreArithmeticEq
import Proofs.SchemesCurves.CoreArithmeticNs3002RelSumExists6
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs642
open MvPolynomial IntermediateField Set
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)

theorem norm_lt_of_prime_lem (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (ideal_prime_eq_lem_30 : UniformPoints2.IsMvpolyPolyIdealIffPred24) : UniformPoints2.IsValIffPred16 := by
  intro k K _ _ _ _ fg σ _ _ u D polynomial_rings_iff_lem_218 ac m m0 f matrix_linear_eq_lem_8260
  obtain ⟨O, IsConvexMeasureLePred102, sum_le_lem_288⟩ : ∃ O, UniformBounds.MatrixLinearRingNs4 k O ∧ ¬ UniformBounds.ArtinGaloisNs1958 D O m f 1 := by
    by_contra n
    exact matrix_linear_eq_lem_8260 fun O d => by_contra fun a => n ⟨O, d, a⟩
  obtain ⟨-, a2, a3⟩ := val_exists_lem_172 k K fg σ u D polynomial_rings_iff_lem_218 O IsConvexMeasureLePred102
  obtain ⟨w, i, val_iff_lem_160, un⟩ := (val_iff_lem_404 k K fg σ u D polynomial_rings_iff_lem_218 O IsConvexMeasureLePred102).resolve_left fun h => sum_le_lem_288 (by
    clear sum_le_lem_288 matrix_linear_eq_lem_8260
    induction m, m0 using Nat.le_induction with
    | base => exact h f
    | succ n _ ih => simpa only [mul_one] using (a3 _ _ _ ih).2.1 _ _ _ (h 1))
  rw [a2 w i m f 1 val_iff_lem_160 un, one_mul] at sum_le_lem_288
  obtain ⟨⟨D', h_step_hyp_38630, -⟩, ch⟩ := matrixLinearDef_1116 k K fg σ w val_iff_lem_160.1
  have mvpolyPolyDef_950 : IsDerivExistsPred14 D w * IsDerivExistsPred14 D' u = 1 := ((ch u D polynomial_rings_iff_lem_218).2 D' h_step_hyp_38630 u).symm.trans (UniformBounds.CoreArithmeticNs3002.matrix_det_eq_lem_280 polynomial_rings_iff_lem_218.dual)
  have g1 : f * IsDerivExistsPred14 D' u ^ m ∉ O := fun o => sum_le_lem_288 (by
    have : f = f * IsDerivExistsPred14 D' u ^ m * IsDerivExistsPred14 D w ^ m := by rw [mul_assoc, ← mul_pow, mul_comm (IsDerivExistsPred14 D' u), mvpolyPolyDef_950, one_pow, mul_one]
    rw [this, map_mul, map_pow]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 o))
  generalize hg : f * IsDerivExistsPred14 D' u ^ m = g at g1
  have matrixLinearDef_936 : g ≠ 0 := fun z => g1 (z ▸ zero_mem O)
  have g2 : (w i * g)⁻¹ ∈ O := by
    have := un.2.2 g⁻¹ (by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 g1)))
    rw [← O.valuation_le_one_iff, mul_inv, mul_comm, ← div_eq_mul_inv, map_div₀]
    exact div_le_one_of_le₀ this zero_le
  obtain ⟨θ, χ₀, top, mvpolyPolyDef_182, e0, c0, d0⟩ := (polynomial_rings_eq_zero_of_inj_lem_4 k K fg σ O w i val_iff_lem_160).2 un
  let η : Option σ → K := fun o => o.elim θ w
  have matrixMatrixDef_222 : ∀ a : adjoin k (range w), algebraMap _ K a ∈ O → algebraMap _ K a ∈ ArtinGaloisNs3170 k O (η ∘ some) := fun a => absZmodZmodDef_6 val_iff_lem_160.2.1 val_iff_lem_160.2.2 un.1 a a.2
  have mem : ∀ P : MvPolynomial (Option σ) k, aeval η P ∈ O := mvpoly_poly_val_exists_lem_10 IsConvexMeasureLePred102.2 fun o => by
    cases o
    exacts [linear_recurrence_mem_of_coeff_val_lem O mvpolyPolyDef_182 e0 c0, UniformBounds.CoreArithmeticNs3002.val_mem_lem_6 val_iff_lem_160.2.1 val_iff_lem_160.2.2 _]
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := core_arithmetic_eq_lem_236 O θ χ₀ (ArtinGaloisNs3170 k O η) mvpolyPolyDef_182 e0 c0 d0 (fun a o => by
    obtain ⟨P, Q, v, e⟩ := matrixMatrixDef_222 a o
    exact ⟨rename some P, rename some Q, by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩)
    ⟨X none, 1, by rw [map_one, map_one], by rw [map_one, one_mul, aeval_X]; rfl⟩ _ (top.ge mem_top) g2
  obtain ⟨A, B, core_arithmetic_le_lem_4344, eA⟩ := artin_galois_mem_of_val_lem_8 s1 s2 witt_subspace_eq_lem_2272
  obtain ⟨ψ, Q, h_step_hyp_5248, e1, d1⟩ := mvpoly_poly_card_le_lem_2 η χ₀ fun n => matrixMatrixDef_222 _ (c0 n)
  have e2 : aeval η ψ = 0 := e1.trans (mul_eq_zero_of_right _ e0)
  have d2 : O.valuation (aeval η (pderiv none ψ)) = 1 := by
    rw [d1, map_mul, h_step_hyp_5248, one_mul]
    exact d0
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := (ideal_prime_eq_lem_30 k K σ).2 η val_iff_lem_160.1.1
  obtain ⟨χ, prop_fld_28, ir⟩ := core_arithmetic_le_lem_2850 fun z => by
    rw [(Submodule.eq_bot_iff _).1 z ψ (RingHom.mem_ker.2 e2), map_zero, map_zero, map_zero] at d2
    exact zero_ne_one d2
  obtain ⟨ρ, rfl⟩ := Ideal.mem_span_singleton.1 ((core_arithmetic_le_lem_4728 χ prop_fld_28 ir).le (RingHom.mem_ker.2 e2))
  have h_cont_hyp_200 : aeval η χ = 0 := RingHom.mem_ker.1 prop_fld_28
  rw [pderiv_mul, map_add, map_mul _ χ, h_cont_hyp_200, zero_mul, add_zero] at d2
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := matrix_linear_eq_lem_3254 mem (G := pderiv none χ * ρ * B) (by rw [map_mul, map_mul, d2, core_arithmetic_le_lem_4344, one_mul])
  rw [map_mul, map_mul] at witt_subspace_eq_lem_336
  refine ⟨η, q, χ, A, B, i, D', ?_, h_step_hyp_38630, ir, h_cont_hyp_200, core_arithmetic_exists_lem_182 χ (by rw [h_cont_hyp_200, map_zero]; exact zero_lt_one), left_ne_zero_of_mul (left_ne_zero_of_mul witt_subspace_eq_lem_336), right_ne_zero_of_mul witt_subspace_eq_lem_336,
    (eval_X _).symm.trans (core_arithmetic_exists_lem_182 (X (some i)) (by rw [aeval_X]; exact val_iff_lem_160.2.1)), ?_⟩
  · have : range η = range w ∪ {θ} := by
      rw [Option.range_eq, union_singleton]
      rfl
    rw [this, ← adjoin_adjoin_left, top]
    rfl
  · rw [mul_assoc, hg, eA]
    change _ = w i * _ * _
    field_simp [un.1, matrixLinearDef_936]
end UniformPoints2.ArtinGaloisNs642
