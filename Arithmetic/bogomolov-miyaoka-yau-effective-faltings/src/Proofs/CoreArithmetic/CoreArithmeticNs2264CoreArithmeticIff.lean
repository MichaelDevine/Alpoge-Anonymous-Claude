import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace CoreArithmeticNs402

variable {L K : Type} [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K]

theorem core_arithmetic_iff_lem_470 (φ : K ≃ₐ[L] K) (P : Place L K) (x : K) : x ∈ (arithmeticAction φ P).R ↔ φ.symm x ∈ P.R := Iff.rfl

theorem core_arithmetic_eq_lem_24950 (φ ψ : K ≃ₐ[L] K) (P : Place L K) : arithmeticAction (φ * ψ) P = arithmeticAction φ (arithmeticAction ψ P) := by
  apply Place.matrix_linear_eq_lem_12806
  ext x
  rw [core_arithmetic_iff_lem_470, core_arithmetic_iff_lem_470, core_arithmetic_iff_lem_470]
  have : (φ * ψ).symm x = ψ.symm (φ.symm x) := by
    apply (φ * ψ).injective
    simp [AlgEquiv.mul_apply]
  rw [this]

theorem core_arithmetic_eq_lem_248 (P : Place L K) : arithmeticAction 1 P = P := by
  apply Place.matrix_linear_eq_lem_12806
  ext x
  rw [core_arithmetic_iff_lem_470]
  have : (1 : K ≃ₐ[L] K).symm x = x := by
    apply (1 : K ≃ₐ[L] K).injective
    simp
  rw [this]

theorem bij_abs_eq_lem (φ : K ≃ₐ[L] K) (n : ℕ) : arithmeticAction (φ ^ n) = (arithmeticAction φ)^[n] := by
  induction n with
  | zero => funext P; simp only [pow_zero, Function.iterate_zero, id_eq]; exact core_arithmetic_eq_lem_248 P
  | succ n ih => funext P; rw [pow_succ, core_arithmetic_eq_lem_24950, ih, Function.iterate_succ_apply]

theorem convex_measure_eq_of_bij_lem (φ : K ≃ₐ[L] K) : Function.Bijective (arithmeticAction φ) :=
  Function.bijective_iff_has_inverse.2 ⟨arithmeticAction φ⁻¹, fun P => by rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248],
    fun P => by rw [← core_arithmetic_eq_lem_24950, mul_inv_cancel, core_arithmetic_eq_lem_248]⟩

theorem core_arithmetic_lt_lem_182 (φ : K ≃ₐ[L] K) (hφ : IsOfFinOrder φ) (P : Place L K) :
    0 < convex_measure_exists_lem_240 φ P ∧ convex_measure_exists_lem_240 φ P ∣ orderOf φ := by
  have hp : Function.IsPeriodicPt (arithmeticAction φ) (orderOf φ) P := by
    show (arithmeticAction φ)^[orderOf φ] P = P
    rw [← bij_abs_eq_lem, pow_orderOf_eq_one, core_arithmetic_eq_lem_248]
  exact ⟨hp.minimalPeriod_pos hφ.orderOf_pos, hp.minimalPeriod_dvd⟩

theorem core_arithmetic_eq_lem_22726 (X : Frame L K) (φ : K ≃ₐ[L] K) (q : K) : pull X φ q = φ q * X.D (φ X.x) ^ 2 := rfl

theorem zmod_le_lem_52 (X : Frame L K) : pull X 1 = 1 := by
  apply LinearMap.ext; intro f
  rw [core_arithmetic_eq_lem_22726, AlgEquiv.one_apply, AlgEquiv.one_apply, X.hD, one_pow, mul_one, Module.End.one_apply]

theorem combinatorics_graph_eq_of_zmod_lem_120 (h_mem_hyp_3354 : CombinatoricsGraphNs26) (X : Frame L K) (φ ψ : K ≃ₐ[L] K) :
    pull X (φ * ψ) = pull X φ * pull X ψ := by
  apply LinearMap.ext; intro f
  rw [Module.End.mul_apply, core_arithmetic_eq_lem_22726, core_arithmetic_eq_lem_22726, core_arithmetic_eq_lem_22726, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    map_mul, map_pow, (h_mem_hyp_3354 L K K X X φ).2.1 (ψ X.x)]
  ring

theorem abs_eq_lem_1522 (h_mem_hyp_3354 : CombinatoricsGraphNs26) (X : Frame L K) (φ : K ≃ₐ[L] K) (n : ℕ) : pull X (φ ^ n) = pull X φ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact zmod_le_lem_52 X
  | succ n ih => rw [pow_succ, pow_succ, combinatorics_graph_eq_of_zmod_lem_120 h_mem_hyp_3354, ih]

theorem mvpoly_poly_eq_lem_4 (hC : LinearRecurrenceNs64) (φ : K ≃ₐ[L] K) (P : Place L K) (f : K) :
    (arithmeticAction φ P).nat_deg_exists_lem (φ f) = P.nat_deg_exists_lem f ∧ (arithmeticAction φ P).val (φ f) = P.val f :=
  hC.val_fld_4910 L K K ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem polynomial_rings_exists_lem (hC : LinearRecurrenceNs64) (φ : K ≃ₐ[L] K) (P : Place L K) (h : arithmeticAction φ P = P) (f : K) :
    P.nat_deg_exists_lem (φ f) = P.nat_deg_exists_lem f ∧ P.val (φ f) = P.val f := by
  have := mvpoly_poly_eq_lem_4 hC φ P f
  rw [h] at this
  exact this

theorem core_arithmetic_ne_zero_lem_226 (hC : LinearRecurrenceNs64) (P : Place L K) : IsAbsExistsPred256 1 P = 1 := by
  unfold IsAbsExistsPred256
  rw [AlgEquiv.one_apply, div_self (P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306), P.tensor_liouville_eq_zero_lem_2 hC]

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem sum_eq_lem_26 (hC : LinearRecurrenceNs64) (φ : K ≃ₐ[L] K) (P : Place L K) (h : arithmeticAction φ P = P) (f : K) (hf : f ≠ 0) :
    P.nat_deg_exists_lem (φ f / f) = 0 ∧ P.val (φ f / f) = IsAbsExistsPred256 φ P ^ P.nat_deg_exists_lem f := by
  have hM := hC.val_eq_lem_308
  refine ⟨by rw [P.sum_prod_ne_zero_lem_10 hM (inj φ f hf) hf, (polynomial_rings_exists_lem hC φ P h f).1, sub_self], ?_⟩
  have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  obtain ⟨m, hm⟩ : ∃ m, m = P.nat_deg_exists_lem f := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨u, hu⟩ : ∃ u, u = f * P.polynomial_rings_exists_lem_18 ^ (-m) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero hf (zpow_ne_zero _ h_step_hyp_21172)
  have finrank_le_lem_38 : P.nat_deg_exists_lem u = 0 := by
    rw [hu, hM L K P _ _ hf (zpow_ne_zero _ h_step_hyp_21172), P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz, hm]; ring
  have hfu : f = u * P.polynomial_rings_exists_lem_18 ^ m := by
    rw [hu, mul_assoc, ← zpow_add₀ h_step_hyp_21172, neg_add_cancel, zpow_zero, mul_one]
  have h_step_hyp_53272 := inj φ _ h_step_hyp_21172
  have hs0 : φ P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18 ≠ 0 := div_ne_zero h_step_hyp_53272 h_step_hyp_21172
  have ha : P.nat_deg_exists_lem (φ P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18) = 0 := by
    rw [P.sum_prod_ne_zero_lem_10 hM h_step_hyp_53272 h_step_hyp_21172, (polynomial_rings_exists_lem hC φ P h _).1, sub_self]
  have hb : P.nat_deg_exists_lem (φ u / u) = 0 := by rw [P.sum_prod_ne_zero_lem_10 hM (inj φ _ hu0) hu0, (polynomial_rings_exists_lem hC φ P h _).1, sub_self]
  have coreArithmeticDef_2274 : φ f / f = φ u / u * (φ P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18) ^ m := by
    rw [hfu, map_mul, map_zpow₀, div_zpow]
    have := inj φ _ hu0
    field_simp
  have hvb : P.val (φ u / u) = 1 := by
    rw [P.polynomial_rings_mem_lem_6 hC (Or.inr ((polynomial_rings_exists_lem hC φ P h u).1.trans finrank_le_lem_38).ge) hu0 finrank_le_lem_38, (polynomial_rings_exists_lem hC φ P h u).2]
    exact div_self ((P.core_arithmetic_iff_lem_16 hC hu0 (Or.inr finrank_le_lem_38.ge)).2 finrank_le_lem_38)
  have h_coeff_ne_hyp : P.nat_deg_exists_lem ((φ P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18) ^ m) = 0 := by rw [P.artin_galois_eq_zero_lem_668 hM hs0, ha, mul_zero]
  rw [coreArithmeticDef_2274, P.artin_galois_mem_lem_24 hM hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (Or.inr hb.ge) (Or.inr h_coeff_ne_hyp.ge), hvb, one_mul,
    P.val_lt_lem_6 hC hs0 ha]
  rfl

theorem coreArithmeticDef_14 (hC : LinearRecurrenceNs64) (h_mem_hyp_3354 : CombinatoricsGraphNs26) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : Place L K)
    (h : arithmeticAction φ P = P) (q : K) (hq : q ≠ 0) :
    P.nat_deg_exists_lem (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = IsAbsExistsPred256 φ P ^ (P.nat_deg_exists_lem q + 2 * X.K P + 2) := by
  have hM := hC.val_eq_lem_308
  have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  obtain ⟨hDz, hK⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz
  have hu : P.nat_deg_exists_lem (φ P.polynomial_rings_exists_lem_18) = 1 := (polynomial_rings_exists_lem hC φ P h _).1.trans hz
  have hu0 := inj φ _ h_step_hyp_21172
  obtain ⟨h_step_hyp_36800, hK'⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hu
  have hc := (h_mem_hyp_3354 L K K X X φ).1
  have h_eq_hyp_2378 := (h_mem_hyp_3354 L K K X X φ).2.1 P.polynomial_rings_exists_lem_18
  have h_eq_hyp_434 := inj φ _ hDz
  obtain ⟨s, hs⟩ : ∃ s, s = X.D (φ P.polynomial_rings_exists_lem_18) / φ P.polynomial_rings_exists_lem_18 * P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18 := ⟨_, rfl⟩
  have ha0 : X.D (φ P.polynomial_rings_exists_lem_18) / φ P.polynomial_rings_exists_lem_18 ≠ 0 := div_ne_zero h_step_hyp_36800 hu0
  have hs0 : s ≠ 0 := by rw [hs]; exact div_ne_zero (mul_ne_zero ha0 h_step_hyp_21172) hDz
  have primeSpectrumIdealDef_6 : P.nat_deg_exists_lem s = 0 := by
    rw [hs, P.sum_prod_ne_zero_lem_10 hM (mul_ne_zero ha0 h_step_hyp_21172) hDz, hM L K P _ _ ha0 h_step_hyp_21172, P.sum_prod_ne_zero_lem_10 hM h_step_hyp_36800 hu0, hz, hu]
    linarith [hK, hK']
  have h_step_hyp_54514 := hC.val_fld_2478 L K X P (φ P.polynomial_rings_exists_lem_18) hu0
  rw [hu, Int.cast_one] at h_step_hyp_54514
  have IsSumExistsPred28 : P.suppSumProdDef (-(X.K P) - 1) (X.D (φ P.polynomial_rings_exists_lem_18) / φ P.polynomial_rings_exists_lem_18) := by
    rw [P.matrix_linear_iff_lem_570 ha0, P.sum_prod_ne_zero_lem_10 hM h_step_hyp_36800 hu0, hu, hK']
    linarith
  have h_step_hyp_29408 := hC.val_fld_2530 L K X P P.polynomial_rings_exists_lem_18 _ hz IsSumExistsPred28
  have hvs : P.val s = 1 := by rw [hs, ← h_step_hyp_29408, h_step_hyp_54514]
  have hw0 : (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero h_step_hyp_21172 hDz)
  have core_arithmetic_eq_zero_lem_46 : q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2 ≠ 0 := mul_ne_zero hq hw0
  obtain ⟨ho, core_arithmetic_eq_lem_15176⟩ := sum_eq_lem_26 hC φ P h _ core_arithmetic_eq_zero_lem_46
  have h_step_hyp_24966 : P.nat_deg_exists_lem (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2) = P.nat_deg_exists_lem q + 2 * X.K P + 2 := by
    rw [hM L K P _ _ hq hw0, P.artin_galois_eq_lem_18 hM (div_ne_zero h_step_hyp_21172 hDz), P.sum_prod_ne_zero_lem_10 hM h_step_hyp_21172 hDz, hz, hK]
    push_cast; ring
  have coreArithmeticDef_2274 : pull X φ q / q =
      φ (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2) / (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2) * s ^ 2 := by
    rw [core_arithmetic_eq_lem_22726, hs, map_mul, map_pow, map_div₀, h_eq_hyp_2378]
    field_simp
    try ring
  have det_eq_lem_132 : P.nat_deg_exists_lem (s ^ 2) = 0 := by rw [P.artin_galois_eq_lem_18 hM hs0, primeSpectrumIdealDef_6, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [coreArithmeticDef_2274, hM L K P _ _ (div_ne_zero (inj φ _ core_arithmetic_eq_zero_lem_46) core_arithmetic_eq_zero_lem_46) (pow_ne_zero _ hs0), ho, det_eq_lem_132, add_zero]
  · rw [coreArithmeticDef_2274, P.artin_galois_mem_lem_24 hM hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (Or.inr ho.ge) (Or.inr det_eq_lem_132.ge), core_arithmetic_eq_lem_15176,
      P.artin_galois_eq_zero_lem_8 hC (Or.inr primeSpectrumIdealDef_6.ge), hvs, one_pow, mul_one, h_step_hyp_24966]

theorem coreArithmeticDef_2204 (hC : LinearRecurrenceNs64) (φ ψ : K ≃ₐ[L] K) (P : Place L K) (h : arithmeticAction φ P = P) (h' : arithmeticAction ψ P = P) :
    IsAbsExistsPred256 (φ * ψ) P = IsAbsExistsPred256 φ P * IsAbsExistsPred256 ψ P := by
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  have hu0 := inj φ _ h_step_hyp_21172
  have ho := (sum_eq_lem_26 hC ψ P h' P.polynomial_rings_exists_lem_18 h_step_hyp_21172).1
  have matrix_eq_lem_2288 := polynomial_rings_exists_lem hC φ P h (ψ P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18)
  have coreArithmeticDef_2274 : (φ * ψ) P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18 = φ (ψ P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18) * (φ P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18) := by
    rw [AlgEquiv.mul_apply, map_div₀]
    field_simp
  have hb : P.nat_deg_exists_lem (φ P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18) = 0 := (sum_eq_lem_26 hC φ P h _ h_step_hyp_21172).1
  unfold IsAbsExistsPred256
  rw [coreArithmeticDef_2274, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (Or.inr (matrix_eq_lem_2288.1.trans ho).ge) (Or.inr hb.ge),
    matrix_eq_lem_2288.2, mul_comm]

end CoreArithmeticNs402

theorem core_arithmetic_eq_lem_13152 : IsMatrixLinearEqPred1336 := by
  intro hC h_mem_hyp_3354 L K _ _ _ _ X
  exact ⟨fun P => ⟨CoreArithmeticNs402.core_arithmetic_eq_lem_248 P, CoreArithmeticNs402.core_arithmetic_ne_zero_lem_226 hC P⟩, CoreArithmeticNs402.zmod_le_lem_52 X, fun φ ψ =>
    ⟨CoreArithmeticNs402.core_arithmetic_eq_lem_24950 φ ψ, CoreArithmeticNs402.combinatorics_graph_eq_of_zmod_lem_120 h_mem_hyp_3354 X φ ψ, fun n => ⟨CoreArithmeticNs402.bij_abs_eq_lem φ n, CoreArithmeticNs402.abs_eq_lem_1522 h_mem_hyp_3354 X φ n⟩,
      CoreArithmeticNs402.convex_measure_eq_of_bij_lem φ, CoreArithmeticNs402.mvpoly_poly_eq_lem_4 hC φ, fun hφ P => CoreArithmeticNs402.core_arithmetic_lt_lem_182 φ hφ P,
      fun P h => ⟨CoreArithmeticNs402.sum_eq_lem_26 hC φ P h, CoreArithmeticNs402.coreArithmeticDef_14 hC h_mem_hyp_3354 X φ P h, CoreArithmeticNs402.coreArithmeticDef_2204 hC φ ψ P h⟩⟩⟩

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
