import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_23604 : IsMatrixLinearEqPred1486 := by
  intro T hI hm L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs hM'
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  refine ⟨fun β => ?_, fun e a ha => ?_⟩
  · refine congrArg₂ (· / ·) ?_ (congrArg X.D (hs.core_arithmetic_eq_lem_15082 β))
    by_cases h : β ∈ S.convexMeasureDef_14
    · exact ((if_pos ((hs.nodes.1 β).mpr h)).trans (hs.core_arithmetic_eq_lem_15082 β)).trans (if_pos h).symm
    · exact (if_neg (mt (hs.nodes.1 β).mp h)).trans (if_neg h).symm
  have n1 := (hE _ e.2).1
  have polynomial_rings_not_lem_24 := (hs.nodes.1 _).mpr n1
  obtain ⟨-, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, -⟩ := hI L Ω F t₀ hB X b _ _ hM' (S.core_arithmetic_eq_lem_15082 C e.1)
  have op : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C e.1) = S.coreArithmeticDef_18 C e none := I.head e
  have mvpolyPolyDef_720 := (hc e).sum_mem_of_ideal_lem_10.2 n1
  have IsCoreArithmeticLtPred24 : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt mvpolyPolyDef_720).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp IsCoreArithmeticLtPred24
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have x0 : M.par e.1 ≠ 0 := fun h => by simpa [h] using (T.loc.coord L Ω F t₀ hB X b S M hM e.1).2.2.1
  have polynomialRingsDef_452 : (M.matrix_linear_eq_lem_220 I sp p).par (S.core_arithmetic_eq_lem_15082 C e.1) = M.par e.1 := hs.core_arithmetic_eq_lem_15082 _
  have polynomial_rings_eq_of_mvpoly_poly_lem_1356 : (M.matrix_linear_eq_lem_220 I sp p).par (I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C e.1)) = algebraMap Ω F (c e.1) / M.par e.1 := by
    rw [op]
    exact (hs.inf e).trans (by rw [(hc e).coord, inv_div])
  have polynomial_rings_eq_lem_2610 : (M.matrix_linear_eq_lem_220 I sp p).v (I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C e.1)).1 = (C e).m := by rw [op]; rfl
  have sub : ∀ a ∈ M.CoreArithmeticNs16 e.1, a ∈ (M.matrix_linear_eq_lem_220 I sp p).ring hC (S.core_arithmetic_eq_lem_15082 C e.1) := fun a h =>
    ⟨fun x hx => h.1 x ((hs.cut e none x).mp (op ▸ (M.matrix_linear_eq_lem_220 I sp p).core_arithmetic_iff_lem_572.mpr hx)).1, h.2.1,
      polynomial_rings_eq_lem_2610 ▸ (hc e).mid.2 a h⟩
  have cs : ∀ e₀, b.1 e₀ ≤ b.1 (c e.1) → algebraMap Ω F (e₀ / c e.1) ∈ (M.matrix_linear_eq_lem_220 I sp p).ring hC (S.core_arithmetic_eq_lem_15082 C e.1) :=
    fun e₀ h => (M.matrix_linear_eq_lem_220 I sp p).core_arithmetic_mem_lem_1034 hC hM'.toCoreArithmeticNs1792 _ (by
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le)
  have up : ∀ a, IsMatrixLinearExistsPred226 M e.1 a → IsMatrixLinearExistsPred226 (M.matrix_linear_eq_lem_220 I sp p) (S.core_arithmetic_eq_lem_15082 C e.1) a := by
    rintro _ ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩
    obtain ⟨d, -, -, d2⟩ := (hM.par e.1).2.2 n1
    have d3 := congrArg (M.v (S.matrix_linear_eq_lem_3368 e.1).1) d2
    rw [map_mul, (T.loc.coord L Ω F t₀ hB X b S M hM _).2.2.1, mul_one, hM.ext] at d3
    refine ⟨u, sub u hu, _, mul_mem (cs d (d3 ▸ mvpolyPolyDef_720.le)) (sub v core_arithmetic_eq_lem_15176), ?_⟩
    rw [polynomialRingsDef_452, polynomial_rings_eq_of_mvpoly_poly_lem_1356, map_div₀, ← d2]
    field_simp
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := hm L Ω F t₀ hB X b _ _ hM' _ polynomial_rings_not_lem_24
  have matrix_linear_le_lem_368 : ∀ e₀, b.1 e₀ ≤ 1 → (IsMatrixLinearExistsPred226 (M.matrix_linear_eq_lem_220 I sp p) (S.core_arithmetic_eq_lem_15082 C e.1) (algebraMap Ω F e₀) ↔ b.1 e₀ ≤ b.1 (c e.1)) :=
    fun e₀ h => by
    have := (hc e).mid.1.combinatorics_graph_eq_lem_3662 c0 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at this
    rw [(sqrtNormIntegralDef _ ((M.matrix_linear_eq_lem_220 I sp p).core_arithmetic_mem_lem_1034 hC hM'.toCoreArithmeticNs1792 _ h)).2, polynomialRingsDef_452, polynomial_rings_eq_lem_2610, this, Algebra.algebraMap_eq_smul_one,
      map_smul, l1, smul_eq_mul, mul_one]
  constructor
  · intro h
    obtain ⟨e₀, h0, u, hu, v, core_arithmetic_eq_lem_15176, e1⟩ := (T.loc.split L Ω F t₀ hB X b S M hM e.1).2 a ha
    have h2 : IsMatrixLinearExistsPred226 M e.1 (a - algebraMap Ω F e₀) := ⟨u, hu, v, core_arithmetic_eq_lem_15176, by rw [e1]; ring⟩
    refine ⟨e₀, (matrix_linear_le_lem_368 e₀ h0).mp ?_, h2⟩
    convert mvpolyPolyDef_950 _ _ h (core_arithmetic_eq_lem_9840 _ (neg_mem (one_mem ((M.matrix_linear_eq_lem_220 I sp p).ring hC _))) _ (up _ h2)) using 1
    ring
  · rintro ⟨e₀, h0, h⟩
    simpa using mvpolyPolyDef_950 _ _ (up _ h) ((matrix_linear_le_lem_368 e₀ (h0.trans (hc e).sum_mem_of_ideal_lem_10.1.le)).mpr h0)

end Arithmetic2.Parshin.Loc
