import Proofs.CoreArithmetic.LevelSevenCoreArithmeticLtPart2

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem combinatorics_graph_eq_lem_2668 [IsAlgClosed K] [CharZero K] (hA : IsCombinatoricsGraphLtPred28) (hL : Loc) {v : Fin 4 → F} (s : CoreArithmeticOneNs D v) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : ConvexMeasureNs14 2 w δ) (fr : CombinatoricsGraphStruct30 w δ q) (abelianHeightsDef_526 : IsIdealSumIdealFrequentlyPred D w δ q v 0)
    (r1 : IsIdealSumIdealFrequentlyPred D w δ q v 1) (o : CoreArithmeticNs2670 w v) :
    (w (linearRecurrenceDef D v 0 1 3) * w (linearRecurrenceDef D v 1 3 3)) ^ 7 = PolynomialRingsNs1248 D w δ v ∧ w (linearRecurrenceDef D v 0 3 3) = w (linearRecurrenceDef D v 1 3 3) := by
  have IsMatrixSumEqPred2 := hL.2.1 K F D v s w δ q h2 ap fr
  have convexMeasureDef_106 := (o.tensor_liouville_prop_lem_2 s).2
  have a := hA hL K F D v s w δ q h2 ap fr (convexMeasureDef_106 ▸ o.1) (convexMeasureDef_106 ▸ o.2) abelianHeightsDef_526
  have b := hA hL K F D _ (s.combinatoricsGraphDef_24 (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [combinatorics_graph_eq_lem_5604, ← convexMeasureDef_106]; exact o.2)
    (by rw [combinatorics_graph_eq_lem_5604, ← convexMeasureDef_106]; exact o.1) ((combinatorics_graph_iff_lem_116 _ (IsMatrixSumEqPred2.2.1 _) 0).2 r1)
  rw [combinatorics_graph_eq_lem_1326, combinatorics_graph_eq_lem_1326, IsMatrixSumEqPred2.2.1, ← a] at b
  change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
  rw [core_arithmetic_eq_lem_15674 w s.ne 1 0] at b
  simp only [core_arithmetic_eq_lem_14130 convexMeasureDef_106] at a b
  exact ⟨a, mul_left_cancel₀ (fun z => IsMatrixSumEqPred2.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩

theorem combinatorics_graph_subset_lem_24 (hD : IsCombinatoricsGraphLtPred4) : IsWittSubspaceEqPred636 := by
  rintro ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C ⟨⟨X, hX⟩, ty⟩ σ x0 m combinatoricsGraphDef_342
  have sub : ∀ δ q, sum_eq_lem_2612 D δ u ⊆ combinatoricsGraphDef_446 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, ArtinGaloisNs758 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.prop_fld_2232 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (combinatorics_graph_lt_lem_788 _).1 (C.S x).matrix_linear_eq_lem_1908 h.1
  choose q0 hq using hq
  have schemesCurvesDef_666 := s.combinatoricsGraphDef_24 σ
  have IsMatrixSumEqPred2 := fun x d => hL.2.1 K F D u s _ _ _ ((combinatorics_graph_lt_lem_788 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have sum_le_lem_556 := fun x d k => combinatorics_graph_iff_lem_174 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have s0 := fun x => hL.2.1 K F D u s _ _ _ (combinatorics_graph_lt_lem_788 _).1 (C.S x).matrix_linear_eq_lem_1908 (hq x)
  have MatrixLinearNs766 : X ≠ 0 := hX x0 ▸ (s0 x0).1
  have h_card_subset_hyp_2 : IsPolynomialRingsIffPred48 X = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x0).polynomial_rings_lt_lem_158 _ (C.S x0).δ0 (q0 x0)).1 fun _ _ => Iff.rfl
    rw [← hX x0, g1, (C.S x0).prop_fld_810]
  have zmodDef_180 : ∀ x d, PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) u = X := fun x d => combinatorics_graph_iff_lem_46 (IsMatrixSumEqPred2 x d).1 MatrixLinearNs766
    (hX x ▸ hL.2.2.1 K F D u s _ _ _ (bs x) (hq x) (C.frob x) d) (((ty x).1 d).trans h_card_subset_hyp_2.symm)
  have matrix_linear_exists_lem_470 := fun x d k => (combinatorics_graph_iff_lem_116 σ ((IsMatrixSumEqPred2 x d).2.1 σ) k).2 ((sum_le_lem_556 x d k).2.2 trivial)
  have ArtinGaloisNs220 := fun x d o => combinatorics_graph_eq_lem_2668 (core_arithmetic_eq_lem_8556 hD) hL schemesCurvesDef_666 ((combinatorics_graph_lt_lem_788 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) (matrix_linear_exists_lem_470 x d 0)
    (matrix_linear_exists_lem_470 x d 1) o
  have h_eq_hyp_3476 := fun x => hL.2.1 K F D _ schemesCurvesDef_666 _ _ _ (combinatorics_graph_lt_lem_788 _).1 (C.S x).matrix_linear_eq_lem_1908 (hq x)
  have wittSubspaceDef_596 : ∀ x, PolynomialRingsNs1248 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 (u ∘ σ) = X := fun x => ((s0 x).2.1 σ).trans (hX x)
  have matrix_det_le_of_prod_lem_2 : ∀ x d, PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) (u ∘ σ) = X := fun x d => ((IsMatrixSumEqPred2 x d).2.1 σ).trans (zmodDef_180 x d)
  simp only [matrix_det_le_of_prod_lem_2] at ArtinGaloisNs220
  have sum_prop_of_coeff_lem := fun d => combinatorics_graph_lt_lem_500 s.ne (C.S x0) d σ combinatoricsGraphDef_342
  replace sum_prop_of_coeff_lem := fun d => (sum_prop_of_coeff_lem d).trans_eq (core_arithmetic_eq_lem_16528 _ u σ).symm
  replace combinatoricsGraphDef_342 := combinatoricsGraphDef_342.trans_eq (core_arithmetic_eq_lem_16528 _ u σ).symm
  have h_eq_hyp_1832 := fun e => core_arithmetic_exists_lem_222 s hB C sub e (i := σ 0) (j := σ 1) (σ.injective.ne (by decide))
  have matrix_eq_lem_2602 := fun δ => card_le_lem_556 one_pos (core_arithmetic_lt_lem_350 (D := D) δ u (σ 0) (σ 1))
  have polynomial_rings_exists_of_coeff_lem_6 := fun w => combinatorics_graph_eq_lem_5604 w u σ
  have sumZmodDef_10 := combinatorics_graph_exists_lem_208 s.ne f hB C sub
  have mu := fun δ a => card_le_lem_556 one_pos (combinatorics_graph_mem_lem_4 D δ u (σ a))
  have mvpolyPolyDef_182 := fun δ a b => card_le_lem_556 one_pos (core_arithmetic_mem_lem_1326 (D := D) δ u (σ a) (σ b))
  have polynomial_rings_mem_lem_312 := fun δ a b c => core_arithmetic_mem_lem_864 (D := D) δ s.ne (σ a) (σ b) (σ c)
  have nm := fun i => combinatorics_graph_not_lem_60 s.ne (C.S x0) (i := σ i)
  have matrixLinearDef_580 := fun i j => C.full _ (hB (.inl ⟨σ i, rfl⟩)) _ (hB (.inl ⟨σ j, rfl⟩))
  set v := u ∘ σ
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := schemesCurvesDef_666.core_arithmetic_eq_zero_lem_1008
  have v0 := schemesCurvesDef_666.ne 0; have v1 := schemesCurvesDef_666.ne 1; have v2 := schemesCurvesDef_666.ne 2; have v3 := schemesCurvesDef_666.ne 3
  have h_ne_zero_hyp_1158 := schemesCurvesDef_666.off 0 1 (by decide)
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have back : ∀ x d {a b : F}, (C.S x).w d a = (C.S x).w d b → (C.S x).polynomial_rings_lt_lem_158 a = (C.S x).polynomial_rings_lt_lem_158 b := fun x d _ _ h =>
    le_antisymm (CoreArithmeticNs212.core_arithmetic_iff_lem_812 _ d h.le) (CoreArithmeticNs212.core_arithmetic_iff_lem_812 _ d h.ge)
  have units : ∀ x d, CoreArithmeticNs2670 ((C.S x).w d) v → ¬ CoreArithmeticNs2670 (C.S x).polynomial_rings_lt_lem_158 v → (C.S x).polynomial_rings_lt_lem_158 (v 0) = (C.S x).polynomial_rings_lt_lem_158 (v 1) →
      ∀ i, (C.S x).polynomial_rings_lt_lem_158 (v i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 v := fun x d o n e i => by
    have complexAnalyticDef_128 : (C.S x).polynomial_rings_lt_lem_158 (v 3) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 v := core_arithmetic_iff_lem_402.2 fun j => CoreArithmeticNs212.core_arithmetic_iff_lem_812 _ d (core_arithmetic_iff_lem_402.1 (o.tensor_liouville_prop_lem_2 schemesCurvesDef_666).2 j)
    have abelianHeightsDef_260 : (C.S x).polynomial_rings_lt_lem_158 (v 1) = (C.S x).polynomial_rings_lt_lem_158 (v 3) := le_antisymm (core_arithmetic_iff_lem_402.1 complexAnalyticDef_128 1) (not_lt.1 fun c => n ⟨e ▸ c, c⟩)
    fin_cases i
    exacts [e.trans (abelianHeightsDef_260.trans complexAnalyticDef_128), abelianHeightsDef_260.trans complexAnalyticDef_128, (back x d (o.tensor_liouville_prop_lem_2 schemesCurvesDef_666).1).trans complexAnalyticDef_128, complexAnalyticDef_128]
  have norm_exists_lem_242 : ¬ CoreArithmeticNs2670 (C.S x0).polynomial_rings_lt_lem_158 v := fun o => nm 3 (fun d =>
    (CoreArithmeticNs2670.tensor_liouville_prop_lem_2 schemesCurvesDef_666 ⟨CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d o.1, CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d o.2⟩).2.trans (polynomial_rings_exists_of_coeff_lem_6 _)) m
  obtain ⟨d0, prop_fld_810⟩ : ∃ d, CoreArithmeticNs2670 ((C.S x0).w d) v := by
    by_contra c
    exact nm 1 (fun d => ((combinatorics_graph_lt_lem_792 schemesCurvesDef_666 (hD K F D _ schemesCurvesDef_666 _ (sum_prop_of_coeff_lem d)).1).resolve_right fun p =>
      c ⟨d, p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩).2.trans (polynomial_rings_exists_of_coeff_lem_6 _)) m
  obtain ⟨h_le_hyp_11092, abelianHeightsDef_526⟩ := hD K F D _ schemesCurvesDef_666 _ combinatoricsGraphDef_342
  have pu := (combinatorics_graph_lt_lem_792 schemesCurvesDef_666 h_le_hyp_11092).resolve_right fun p => norm_exists_lem_242 ⟨p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩
  have un := units x0 d0 prop_fld_810 norm_exists_lem_242 (pu.1.trans pu.2.symm)
  have ne : linearRecurrenceDef D v 0 1 3 ≠ 0 ∧ linearRecurrenceDef D v 1 3 3 ≠ 0 := by
    constructor <;> intro z <;> exact MatrixLinearNs766 (by rw [← (ArtinGaloisNs220 x0 d0 prop_fld_810).1, z]; simp)
  have h_ne_hyp_146 : artinGaloisDef_26 D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [linearRecurrenceDef, z])
  have h_ne_hyp_386 : artinGaloisDef_26 D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [linearRecurrenceDef, z])
  have sum_mem_of_ideal_lem_10 : ∀ x d, CoreArithmeticNs2670 ((C.S x).w d) v → (C.S x).w d (artinGaloisDef_26 D (v 0 / v 1)) < (C.S x).w d (artinGaloisDef_26 D (v 0 / v 3)) →
      (C.S x).w d (artinGaloisDef_26 D (v 1 / v 3)) = (C.S x).w d (artinGaloisDef_26 D (v 0 / v 3)) ∧ (C.S x).w d (v 0) = (C.S x).w d (v 1) :=
    fun x d o r => by
      have a : (C.S x).w d (artinGaloisDef_26 D (v 1 / v 3)) = (C.S x).w d (artinGaloisDef_26 D (v 0 / v 3)) :=
        Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← matrix_linear_le_lem_2040])
      have b := (ArtinGaloisNs220 x d o).2
      simp only [linearRecurrenceDef, map_mul, map_pow, ← a] at b
      exact ⟨a, mul_right_cancel₀ (by simp [v3, h_ne_hyp_386]) (mul_left_cancel₀ (by simp [v3]) b)⟩
  have c0 : ∀ x d, CoreArithmeticNs2670 ((C.S x).w d) v → (C.S x).polynomial_rings_lt_lem_158 (linearRecurrenceDef D v 0 1 3 * linearRecurrenceDef D v 1 3 3) ^ 7 = X := fun x d o => by
    rw [← map_pow]
    exact combinatorics_graph_iff_lem_46 (by simp [ne]) MatrixLinearNs766 (by rw [← (ArtinGaloisNs220 x d o).1, ← map_mul, ← map_pow, (C.S x).size]) (by rw [h_card_subset_hyp_2, (C.S x).prop_fld_810])
  obtain ⟨g, hg⟩ : ∃ g, g = ((v 0 + v 1) / v 3) ^ 7 * (linearRecurrenceDef D v 1 3 3 ^ 2 * (v 3 / v 1) ^ 6) := ⟨_, rfl⟩
  have matrixLinearDef_936 : g ≠ 0 := by rw [hg]; simp [h_ne_zero_hyp_1158, v1, v3, ne]
  have start : (C.S x0).w d0 (g ^ 7) = X * (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
    obtain ⟨τ, t0, t1, t2, matrix_linear_le_lem_2088⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 := by decide
    have artin_galois_le_lem_2990 : (C.S x0).polynomial_rings_lt_lem_158 (v 2 + v 3) < norm_le_lem (C.S x0).polynomial_rings_lt_lem_158 v := by
      rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination schemesCurvesDef_666.card_prod_ne_zero_lem, Valuation.map_neg]
    have N : MatrixLinearExpansionNs D (C.S x0).polynomial_rings_lt_lem_158 (v ∘ τ) := ⟨by rwa [core_arithmetic_eq_lem_16528 _ v τ, polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_1326 _ v τ 0 1, combinatorics_graph_eq_lem_1326 _ v τ 2 3, t0, t1, t2, matrix_linear_le_lem_2088, max_comm],
      by simpa [t0, t1, un] using artin_galois_le_lem_2990, by simpa [t0, t1, matrix_linear_le_lem_2088, un] using artin_galois_le_lem_2990⟩
    have a := val_eq_lem_210 hL.2.1 (schemesCurvesDef_666.combinatoricsGraphDef_24 τ) (combinatorics_graph_lt_lem_788 _).1 (C.S x0).matrix_linear_eq_lem_1908 (hq x0) N (fun i => (un _).trans (combinatorics_graph_eq_lem_5604 _ v τ).symm)
      (by rw [(h_eq_hyp_3476 x0).2.1, wittSubspaceDef_596, ← c0 x0 d0 prop_fld_810, core_arithmetic_eq_lem_16528 _ v τ, map_mul, ← core_arithmetic_eq_lem_14130 (un 3), ← core_arithmetic_eq_lem_14130 (un 3),
            show 14 = 2 * 7 from rfl, pow_mul, sq]
          exact pow_lt_pow_left₀ ((mul_le_mul_right (core_arithmetic_le_lem_5818 _ _ _ _) _).trans_lt (mul_lt_mul_of_pos_right
            ((le_max_left _ _).trans_lt combinatoricsGraphDef_342) (zero_le'.trans_lt combinatoricsGraphDef_342))) zero_le' (by norm_num))
    obtain ⟨ρ, E, IsCoreArithmeticExistsPred468, h_step_hyp_43428, prod_eq_lem_152⟩ := matrix_linear_exists_lem_470 x0 d0 2
    have b := (hL.2.2.2.2.1 K F D _ (schemesCurvesDef_666.combinatoricsGraphDef_24 τ) _ _ _ (bs x0) (hq x0) (C.frob x0) d0 (τ⁻¹ * ρ) _ E
      (by simp [IsCoreArithmeticExistsPred468, ← t0]) (.inl ⟨N, rfl⟩) (by convert h_step_hyp_43428 using 1; ext; simp)).trans_lt (mul_lt_of_lt_one_left
        (zero_lt_iff.2 (by rw [(h_eq_hyp_3476 x0).2.1]; exact (h_eq_hyp_3476 x0).1)) (pow_lt_one₀ zero_le' (combinatorics_graph_lt_lem_788 _).1 (by norm_num)))
    rw [prod_eq_lem_546 _ v τ, (h_eq_hyp_3476 x0).2.1, wittSubspaceDef_596] at a b
    rw [prod_eq_lem_546 _ v ρ, matrix_det_le_of_prod_lem_2, IsCoreArithmeticExistsPred468] at prod_eq_lem_152
    simp only [Function.comp_apply, t0, t1, t2, matrix_linear_le_lem_2088] at a b
    generalize combinatoricsGraphDef_90 D _ _ _ / v 2 = PolynomialRingsNs1206 at a b
    have h_prod_eq_hyp_2 : ((C.S x0).polynomial_rings_lt_lem_158 ((∏ i, v i) ^ 2 / v 2) * (C.S x0).polynomial_rings_lt_lem_158 E ^ 7) ^ 7 = X := by
      rw [← map_pow _ E, ← map_mul, ← map_pow] at prod_eq_lem_152 ⊢
      exact combinatorics_graph_iff_lem_46 (fun z => MatrixLinearNs766 (prod_eq_lem_152 ▸ (Valuation.zero_iff _).2 ((Valuation.zero_iff _).1 z))) MatrixLinearNs766 (by rw [← prod_eq_lem_152, (C.S x0).size]) (by rw [h_card_subset_hyp_2, (C.S x0).prop_fld_810])
    have c := (C.S x0).polynomial_rings_lt_lem_158.map_sub_lt (combinatorics_graph_lt_lem_76 (b.trans_eq h_prod_eq_hyp_2.symm)) (combinatorics_graph_lt_lem_76 (a.trans_eq h_prod_eq_hyp_2.symm))
    rw [sub_sub_sub_cancel_left] at c
    rw [← ((C.S x0).w d0).map_eq_of_sub_lt (CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d0 c), ← map_pow _ _ 7, ← map_mul,
      show artinGaloisDef_26 D (v 3 / v 1) = -artinGaloisDef_26 D (v 1 / v 3) by rw [core_arithmetic_eq_zero_lem_898 v3 v1, core_arithmetic_eq_zero_lem_898 v1 v3]; ring, Fin.prod_univ_four] at prod_eq_lem_152
    obtain ⟨-, h_eq_hyp_6922⟩ := sum_mem_of_ideal_lem_10 x0 d0 prop_fld_810 (CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d0 (abelianHeightsDef_526 un))
    have h_sum_mem_hyp_66 := (prop_fld_810.tensor_liouville_prop_lem_2 schemesCurvesDef_666).1
    have p := (ArtinGaloisNs220 x0 d0 prop_fld_810).1
    have core_arithmetic_le_lem_1400 : (v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3) = -(v 2 * artinGaloisDef_26 D (v 2 / v 3) + v 0 * artinGaloisDef_26 D (v 0 / v 1)) := by
      rw [matrix_linear_le_lem_2040]; linear_combination polynomial_rings_le_lem_1078
    have h_eq_hyp_3346 := prop_fld_810.2
    have p1 := pos ((C.S x0).w d0) v1; have core_arithmetic_ne_zero_lem_70 := pos ((C.S x0).w d0) v3; have polynomial_rings_eq_of_mvpoly_poly_lem_1356 := pos ((C.S x0).w d0) h_ne_hyp_386
    have pt := pos ((C.S x0).w d0) h_ne_hyp_146
    have eq := (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (prod_eq_lem_152.trans p.symm)
    rw [hg, ← prod_eq_lem_152]
    unfold linearRecurrenceDef at eq ⊢
    generalize artinGaloisDef_26 D (v 1 / v 3) = y at eq core_arithmetic_le_lem_1400 polynomial_rings_eq_of_mvpoly_poly_lem_1356 ⊢
    generalize artinGaloisDef_26 D (v 2 / v 3) = z at eq core_arithmetic_le_lem_1400 ⊢
    generalize artinGaloisDef_26 D (v 0 / v 1) = t at eq core_arithmetic_le_lem_1400 pt
    have := p1.ne'; have := core_arithmetic_ne_zero_lem_70.ne'; have := polynomial_rings_eq_of_mvpoly_poly_lem_1356.ne'
    have lt : (C.S x0).w d0 (v 0 * t) < (C.S x0).w d0 (v 2 * z) := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le' ?_
      have : (C.S x0).w d0 (v 2 * z) ^ 7 = (C.S x0).w d0 (v 0 * t) ^ 7 * ((C.S x0).w d0 (v 3) / (C.S x0).w d0 (v 1)) := by
        simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, h_eq_hyp_6922, h_sum_mem_hyp_66] at eq ⊢
        have k := congrArg (· * ((C.S x0).w d0 (v 3) ^ 4 * (C.S x0).w d0 (v 1) ^ 3 / (C.S x0).w d0 y ^ 7)) eq
        refine Eq.trans ?_ (k.trans ?_) <;> field_simp
      rw [this]
      exact lt_mul_of_one_lt_right (pow_pos (by rw [map_mul, h_eq_hyp_6922]; exact mul_pos p1 pt) _) ((one_lt_div₀ p1).2 h_eq_hyp_3346)
    have eβ : (C.S x0).w d0 (v 0 + v 1) = (C.S x0).w d0 (v 3) * (C.S x0).w d0 z / (C.S x0).w d0 y := by
      rw [eq_div_iff polynomial_rings_eq_of_mvpoly_poly_lem_1356.ne', ← map_mul, core_arithmetic_le_lem_1400, Valuation.map_neg, Valuation.map_add_eq_of_lt_left _ lt, map_mul, h_sum_mem_hyp_66]
    simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, h_eq_hyp_6922, h_sum_mem_hyp_66, eβ]
    field_simp
  let P := fun w : Valuation F Γ => CoreArithmeticNs2670 w v ∧ w (artinGaloisDef_26 D (v 0 / v 1)) < w (artinGaloisDef_26 D (v 0 / v 3))
  let val := fun e : Σ x, (C.S x).Dir => if P ((C.S e.1).w e.2) then (C.S e.1).w e.2 (g ^ 7) else 0
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 →
      val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ matrixLinearDef_900 (val e') = matrixLinearDef_900 (val e) - l * IsPolynomialRingsIffPred48 (val e) := fun e e' he n => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have c : ∀ a b : F, a ∈ IsPolynomialRingsLePred30 1 (complex_analytic_eq_lem_98 D ((C.S e.1).δ e.2) u) → b ∈ IsPolynomialRingsLePred30 1 (complex_analytic_eq_lem_98 D ((C.S e.1).δ e.2) u) →
        (C.S e.1).w e.2 a < (C.S e.1).w e.2 b → (C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b := fun a b ha hb => by
      rw [← not_le, ← not_le, combinatorics_graph_iff_lem_222 (fun g hg => (t g (sub _ _ hg)).2.2) (artin_galois_mem_lem_70 (by norm_num) hb)
        (artin_galois_mem_lem_70 (by norm_num) ha)]
      exact id
    have p : P ((C.S e.1).w e.2) := by by_contra k; exact n (if_neg k)
    have p' : P ((C.S e'.1).w e'.2) :=
      ⟨⟨c _ _ (mu _ 0) (mu _ 3) p.1.1, c _ _ (mu _ 1) (mu _ 3) p.1.2⟩, c _ _ (mvpolyPolyDef_182 _ 0 1) (mvpolyPolyDef_182 _ 0 3) p.2⟩
    simp only [val, if_pos p, if_pos p']
    refine C.core_arithmetic_lt_lem_230 he (sub _ _ ?_) (by simp [matrixLinearDef_936])
    rw [hg]
    exact artin_galois_mem_lem_70 (by norm_num) (core_arithmetic_ne_zero_lem_624 7 (core_arithmetic_mem_lem_270 (pow_ne_zero 7 (div_ne_zero h_ne_zero_hyp_1158 v3)) (core_arithmetic_ne_zero_lem_624 7
      (combinatorics_graph_mem_lem_190 one_pos (core_arithmetic_lt_lem_350 _ u (σ 0) (σ 1)) (combinatorics_graph_mem_lem_4 D _ u (σ 3)) v3)) (core_arithmetic_mem_lem_270 (pow_ne_zero 2 ne.2)
      (core_arithmetic_ne_zero_lem_624 2 (polynomial_rings_mem_lem_312 _ 1 3 3)) (core_arithmetic_ne_zero_lem_624 6 (combinatorics_graph_mem_lem_190 one_pos (combinatorics_graph_mem_lem_4 D _ u (σ 3)) (combinatorics_graph_mem_lem_4 D _ u (σ 1)) v1)))))
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (val e) := fun ⟨x, d⟩ => (sumZmodDef_10 ⟨x, d⟩).elim .inl fun ⟨h1, h2⟩ =>
    (h_eq_hyp_1832 ⟨x, d⟩).imp_right fun h4 => by
      by_cases p : P ((C.S x).w d)
      swap
      · simp only [val, if_neg p]; simp [IsPolynomialRingsIffPred48]
      have convexMeasureDef_106 := (p.1.tensor_liouville_prop_lem_2 schemesCurvesDef_666).2.trans (polynomial_rings_exists_of_coeff_lem_6 _)
      have c : 0 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d (linearRecurrenceDef D v 1 3 3)) := (h2 _ _ _ convexMeasureDef_106 ne.2).1
      have k := h1 (σ 1)
      rw [nat_deg_exists_lem, ← convexMeasureDef_106] at k
      change IsPolynomialRingsIffPred48 ((C.S x).w d (v 1)) - IsPolynomialRingsIffPred48 ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d (v 1)) - IsPolynomialRingsIffPred48 ((C.S x).w d (v 3)) at k
      change min (IsPolynomialRingsIffPred48 ((C.S x).w d (v 0))) (IsPolynomialRingsIffPred48 ((C.S x).w d (v 1))) ≤ IsPolynomialRingsIffPred48 ((C.S x).w d (v 0 + v 1)) at h4
      rw [(sum_mem_of_ideal_lem_10 x d p.1 p.2).2, min_self] at h4
      simp only [val, if_pos p]
      rw [map_pow, abs_ne_zero_lem_230 (by simp [matrixLinearDef_936]), hg, map_mul, map_mul, map_pow, map_pow, map_pow,
        artin_galois_ne_zero_lem_252 (by simp [h_ne_zero_hyp_1158, v3]) (by simp [ne, v1, v3]), artin_galois_ne_zero_lem_252 (by simp [ne]) (by simp [v1, v3]), abs_ne_zero_lem_230 (by simp [h_ne_zero_hyp_1158, v3]),
        abs_ne_zero_lem_230 (by simp [ne]), abs_ne_zero_lem_230 (by simp [v1, v3]), combinatorics_graph_eq_lem_4784 h_ne_zero_hyp_1158 v3, combinatorics_graph_eq_lem_4784 v3 v1]
      push_cast; omega
  have p0 : P ((C.S x0).w d0) := ⟨prop_fld_810, CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d0 (abelianHeightsDef_526 un)⟩
  have q0 : (C.S x0).w d0 ((v 3 / v 1) ^ 7) ≠ 0 := by simp [v1, v3]
  have core_arithmetic_le_lem_1406 : matrixLinearDef_900 ((C.S x0).w d0 ((v 3 / v 1) ^ 7)) = 0 := by
    rw [(C.S x0).size, map_pow, map_div₀, (un 3).trans (un 1).symm, div_self (pos _ v1).ne', one_pow, matrix_linear_eq_zero_lem_146]
  have convexMeasureDef_642 : matrixLinearDef_900 (val ⟨x0, d0⟩) = matrixLinearDef_900 X := by simp only [val, if_pos p0]; rw [start, artin_galois_le_lem_1172 MatrixLinearNs766 q0, core_arithmetic_le_lem_1406, add_zero]
  have artin_galois_eq_lem_252 : IsPolynomialRingsIffPred48 (val ⟨x0, d0⟩) < 0 := by
    have : 1 < (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
      rw [map_pow, map_div₀]; exact one_lt_pow₀ ((one_lt_div₀ (pos _ v1)).2 prop_fld_810.2) (by norm_num)
    rw [combinatorics_graph_iff_lem_280 one_ne_zero q0, core_arithmetic_le_lem_1406, matrix_linear_eq_zero_lem_146, norm_eventually_lem_12] at this
    simp only [val, if_pos p0]; rw [start, artin_galois_ne_zero_lem_252 MatrixLinearNs766 q0, h_card_subset_hyp_2, zero_add]
    exact (this.resolve_left (lt_irrefl _)).2
  obtain ⟨e1, he⟩ := (h3 ⟨x0, d0⟩).resolve_right artin_galois_eq_lem_252.not_ge
  obtain ⟨n1, l, hl, e⟩ := h2 _ _ he (by simp only [val, if_pos p0]; simp [matrixLinearDef_936])
  have mvpoly_poly_eq_lem_1986 : matrixLinearDef_900 X < matrixLinearDef_900 (val e1) := by
    have : (IsPolynomialRingsIffPred48 (val ⟨x0, d0⟩) : ℝ) < 0 := by exact_mod_cast artin_galois_eq_lem_252
    rw [e, convexMeasureDef_642]; nlinarith
  refine (C.max val (matrixLinearDef_900 X < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n b => ?_) h2 h3 n1 mvpoly_poly_eq_lem_1986).elim fun Y y =>
    artin_galois_eq_lem_252.ne ((congrArg IsPolynomialRingsIffPred48 (y.2.2 _)).trans y.2.1)
  have p : P ((C.S x).w d) := by by_contra k; exact n (if_neg k)
  simp only [val, if_pos p] at b
  have pc : P (C.S x).polynomial_rings_lt_lem_158 := by
    by_contra k
    refine absurd (core_arithmetic_le_lem_1328 (a := (C.S x).polynomial_rings_lt_lem_158 (g ^ 7)) (b := X) (by simp [matrixLinearDef_936]) ?_) (not_le.2 ((C.S x).size d _ ▸ b))
    obtain ⟨a1, a2⟩ := sum_mem_of_ideal_lem_10 x d p.1 p.2
    have a1 := back x d a1; have a2 := back x d a2
    have h_le_hyp_3032 : (C.S x).polynomial_rings_lt_lem_158 (v 0 + v 1) ≤ (C.S x).polynomial_rings_lt_lem_158 (v 1) := (C.S x).polynomial_rings_lt_lem_158.map_add_le a2.le le_rfl
    rw [map_pow]
    by_cases o : CoreArithmeticNs2670 (C.S x).polynomial_rings_lt_lem_158 v
    · rw [← c0 x d p.1, show g = linearRecurrenceDef D v 0 1 3 * linearRecurrenceDef D v 1 3 3 * (((v 0 + v 1) / v 1) ^ 7 *
        (artinGaloisDef_26 D (v 1 / v 3) / artinGaloisDef_26 D (v 0 / v 1)) ^ 7 * (v 1 / v 0)) by
          rw [hg]; unfold linearRecurrenceDef; generalize artinGaloisDef_26 D (v 1 / v 3) = y; generalize artinGaloisDef_26 D (v 0 / v 1) = t at h_ne_hyp_146 ⊢; field_simp,
        map_mul _ _ (_ * (v 1 / v 0))]
      refine pow_le_pow_left₀ zero_le' (mul_le_of_le_one_right' ?_) 7
      rw [map_mul, map_mul, map_pow, map_pow, map_div₀, map_div₀, map_div₀, a2, div_self (pos _ v1).ne', mul_one, a1]
      exact mul_le_one' (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ v1)).2 h_le_hyp_3032))
        (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ h_ne_hyp_146)).2 (not_lt.1 fun c => k ⟨o, c⟩)))
    have un := units x d p.1 o a2
    have MatrixLinearNs996 : norm_le_lem (C.S x).polynomial_rings_lt_lem_158 v ≠ 0 := un 1 ▸ (pos _ v1).ne'
    have combinatorics_graph_eq_lem_5482 := core_arithmetic_le_lem_5818 (D := D) (C.S x).polynomial_rings_lt_lem_158 v 1 3
    rw [← wittSubspaceDef_596 x, hg, map_mul, map_mul, map_pow, map_pow, map_pow, map_div₀, map_div₀, un 3, un 1, div_self MatrixLinearNs996, one_pow, mul_one,
      ← core_arithmetic_eq_lem_14130 (un 3)]
    by_cases z : polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 v < tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 v
    · rw [(h_eq_hyp_3476 x).2.2 z]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      rw [matrix_linear_eq_of_mvpoly_poly_lem_4, un 0, un 1, un 2, un 3, max_self, min_self, div_self MatrixLinearNs996, one_pow, div_one]
      gcongr
    have nz : ¬ IsCombinatoricsGraphExistsPred20 D (C.S x).polynomial_rings_lt_lem_158 v := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (schemesCurvesDef_666.combinatoricsGraphDef_24 (Equiv.swap 1 i.succ)) _ (by rw [core_arithmetic_eq_lem_16528]; exact combinatorics_graph_lt_lem_500 schemesCurvesDef_666.ne _ d _ hi)).1
      rw [combinatorics_graph_eq_lem_5604, ← (p.1.tensor_liouville_prop_lem_2 schemesCurvesDef_666).2] at this
      fin_cases i
      · exact z (by rw [coreArithmeticDef_2112, polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_1326 _ v _ 0 1, combinatorics_graph_eq_lem_1326 _ v _ 2 3] at hi; exact hi)
      · exact this.ne ((Valuation.map_add_eq_of_lt_right _ ((p.1.tensor_liouville_prop_lem_2 schemesCurvesDef_666).1 ▸ p.1.1)).trans (p.1.tensor_liouville_prop_lem_2 schemesCurvesDef_666).1)
      · exact this.ne (Valuation.map_add_eq_of_lt_right _ p.1.1)
    rw [PolynomialRingsNs1248, dif_neg nz, show 14 = 2 * 7 from rfl, pow_mul]
    exact pow_le_pow_left₀ zero_le' ((mul_le_of_le_one_left' (pow_le_one₀ zero_le' ((div_le_one₀ (zero_lt_iff.2 MatrixLinearNs996)).2
      (un 1 ▸ h_le_hyp_3032)))).trans (pow_le_pow_left₀ zero_le' (le_max_of_le_left combinatorics_graph_eq_lem_5482) 2)) 7
  have all : ∀ d', P ((C.S x).w d') := fun d' =>
    ⟨⟨CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d' pc.1.1, CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d' pc.1.2⟩, CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d' pc.2⟩
  simp only [val, if_pos (all _)]
  exact ⟨fun d' => ⟨by simp [matrixLinearDef_936], by simp only [(C.S x).size]⟩,
    fun h => combinatorics_graph_eq_zero_of_supp_sum_lem ((C.S x).fin _) h ((C.S x).sum _).le⟩

end Arithmetic2.LevelSeven
