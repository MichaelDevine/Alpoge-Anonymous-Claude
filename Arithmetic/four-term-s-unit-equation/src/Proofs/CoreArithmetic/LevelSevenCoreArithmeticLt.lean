import Proofs.CombinatoricsGraph.LevelSevenConvexMeasureEq

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

noncomputable def IsCoreArithmeticLtPred84 (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) : F :=
  if CoreArithmeticNs2670 w v then (if w (artinGaloisDef_26 D (v 0 / v 1)) < w (artinGaloisDef_26 D (v 0 / v 3)) then (v 3 / v 1) ^ 2 * linearRecurrenceDef D v 2 3 1
    else (linearRecurrenceDef D v 1 3 3)⁻¹ * linearRecurrenceDef D v 0 1 3 ^ 2) else linearRecurrenceDef D v 2 3 1

theorem CoreArithmeticOneNs.core_arithmetic_eq_zero_lem_1008 {v : Fin 4 → F} (s : CoreArithmeticOneNs D v) : artinGaloisDef_26 D (v 0 / v 1) = artinGaloisDef_26 D (v 0 / v 3) - artinGaloisDef_26 D (v 1 / v 3) ∧
    v 0 * artinGaloisDef_26 D (v 0 / v 3) + v 1 * artinGaloisDef_26 D (v 1 / v 3) + v 2 * artinGaloisDef_26 D (v 2 / v 3) = 0 := by
  have h := congrArg D s.card_prod_ne_zero_lem
  simp only [map_add, map_zero] at h
  simp only [core_arithmetic_eq_zero_lem_898 (s.ne _) (s.ne _)]
  refine ⟨by ring, ?_⟩
  have := s.ne 0; have := s.ne 1; have := s.ne 2; have := s.ne 3
  field_simp
  linear_combination v 3 * h - D (v 3) * s.card_prod_ne_zero_lem

theorem core_arithmetic_le_lem_1328 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b :=
  ((artin_galois_le_of_val_lem ha fun z => ha (by simpa [z] using h)).1 h).elim le_of_lt fun c => c.1.le

theorem zeta_lseries_eq_lem_74 {a b c x y z : F} (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (h : a * x + b * y + c * z = 0) :
    z = -(b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (1 - (x - y) / x) ^ 6)) / c := by
  have e : 1 - (x - y) / x = y / x := by field_simp; ring
  have f : b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (y / x) ^ 6) = b * y + a * x := by field_simp; ring
  rw [e, f, eq_div_iff hc]; linear_combination h

theorem core_arithmetic_eq_lem_12784 {a b c d x y t T : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) : (d / b) ^ 2 * (b⁻¹ ^ 2 * (c * (d * (-(b * y * T) / c) ^ 7))) =
    -((d⁻¹ ^ 2 * (b * (d * y ^ 7)))⁻¹ * (d⁻¹ ^ 2 * (a * (b * t ^ 7))) ^ 2 * (T / (t / x) ^ 2) ^ 7) *
      ((d / c) ^ 6 / (-(a * x ^ 7) / (b * y ^ 7)) ^ 2) := by
  first | (field_simp; done) | (field_simp; ring)

theorem core_arithmetic_subset_lem_60 : IsCombinatoricsGraphEqPred := by
  rintro hA hB' hC hD ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C σ x0 ⟨-, ty⟩ m -
  have sub : ∀ δ q, sum_eq_lem_2612 D δ u ⊆ combinatoricsGraphDef_446 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, ArtinGaloisNs758 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.prop_fld_2232 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (combinatorics_graph_lt_lem_788 _).1 (C.S x).matrix_linear_eq_lem_1908 h.1
  choose q0 hq using hq
  have schemesCurvesDef_666 := s.combinatoricsGraphDef_24 σ
  have IsMatrixSumEqPred2 := fun x d => hL.2.1 K F D u s _ _ _ ((combinatorics_graph_lt_lem_788 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have sum_le_lem_556 := fun x d k => combinatorics_graph_iff_lem_174 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have ArtinGaloisNs220 := fun x d => combinatorics_graph_eq_lem_1468 hA hB' hC hD hL schemesCurvesDef_666 ((combinatorics_graph_lt_lem_788 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) fun k => by
    rw [combinatorics_graph_iff_lem_116 σ ((IsMatrixSumEqPred2 x d).2.1 σ), (sum_le_lem_556 x d k).2]; simp
  have artinGaloisDef_144 := fun x => combinatorics_graph_eq_lem_1468 hA hB' hC hD hL schemesCurvesDef_666 (combinatorics_graph_lt_lem_788 (C.S x)).1 (C.S x).matrix_linear_eq_lem_1908 (hq x) fun k => by
    rw [combinatorics_graph_iff_lem_116 σ ((hL.2.1 K F D u s _ _ _ (combinatorics_graph_lt_lem_788 _).1 (C.S x).matrix_linear_eq_lem_1908 (hq x)).2.1 σ),
      (sum_le_lem_556 x (C.derivDef_6 s hB x).some k).1]; simp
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
  have norm_exists_lem_242 : ¬ CoreArithmeticNs2670 (C.S x0).polynomial_rings_lt_lem_158 v := fun o => nm 3 (fun d =>
    (CoreArithmeticNs2670.tensor_liouville_prop_lem_2 schemesCurvesDef_666 ⟨CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d o.1, CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d o.2⟩).2.trans (polynomial_rings_exists_of_coeff_lem_6 _)) m
  obtain ⟨d0, prop_fld_810⟩ : ∃ d, CoreArithmeticNs2670 ((C.S x0).w d) v := by
    by_contra c; exact nm 1 (fun d => ((ArtinGaloisNs220 x0 d).2 fun o => c ⟨d, o⟩).2.1.trans (polynomial_rings_exists_of_coeff_lem_6 _)) m
  have ne : linearRecurrenceDef D v 0 1 3 ≠ 0 ∧ linearRecurrenceDef D v 1 3 3 ≠ 0 := by
    have := ((ArtinGaloisNs220 x0 d0).1 prop_fld_810).1
    rw [(IsMatrixSumEqPred2 x0 d0).2.1] at this
    constructor <;> intro z <;> exact (IsMatrixSumEqPred2 x0 d0).1 (by rw [← this, z]; simp)
  have h_ne_hyp_146 : artinGaloisDef_26 D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [linearRecurrenceDef, z])
  have h_ne_hyp_386 : artinGaloisDef_26 D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [linearRecurrenceDef, z])
  have h_ne_hyp_248 : artinGaloisDef_26 D (v 0 / v 3) ≠ 0 := fun z => ne.2 (by simpa [linearRecurrenceDef, z] using (((ArtinGaloisNs220 x0 d0).1 prop_fld_810).2).symm)
  have complexAnalyticDef_42 : ∀ x d, CoreArithmeticNs2670 ((C.S x).w d) v → (C.S x).w d (-(v 0 * artinGaloisDef_26 D (v 0 / v 3) ^ 7) / (v 1 * artinGaloisDef_26 D (v 1 / v 3) ^ 7)) = 1 :=
    fun x d o => by
      rw [show -(v 0 * artinGaloisDef_26 D (v 0 / v 3) ^ 7) / (v 1 * artinGaloisDef_26 D (v 1 / v 3) ^ 7) = -(linearRecurrenceDef D v 0 3 3 / linearRecurrenceDef D v 1 3 3) by
        unfold linearRecurrenceDef; field_simp, Valuation.map_neg, map_div₀, ((ArtinGaloisNs220 x d).1 o).2, div_self (by simpa using ne.2)]
  have h_ne_hyp_416 : linearRecurrenceDef D v 2 3 1 ≠ 0 := by
    intro z
    have z : artinGaloisDef_26 D (v 2 / v 3) = 0 := by simpa [linearRecurrenceDef, v1, v2, v3] using z
    obtain ⟨x, d, lt⟩ := matrixLinearDef_580 0 1 fun c => h_ne_hyp_146 (by rw [artinGaloisDef_26]; exact div_eq_zero_iff.2 (.inl c))
    by_cases o : CoreArithmeticNs2670 ((C.S x).w d) v
    · have := complexAnalyticDef_42 x d o
      rw [show artinGaloisDef_26 D (v 0 / v 3) = -(v 1 * artinGaloisDef_26 D (v 1 / v 3)) / v 0 by field_simp; linear_combination polynomial_rings_le_lem_1078 - v 2 * z,
        show -(v 0 * (-(v 1 * artinGaloisDef_26 D (v 1 / v 3)) / v 0) ^ 7) / (v 1 * artinGaloisDef_26 D (v 1 / v 3) ^ 7) = (v 1 / v 0) ^ 6 by
          field_simp, map_pow, pow_eq_one_iff_of_nonneg zero_le' (by norm_num), map_div₀,
        div_eq_one_iff_eq (by simpa)] at this
      exact lt.ne' this
    · exact lt.ne (((ArtinGaloisNs220 x d).2 o).1.trans ((ArtinGaloisNs220 x d).2 o).2.1.symm)
  have z0 : ∀ w, IsCoreArithmeticLtPred84 D w v ≠ 0 := fun w => by unfold IsCoreArithmeticLtPred84; split_ifs <;> simp [*]
  have dom : ∀ x d, matrixLinearDef_900 ((C.S x).w d (IsCoreArithmeticLtPred84 D ((C.S x).w d) v)) = matrixLinearDef_900 ((C.S x).w d (IsCoreArithmeticLtPred84 D (C.S x).polynomial_rings_lt_lem_158 v)) ∧
      (C.S x).w d (IsCoreArithmeticLtPred84 D (C.S x).polynomial_rings_lt_lem_158 v) ≤ (C.S x).w d (IsCoreArithmeticLtPred84 D ((C.S x).w d) v) ∧ (¬ CoreArithmeticNs2670 (C.S x).polynomial_rings_lt_lem_158 v → CoreArithmeticNs2670 ((C.S x).w d) v →
      (C.S x).w d (IsCoreArithmeticLtPred84 D (C.S x).polynomial_rings_lt_lem_158 v) < (C.S x).w d (IsCoreArithmeticLtPred84 D ((C.S x).w d) v)) := by
    intro x d
    by_cases o : CoreArithmeticNs2670 (C.S x).polynomial_rings_lt_lem_158 v
    · have IsPolynomialRingsIffPred48 : ∀ d, CoreArithmeticNs2670 ((C.S x).w d) v := fun d => ⟨CoreArithmeticNs212.combinatorics_graph_lt_lem_84 (C.S x) d o.1, CoreArithmeticNs212.combinatorics_graph_lt_lem_84 (C.S x) d o.2⟩
      simp only [IsCoreArithmeticLtPred84, o, IsPolynomialRingsIffPred48 d, if_true, not_true, false_imp_iff, and_true]
      split_ifs with r abelianHeightsDef_526 abelianHeightsDef_526
      · exact ⟨rfl, le_rfl⟩
      · have val_iff_lem_160 : ∀ w : Valuation F Γ, w (artinGaloisDef_26 D (v 0 / v 1) / artinGaloisDef_26 D (v 0 / v 3)) < 1 ↔ w (artinGaloisDef_26 D (v 0 / v 1)) < w (artinGaloisDef_26 D (v 0 / v 3)) :=
          fun w => by rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 (by simpa))]
        obtain ⟨e0, -, t1, t2⟩ := ArtinGaloisNs2444 (C.S x) d (fun d => complexAnalyticDef_42 x d (IsPolynomialRingsIffPred48 d)) ((val_iff_lem_160 _).2 r) fun c => abelianHeightsDef_526 ((val_iff_lem_160 _).1 c)
        have e1 := complexAnalyticDef_42 x d (IsPolynomialRingsIffPred48 d)
        generalize hη : artinGaloisDef_26 D (v 0 / v 1) / artinGaloisDef_26 D (v 0 / v 3) = η at e0 t1 t2
        generalize he : -(v 0 * artinGaloisDef_26 D (v 0 / v 3) ^ 7) / (v 1 * artinGaloisDef_26 D (v 1 / v 3) ^ 7) = e at t1 t2 e1
        generalize hT : 1 - e * (1 - η) ^ 6 = T at t1 t2
        have h23 : artinGaloisDef_26 D (v 2 / v 3) = -(v 1 * artinGaloisDef_26 D (v 1 / v 3) * T) / v 2 := by
          rw [← hT, ← hη, ← he, matrix_linear_le_lem_2040]; exact zeta_lseries_eq_lem_74 v1 v2 h_ne_hyp_248 h_ne_hyp_386 polynomial_rings_le_lem_1078
        have id : (v 3 / v 1) ^ 2 * linearRecurrenceDef D v 2 3 1 = -((linearRecurrenceDef D v 1 3 3)⁻¹ * linearRecurrenceDef D v 0 1 3 ^ 2 * (T / η ^ 2) ^ 7) *
            ((v 3 / v 2) ^ 6 / e ^ 2) := by
          unfold linearRecurrenceDef; rw [h23, ← hη, ← he]; exact core_arithmetic_eq_lem_12784 v0 v1 v2 v3 h_ne_hyp_248 h_ne_hyp_386 h_ne_hyp_146
        have val_fld_3528 : (C.S x).w d η ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hη ▸ div_ne_zero h_ne_hyp_146 h_ne_hyp_248))
        have h_step_hyp_14446 : matrixLinearDef_900 ((C.S x).w d η ^ 2) = 0 := by rw [← map_pow, (C.S x).size, map_pow, e0, one_pow, matrix_linear_eq_zero_lem_146]
        have core_arithmetic_le_lem_1694 : 1 ≤ (C.S x).w d (T / η ^ 2) := by rw [map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 val_fld_3528)]; exact t1
        have sumDef_200 : (C.S x).w d (T / η ^ 2) ≠ 0 := (zero_lt_one.trans_le core_arithmetic_le_lem_1694).ne'
        have ly : matrixLinearDef_900 ((C.S x).w d (T / η ^ 2)) = 0 := by
          have a := artin_galois_le_lem_1172 sumDef_200 val_fld_3528
          rw [show (C.S x).w d (T / η ^ 2) * (C.S x).w d η ^ 2 = (C.S x).w d T by
            rw [map_div₀, map_pow, div_mul_cancel₀ _ val_fld_3528], h_step_hyp_14446] at a
          have b := core_arithmetic_le_lem_1328 val_fld_3528 t1
          have c := core_arithmetic_le_lem_1328 ((zero_lt_iff.2 val_fld_3528).trans_le t1).ne' t2
          rw [matrix_linear_eq_zero_lem_146] at c; linarith
        have linear_recurrence_eq_lem_486 : (C.S x).w d ((v 3 / v 2) ^ 6 / e ^ 2) = 1 := by
          rw [map_div₀, map_pow, map_pow, e1, map_div₀, ((IsPolynomialRingsIffPred48 d).tensor_liouville_prop_lem_2 schemesCurvesDef_666).1, div_self (by simpa)]; simp
        have linear_recurrence_eq_lem_500 : (C.S x).w d ((v 3 / v 1) ^ 2 * linearRecurrenceDef D v 2 3 1) =
            (C.S x).w d ((linearRecurrenceDef D v 1 3 3)⁻¹ * linearRecurrenceDef D v 0 1 3 ^ 2) * (C.S x).w d (T / η ^ 2) ^ 7 := by
          rw [id, map_mul, linear_recurrence_eq_lem_486, mul_one, Valuation.map_neg, map_mul, map_pow]
        rw [linear_recurrence_eq_lem_500]
        exact ⟨by rw [artin_galois_le_lem_1172 (by simp [ne]) (pow_ne_zero _ sumDef_200), card_eq_lem_550 sumDef_200, ly]; simp,
          le_mul_of_one_le_right' (one_le_pow₀ core_arithmetic_le_lem_1694)⟩
      · exact absurd (CoreArithmeticNs212.combinatorics_graph_lt_lem_84 (C.S x) d abelianHeightsDef_526) r
      · exact ⟨rfl, le_rfl⟩
    · by_cases IsPolynomialRingsIffPred48 : CoreArithmeticNs2670 ((C.S x).w d) v
      swap
      · simp [IsCoreArithmeticLtPred84, o, IsPolynomialRingsIffPred48]
      obtain ⟨core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := IsPolynomialRingsIffPred48.tensor_liouville_prop_lem_2 schemesCurvesDef_666
      have complexAnalyticDef_128 : (C.S x).polynomial_rings_lt_lem_158 (v 3) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 v := core_arithmetic_iff_lem_402.2 fun j => CoreArithmeticNs212.core_arithmetic_iff_lem_812 (C.S x) d (core_arithmetic_iff_lem_402.1 wittMvpolyPolyDef_84 j)
      have complexAnalyticDef_38 : (C.S x).polynomial_rings_lt_lem_158 (v 2) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 v := core_arithmetic_iff_lem_402.2 fun j => CoreArithmeticNs212.core_arithmetic_iff_lem_812 (C.S x) d (core_arithmetic_iff_lem_402.1 (core_arithmetic_eq_lem_20322.trans wittMvpolyPolyDef_84) j)
      obtain ⟨-, abelianHeightsDef_260, r⟩ := (artinGaloisDef_144 x).2 o
      simp only [IsCoreArithmeticLtPred84, o, IsPolynomialRingsIffPred48, CoreArithmeticNs212.combinatorics_graph_lt_lem_84 (C.S x) d (r complexAnalyticDef_38 complexAnalyticDef_128), if_true, if_false]
      have lt : (C.S x).w d (linearRecurrenceDef D v 2 3 1) < (C.S x).w d ((v 3 / v 1) ^ 2 * linearRecurrenceDef D v 2 3 1) := by
        rw [map_mul, map_pow, map_div₀]
        exact lt_mul_of_one_lt_left (zero_lt_iff.2 (by simpa))
          (one_lt_pow₀ ((one_lt_div₀ (zero_lt_iff.2 (by simpa))).2 IsPolynomialRingsIffPred48.2) (by norm_num))
      refine ⟨?_, lt.le, fun _ _ => lt⟩
      rw [(C.S x).size, (C.S x).size, map_mul, map_pow, map_div₀, complexAnalyticDef_128.trans abelianHeightsDef_260.symm, div_self (by simpa), one_pow, one_mul]
  have card_eq_lem_282 : ∀ x d, IsPolynomialRingsIffPred48 ((C.S x).w d (IsCoreArithmeticLtPred84 D ((C.S x).w d) v)) ≤ IsPolynomialRingsIffPred48 ((C.S x).w d (IsCoreArithmeticLtPred84 D (C.S x).polynomial_rings_lt_lem_158 v)) := fun x d =>
    (((artin_galois_le_of_val_lem (by simp [z0]) (by simp [z0])).1 (dom x d).2.1).resolve_left (dom x d).1.not_gt).2
  have flat : ∀ x, (∀ d, 0 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d (IsCoreArithmeticLtPred84 D ((C.S x).w d) v))) → ∀ d, IsPolynomialRingsIffPred48 ((C.S x).w d (IsCoreArithmeticLtPred84 D (C.S x).polynomial_rings_lt_lem_158 v)) = 0 :=
    fun x h => combinatorics_graph_eq_zero_of_supp_sum_lem ((C.S x).fin _) (fun a => (h a).trans (card_eq_lem_282 x a)) ((C.S x).sum _).le
  obtain ⟨Y, -, h_card_subset_hyp, hY⟩ := C.max (fun e => (C.S e.1).w e.2 (IsCoreArithmeticLtPred84 D ((C.S e.1).w e.2) v)) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨by simp [z0], by
      rw [(dom x d).1, (dom x d').1, (C.S x).size, (C.S x).size]⟩,
      fun h d' => le_antisymm (flat x h d' ▸ card_eq_lem_282 x d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have c : ∀ a b : F, a ∈ IsPolynomialRingsLePred30 1 (complex_analytic_eq_lem_98 D ((C.S e.1).δ e.2) u) → b ∈ IsPolynomialRingsLePred30 1 (complex_analytic_eq_lem_98 D ((C.S e.1).δ e.2) u) →
          ((C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b ↔ (C.S e.1).w e.2 a < (C.S e.1).w e.2 b) := fun a b ha hb => by
        rw [← not_le, ← not_le, combinatorics_graph_iff_lem_222 (fun g hg => (t g (sub _ _ hg)).2.2) (artin_galois_mem_lem_70 (by norm_num) hb)
          (artin_galois_mem_lem_70 (by norm_num) ha)]
      have z : IsCoreArithmeticLtPred84 D ((C.S e'.1).w e'.2) v = IsCoreArithmeticLtPred84 D ((C.S e.1).w e.2) v :=
        if_congr (and_congr (c _ _ (mu _ 0) (mu _ 3)) (c _ _ (mu _ 1) (mu _ 3)))
          (if_congr (c _ _ (mvpolyPolyDef_182 _ 0 1) (mvpolyPolyDef_182 _ 0 3)) rfl rfl) rfl
      rw [z]
      refine C.core_arithmetic_lt_lem_230 he (sub _ _ ?_) n
      unfold IsCoreArithmeticLtPred84
      split_ifs
      · exact artin_galois_mem_lem_70 (by norm_num) (core_arithmetic_mem_lem_270 (pow_ne_zero 2 (div_ne_zero v3 v1)) (core_arithmetic_ne_zero_lem_624 2 (combinatorics_graph_mem_lem_190 one_pos
          (combinatorics_graph_mem_lem_4 D _ u (σ 3)) (combinatorics_graph_mem_lem_4 D _ u (σ 1)) v1)) (polynomial_rings_mem_lem_312 _ 2 3 1))
      · exact artin_galois_mem_lem_70 (by norm_num) (core_arithmetic_mem_lem_270 (inv_ne_zero ne.2) (core_arithmetic_mem_lem_838 (polynomial_rings_mem_lem_312 _ 1 3 3)) (core_arithmetic_ne_zero_lem_624 2 (polynomial_rings_mem_lem_312 _ 0 1 3)))
      · exact artin_galois_mem_lem_70 (by norm_num) (polynomial_rings_mem_lem_312 _ 2 3 1))
    (fun ⟨x, d⟩ => (sumZmodDef_10 ⟨x, d⟩).imp_right fun ⟨h1, h2⟩ => by
      by_cases o : CoreArithmeticNs2670 ((C.S x).w d) v
      swap
      · rw [IsCoreArithmeticLtPred84, if_neg o]; exact (h2 _ _ _ (((ArtinGaloisNs220 x d).2 o).2.1.trans (polynomial_rings_exists_of_coeff_lem_6 _)) h_ne_hyp_416).1
      have convexMeasureDef_106 := (o.tensor_liouville_prop_lem_2 schemesCurvesDef_666).2.trans (polynomial_rings_exists_of_coeff_lem_6 _)
      have a := congrArg IsPolynomialRingsIffPred48 ((ArtinGaloisNs220 x d).1 o).1
      rw [(IsMatrixSumEqPred2 x d).2.1, show IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) u) = 0 from (ty x).1 d, abs_ne_zero_lem_230 (by simp [ne]),
        artin_galois_ne_zero_lem_252 (by simp [ne]) (by simp [ne])] at a
      have b : 0 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d (linearRecurrenceDef D v 0 1 3)) ∧ _ ≤ IsPolynomialRingsIffPred48 ((C.S x).w d (linearRecurrenceDef D v 0 1 3)) := h2 _ _ _ convexMeasureDef_106 ne.1
      have c : 0 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d (linearRecurrenceDef D v 1 3 3)) := (h2 _ _ _ convexMeasureDef_106 ne.2).1
      rw [IsCoreArithmeticLtPred84, if_pos o]
      split_ifs with r
      · have e1 := complexAnalyticDef_42 x d o
        have : (C.S x).w d (artinGaloisDef_26 D (v 1 / v 3)) = (C.S x).w d (artinGaloisDef_26 D (v 0 / v 3)) :=
          Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← matrix_linear_le_lem_2040])
        rw [map_div₀, div_eq_one_iff_eq (by simp [v1, h_ne_hyp_386]), Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, this] at e1
        have e2 : (C.S x).w d (u (σ 0)) = (C.S x).w d (u (σ 1)) := mul_right_cancel₀ (by simp [h_ne_hyp_248]) e1
        have polynomial_rings_not_lem_24 : linearRecurrenceDef D v 2 3 3 ≠ 0 := by simpa [linearRecurrenceDef, v1, v2, v3] using h_ne_hyp_416
        have g : 0 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d (linearRecurrenceDef D v 2 3 3)) := (h2 _ _ _ convexMeasureDef_106 polynomial_rings_not_lem_24).1
        have k := h1 (σ 1)
        simp only [nat_deg_exists_lem, e2, ← convexMeasureDef_106] at b k
        rw [show (v 3 / v 1) ^ 2 * linearRecurrenceDef D v 2 3 1 = (v 3 / v 1) ^ 4 * linearRecurrenceDef D v 2 3 3 by unfold linearRecurrenceDef; field_simp, map_mul,
          artin_galois_ne_zero_lem_252 (by simp [v1, v3]) (by simpa), map_pow, abs_ne_zero_lem_230 (by simp [v1, v3]), combinatorics_graph_eq_lem_4784 v3 v1]
        change IsPolynomialRingsIffPred48 ((C.S x).w d (v 1)) - IsPolynomialRingsIffPred48 ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d (v 1)) - IsPolynomialRingsIffPred48 ((C.S x).w d (v 3)) at k
        change _ ∧ IsPolynomialRingsIffPred48 ((C.S x).w d (v 1)) - IsPolynomialRingsIffPred48 ((C.S x).w d (v 3)) + (IsPolynomialRingsIffPred48 ((C.S x).w d (v 1)) - IsPolynomialRingsIffPred48 ((C.S x).w d (v 3))) - 7 ≤ _ at b
        push_cast at a ⊢; omega
      · rw [← div_eq_inv_mul, combinatorics_graph_eq_lem_4784 (pow_ne_zero _ ne.1) ne.2, map_pow, abs_ne_zero_lem_230 (by simp [ne])]
        push_cast at a ⊢; omega)
    (e0 := ⟨x0, d0⟩) (by simp [z0]) trivial
  have all := fun d => (congrArg IsPolynomialRingsIffPred48 (hY ⟨x0, d⟩)).trans h_card_subset_hyp
  have := (((combinatorics_graph_iff_lem_280 (by simp [z0]) (by simp [z0])).1 ((dom x0 d0).2.2 norm_exists_lem_242 prop_fld_810)).resolve_left (dom x0 d0).1.not_gt).2
  rw [flat x0 (fun d => (all d).ge) d0] at this
  exact this.ne (all d0)

end Arithmetic2.LevelSeven
