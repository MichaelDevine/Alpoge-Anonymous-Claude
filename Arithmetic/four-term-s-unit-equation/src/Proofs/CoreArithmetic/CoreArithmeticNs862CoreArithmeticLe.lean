import Proofs.CoreArithmetic.CoreArithmeticNs862CoreArithmeticNs3124

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F}
  {u θ η : Fin 4 → F} {B : Set F} {T : (F → F) → (F → F) → Set F} {C : CombinatoricsGraphNs340 D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
omit [IsAlgClosed K] [CharZero F] in
theorem MatrixLinearNs626.core_arithmetic_le_lem_36 {IsMvpolyPolyCardExistsPred10 : C.V → Prop} {A : MatrixLinearRingNs4 C → Prop} (R : MatrixLinearNs626 C IsMvpolyPolyCardExistsPred10 A) (f : (F → F) → F) {Y : Γ} (IsPolynomialRingsExistsPred146 : Y ≠ 0)
    (hY : IsPolynomialRingsIffPred48 Y = 0) (hT : ∀ e, f (matrixDef_2 C e) ∈ WittSubspaceNs282 C e) (hC : ∀ x, ¬ IsMvpolyPolyCardExistsPred10 x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).polynomial_rings_lt_lem_158 (f ((C.S x).δ d)) →
      (C.S x).polynomial_rings_lt_lem_158 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).polynomial_rings_lt_lem_158 (f ((C.S x).δ d)))
    (hB : ∀ e : MatrixLinearRingNs4 C, IsMvpolyPolyCardExistsPred10 e.1 → A e → W C e (f (matrixDef_2 C e)) < Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (W C e (f (matrixDef_2 C e)))) (e : MatrixLinearRingNs4 C) (h : A e) :
    W C e (f (matrixDef_2 C e)) < Y := by
  have k := R.le f IsPolynomialRingsExistsPred146 hY hT (fun x a d d' b c => hC x a d d' b c.le) (fun e a b => matrix_linear_mem_lem_1976 _ _ hY (hB e a b).le) hN
  refine (k e h).lt_of_ne fun z => ?_
  obtain ⟨e', a, b⟩ := (R.top f hY hT hC k).ArtinGaloisNs2444 ⟨h, z⟩
  exact (hB e' a b.1).ne b.2
namespace CoreArithmeticNs3124
variable (h : CoreArithmeticNs3124 E u θ η C t) (hz : ∀ x m, ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158 → (C.S x).polynomial_rings_lt_lem_158 (coreArithmeticDef_610 (coreArithmeticDef_26 m u) * MatrixLinearNs332 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) ^ 4) ≤ t ^ 12)
include h
omit [IsAlgClosed K] in
theorem matrix_linear_lt_lem_352 (x : C.V) : (C.S x).polynomial_rings_lt_lem_158 4 < t := by
  rw [show (4 : F) = 2 * 2 by norm_num, map_mul, h.two]; exact mul_lt_of_lt_one_left h.absDef_12 h.lin_indep_iff_of_mvpoly_poly_lem
include hz
omit [IsAlgClosed K] in
theorem core_arithmetic_le_lem_4902 {x : C.V} (a : ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158) {y : F} (p : ArtinGaloisNs1088 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (C.S x).polynomial_rings_lt_lem_158 y) :
    (C.S x).polynomial_rings_lt_lem_158 (y ^ 7 * MatrixLinearNs332 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ)) ≤ (C.S x).polynomial_rings_lt_lem_158 8 := by
  have k := hz x m a
  rw [map_mul, coreArithmeticDef_610, map_div₀, map_mul, map_pow, p.g1, p.g2, mul_one, one_pow, div_one, p.convexMeasureDef_464, ← map_mul, ← h.submoduleDef_184 x] at k
  refine le_of_pow_le_pow_left₀ four_ne_zero zero_le' ?_
  rw [← map_pow, ← map_pow]
  exact ((congrArg (C.S x).polynomial_rings_lt_lem_158 (by ring)).trans_le k).trans_eq (congrArg (C.S x).polynomial_rings_lt_lem_158 (by norm_num))
omit [IsAlgClosed K] in
theorem mvpolyPolyDef_12 {x : C.V} (a : ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158) {y : F} (p : ArtinGaloisNs1088 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (C.S x).polynomial_rings_lt_lem_158 y) (d d' : (C.S x).Dir) :
    (C.S x).polynomial_rings_lt_lem_158 (IsSubmoduleIffPred42 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d') 1 - IsSubmoduleIffPred42 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d) 1) ≤ t ∧
    (C.S x).polynomial_rings_lt_lem_158 (absSumAbsDef (coreArithmeticDef_26 m u) 0 * (coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d') - coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d)) ^ 4) < t ^ 4 ∧
    (y = 1 → (C.S x).polynomial_rings_lt_lem_158 (MatrixLinearNs2444 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d') - MatrixLinearNs2444 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d)) < t) ∧
    (C.S x).polynomial_rings_lt_lem_158 (CoreArithmeticNs820 E (coreArithmeticDef_26 m u) ((C.S x).δ d') - CoreArithmeticNs820 E (coreArithmeticDef_26 m u) ((C.S x).δ d)) ≤ t * max 1 ((C.S x).polynomial_rings_lt_lem_158 (coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 0 3)) := by
  obtain ⟨c, c0, hc⟩ := h.sc
  obtain ⟨φ, hφ⟩ := core_arithmetic_exists_lem_94 (C.S x) d d'
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := p.shift (h.core_arithmetic_le_lem_4902 hz a p) (δ := (C.S x).δ d) (δ' := (C.S x).δ d') (φ := φ / ι c) fun g => by
    rw [hc, Derivation.smul_apply, Algebra.smul_def, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero _).2 c0)]
    exact hφ g
  rw [h.two] at a1 polynomial_rings_le_lem_1128
  refine ⟨a1, ?_, fun z => (a3 z).trans_lt (h.matrix_linear_lt_lem_352 x), polynomial_rings_le_lem_1128⟩
  rw [map_mul, p.convexMeasureDef_464, ← map_mul, show (28 : ℕ) = 7 * 4 from rfl, pow_mul, ← mul_pow, map_pow]
  exact pow_lt_pow_left₀ (a2.trans_lt (h.matrix_linear_lt_lem_352 x)) zero_le' four_ne_zero
theorem core_arithmetic_eq_lem_12950 {e : MatrixLinearRingNs4 C} (a : ConvexMeasureSitesNs2 u m (W C e)) : W C e (CoreArithmeticNs3660 E (coreArithmeticDef_26 m u)) = 1 ∧ W C e (coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 1 3) = 1 := by
  obtain ⟨y, p⟩ := h.IsConvexMeasureExistsPred2 a.up
  have a1 := h.core_arithmetic_eq_lem_166 e (by decide) p.p1
  have a3 := h.core_arithmetic_eq_lem_166 (m := m) e (i := 2) (j := 1) (by decide) ((congrArg (C.S e.1).polynomial_rings_lt_lem_158 (by simp only [mvpolyPolyIdealDef_138, coreArithmeticDef_730]; ring)).trans_le
    ((C.S e.1).polynomial_rings_lt_lem_158.map_sub_le p.p2 p.p1))
  have k : W C e (-(coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 1 3 * coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 2 3 * (coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 2 3 - coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 1 3))) = 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, a1, h.core_arithmetic_eq_lem_166 e (by decide) p.p2, one_mul, one_mul, ← a3]
    simp only [coreArithmeticDef_730, sub_sub_sub_cancel_right]
  exact ⟨((W C e).map_eq_of_sub_lt ((core_arithmetic_eq_zero_lem_950 _ _ norm_eventually_lem_12 ((p.abelianHeightsDef_240 (h.core_arithmetic_le_lem_4902 hz a.up p)).trans_lt p.two)).trans_eq k.symm)).trans k, a1⟩
omit [IsAlgClosed K] [CharZero F] hz in
theorem matrix_linear_ne_zero_lem_16 {e : MatrixLinearRingNs4 C} {v : Valuation F Γ} {z f : F} {n : ℕ} (c : WittSubspaceNs1102 E u θ η C m e v z n) (hf : f ∈ IsMatrixLinearExistsPred212 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e))
    {Y : Γ} (IsPolynomialRingsExistsPred146 : Y ≠ 0) (hY : IsPolynomialRingsIffPred48 Y = 0) (a : W C e f = Y) : v f = 1 :=
  core_arithmetic_iff_lem_882 c.pl (fun z => IsPolynomialRingsExistsPred146 (by rw [← a, z, map_zero])) ((c.tm _ (h.core_arithmetic_mem_lem_262 e m hf)).1.symm.trans ((congrArg IsPolynomialRingsIffPred48 a).trans hY))
theorem val_ne_zero_lem_70 {e : MatrixLinearRingNs4 C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : WittSubspaceNs1102 E u θ η C m e v z n) (a : ConvexMeasureSitesNs2 u m (W C e)) :
    matrixDef_2 C e (absSumAbsDef (coreArithmeticDef_26 m u) 0) / absSumAbsDef (coreArithmeticDef_26 m u) 0 ∈ v.valuationSubring ∧ v (absSumAbsDef (coreArithmeticDef_26 m u) 0 * coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e) ^ 4) ≤ 1 ∧
      (n ≠ 0 → v (absSumAbsDef (coreArithmeticDef_26 m u) 0 * coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e) ^ 4) = 1 → n = 8) := by
  have x0 : matrixDef_2 C e (absSumAbsDef (coreArithmeticDef_26 m u) 0) / absSumAbsDef (coreArithmeticDef_26 m u) 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (matrix_linear_iff_lem_1166 v (c.reg.toPolynomialRingsNs280.matrixLinearDef_936 0))]; exact c.hd _
  obtain ⟨r, hr, e0⟩ := prime_exists_lem_40 (c.hd (absDef_14 E (coreArithmeticDef_26 m u)))
  obtain ⟨b, mvpoly_poly_eq_lem_1986, b', polynomial_rings_eq_lem_4406, e1⟩ := c.reg.absDef_186 (fun z => by simpa [z] using (h.core_arithmetic_eq_lem_12950 hz a).1) hr (zero_mem _)
    (by linear_combination e0) x0
  have := lead (X := coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e)) c.pl c.ht c.reg.IsConvexMeasureEqPred148 (c.reg.toPolynomialRingsNs280.matrixLinearDef_936 0) c.hm (neg_mem c.reg.core_arithmetic_le_lem_14.2.1) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    (by rwa [c.reg.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922]) c.or
  exact ⟨x0, this.1, this.2.1⟩
omit [IsAlgClosed K] in
theorem valDef_38 {x : C.V} (a : ConvexMeasureNs1152 u (C.S x)) (m : Fin 4) : CoreArithmeticNs2588 E (C.S x) (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (C.q x) := by
  have b := h.toArtinGaloisNs452.subsetEqualIndicator a
  have g : ∀ i, absSumAbsDef (coreArithmeticDef_26 m u) i = -u (coreArithmeticDef_26 m id i) / u (coreArithmeticDef_26 m id 3) := fun i => by rw [absSumAbsDef, core_arithmetic_ne_lem_212 u m i, core_arithmetic_ne_lem_212 u m 3]
  refine ⟨h.polynomial_rings_nonempty_lem b m, h.core_arithmetic_le_lem_4902 hz (b.IsAnalyticLtPred m) (h.polynomial_rings_nonempty_lem b m), C.frob x, ?_, fun d => ?_, fun i => ?_, ?_⟩
  · choose s k hk using h.hs x
    exact ⟨fun i => s (coreArithmeticDef_26 m id i) (coreArithmeticDef_26 m id 3), fun i => k (coreArithmeticDef_26 m id i) (coreArithmeticDef_26 m id 3), fun d i => by
      rw [core_arithmetic_ne_lem_212 θ m i, core_arithmetic_ne_lem_212 θ m 3, core_arithmetic_ne_lem_212 η m i, core_arithmetic_ne_lem_212 η m 3]; exact hk _ _ d⟩
  · rw [g, g, g]
    exact ⟨h.hH x b d _ _ _ (core_arithmetic_ne_lem_228 m _ _ (by decide)) (core_arithmetic_ne_lem_228 m _ _ (by decide)) (core_arithmetic_ne_lem_228 m _ _ (by decide)),
      h.hH x b d _ _ _ (core_arithmetic_ne_lem_228 m _ _ (by decide)) (core_arithmetic_ne_lem_228 m _ _ (by decide)) (core_arithmetic_ne_lem_228 m _ _ (by decide))⟩
  · obtain ⟨⟨c1, e1⟩, -⟩ := h.matrix_linear_le_lem_368 (coreArithmeticDef_26 m id i)
    obtain ⟨⟨c2, e2⟩, -⟩ := h.matrix_linear_le_lem_368 (coreArithmeticDef_26 m id 3)
    exact ⟨c1 - c2, by rw [core_arithmetic_ne_lem_212 θ m i, core_arithmetic_ne_lem_212 θ m 3, e1, e2, map_sub]⟩
  · obtain ⟨i, j, -, c⟩ := a
    have k : ∀ m i : Fin 4, coreArithmeticDef_26 m id (coreArithmeticDef_26 m id i) = i := by decide
    exact ⟨coreArithmeticDef_26 m id i, coreArithmeticDef_26 m id j, by rw [core_arithmetic_ne_lem_212 u m (coreArithmeticDef_26 m id i), core_arithmetic_ne_lem_212 u m (coreArithmeticDef_26 m id j), k, k]; exact c⟩
theorem polynomial_rings_prop_lem_186 (hw : ∀ e m, CoreArithmeticNs3798 u m (W C e) → W C e (coreArithmeticDef_610 (coreArithmeticDef_26 m u) * MatrixLinearNs332 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) ^ 4) ≤ t ^ 12) : False := by
  have N := h.toArtinGaloisNs452
  haveI := C.finite
  have d0 := fun x => (N.derivDef_6 x).some
  obtain ⟨x0, matrix_linear_lt_lem_128, top⟩ := Set.exists_max_image {x | ConvexMeasureNs1152 u (C.S x)}
    (fun x => max t ((C.S x).polynomial_rings_lt_lem_158 (MatrixLinearNs2444 E u θ η ((C.S x).δ (d0 x))))) (Set.toFinite _) (N.mv.elim fun e a => ⟨e.1, a⟩)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max t ((C.S x0).polynomial_rings_lt_lem_158 (MatrixLinearNs2444 E u θ η ((C.S x0).δ (d0 x0)))) := ⟨_, rfl⟩
  rw [← hY] at top
  have artinGaloisDef_682 : t ≤ Y := hY ▸ le_max_left _ _
  have IsPolynomialRingsExistsPred146 := h.absDef_12.trans_le artinGaloisDef_682
  obtain ⟨y, hy⟩ : ∃ y : K, (C.S x0).polynomial_rings_lt_lem_158 (ι y) = Y := by
    rcases max_choice t ((C.S x0).polynomial_rings_lt_lem_158 (MatrixLinearNs2444 E u θ η ((C.S x0).δ (d0 x0)))) with c | c <;> rw [hY, c]
    exacts [⟨2, by rw [map_ofNat, h.two]⟩, ((C.S x0).scale _).imp fun _ z => z.symm]
  have h_card_subset_hyp : IsPolynomialRingsIffPred48 Y = 0 := by rw [← hy, (C.S x0).prop_fld_810]
  have h_step_hyp_19710 : IsPolynomialRingsIffPred48 (Y ^ 4) = 0 := by rw [← hy, ← map_pow, (C.S x0).prop_fld_810]
  have la : ∀ x, ConvexMeasureNs1152 u (C.S x) → ∀ d m,
      (C.S x).polynomial_rings_lt_lem_158 (MatrixLinearNs2444 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d) - MatrixLinearNs2444 E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).polynomial_rings_lt_lem_158 (coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d) - MatrixLinearNs2444 E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).polynomial_rings_lt_lem_158 (MatrixLinearNs2444 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d)) ≤ Y ∧ (C.S x).polynomial_rings_lt_lem_158 (IsSubmoduleIffPred42 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d) 1) ≤ Y := fun x a d m => by
    have v := h.valDef_38 hz a 0
    have mvpoly_poly_eq_lem_1986 : (C.S x).polynomial_rings_lt_lem_158 (MatrixLinearNs2444 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d) - MatrixLinearNs2444 E u θ η ((C.S x).δ d)) < t :=
      (v.pt.core_arithmetic_le_lem_4662 v.hz (core_arithmetic_prop_lem_3816 _ d) m).trans_lt (h.matrix_linear_lt_lem_352 x)
    have polynomial_rings_eq_lem_4406 : (C.S x).polynomial_rings_lt_lem_158 (MatrixLinearNs2444 E u θ η ((C.S x).δ d) - MatrixLinearNs2444 E u θ η ((C.S x).δ (d0 x))) < t :=
      (h.mvpolyPolyDef_12 hz ((N.subsetEqualIndicator a).IsAnalyticLtPred 0) v.pt (d0 x) d).2.2.1 rfl
    have polynomial_rings_eq_lem_3516 := ((C.S x).polynomial_rings_lt_lem_158.map_add_lt mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).trans_le artinGaloisDef_682
    rw [sub_add_sub_cancel] at polynomial_rings_eq_lem_3516
    have polynomial_rings_exists_lem_690 := (C.S x).polynomial_rings_lt_lem_158.map_add_le polynomial_rings_eq_lem_3516.le ((le_max_right _ _).trans (top x a))
    rw [sub_add_cancel] at polynomial_rings_exists_lem_690
    obtain ⟨core_arithmetic_le_lem_4402, val_fld_2500⟩ := (h.valDef_38 hz a m).matrix_linear_eq_lem_2192 d ((h.two x).trans_le artinGaloisDef_682) polynomial_rings_exists_lem_690
    have val_fld_2352 := (C.S x).polynomial_rings_lt_lem_158.map_add_lt val_fld_2500 polynomial_rings_eq_lem_3516
    rw [sub_add_sub_cancel] at val_fld_2352
    exact ⟨polynomial_rings_eq_lem_3516, val_fld_2352, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩
  have submoduleDef_132 : ∀ {A : MatrixLinearRingNs4 C → Prop} (m : Fin 4), MatrixLinearNs626 C (fun x => ConvexMeasureNs1152 u (C.S x)) A → (∀ e, A e → ConvexMeasureSitesNs2 u m (W C e)) →
      ∀ e, A e → W C e (IsSubmoduleIffPred42 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e) 1) ≤ Y := fun m R o => R.le (fun δ => IsSubmoduleIffPred42 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) δ 1) IsPolynomialRingsExistsPred146.ne' h_card_subset_hyp
    (fun e => h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212])) (fun x _ d d' a b => by
      obtain ⟨z, p⟩ := h.IsConvexMeasureExistsPred2 (o _ a).up
      exact ((h.mvpolyPolyDef_12 hz (o _ a).up p d d').1.trans artinGaloisDef_682).trans_lt b) (fun e a _ => (la e.1 a e.2 m).2.2.2)
    fun e a => h.fin (o e a) (h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212])) (fun R r _ g => r.core_arithmetic_le_lem_14.2.2 g) fun v z n c =>
      c.reg.core_arithmetic_le_lem_14.2.2 (complex_analytic_prop_lem_94 (h.matrix_linear_ne_zero_lem_16 c (by simp [IsMatrixLinearExistsPred212]) one_ne_zero norm_eventually_lem_12 (h.core_arithmetic_eq_lem_12950 hz (o e a)).1))
  have contDef_18 := N.core_arithmetic_eq_lem_738.le (fun δ => MatrixLinearNs2444 E (coreArithmeticDef_26 0 u) (coreArithmeticDef_26 0 θ) (coreArithmeticDef_26 0 η) δ) IsPolynomialRingsExistsPred146.ne' h_card_subset_hyp (fun e => h.core_arithmetic_mem_lem_262 e 0 (by simp [IsMatrixLinearExistsPred212]))
    (fun x _ d d' a b => (((h.mvpolyPolyDef_12 hz (a.IsAnalyticLtPred 0).up (h.polynomial_rings_nonempty_lem (fun i => core_arithmetic_eq_lem_21782 _ d (a i)) 0) d d').2.2.1 rfl).trans_le artinGaloisDef_682).trans b)
    (fun e a _ => (la e.1 a e.2 0).2.2.1) fun e a => h.fin (a.IsAnalyticLtPred 0) (h.core_arithmetic_mem_lem_262 e 0 (by simp [IsMatrixLinearExistsPred212]))
      (fun R r g _ => (r.ncard_supp_eq_zero_of_lin_indep_lem g).2.2.2.1) fun v z n c => (c.reg.ncard_supp_eq_zero_of_lin_indep_lem (h.val_mem_lem_82 c a)).2.2.2.1
  have abelianHeightsDef_244 : ∀ m x, ¬ ConvexMeasureNs1152 u (C.S x) → ∀ d d', CoreArithmeticNs3798 u m (W C ⟨x, d⟩) →
      Y ^ 4 ≤ (C.S x).polynomial_rings_lt_lem_158 (absSumAbsDef (coreArithmeticDef_26 m u) 0 * coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d) ^ 4) → (C.S x).polynomial_rings_lt_lem_158 (absSumAbsDef (coreArithmeticDef_26 m u) 0 * coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d') ^ 4 -
        absSumAbsDef (coreArithmeticDef_26 m u) 0 * coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d) ^ 4) < (C.S x).polynomial_rings_lt_lem_158 (absSumAbsDef (coreArithmeticDef_26 m u) 0 * coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) ((C.S x).δ d) ^ 4) := fun m x _ d d' a b => by
    obtain ⟨z, p⟩ := h.IsConvexMeasureExistsPred2 (N.core_arithmetic_le_lem_4224 _ m a).up
    exact core_arithmetic_lt_lem_690 _ (((h.mvpolyPolyDef_12 hz (N.core_arithmetic_le_lem_4224 _ m a).up p d d').2.1.trans_le (pow_le_pow_left' artinGaloisDef_682 4)).trans_le b)
  have cardDef_120 := fun m => (N.core_arithmetic_eq_lem_7108 m).le (fun δ => absSumAbsDef (coreArithmeticDef_26 m u) 0 * coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) δ ^ 4) (pow_pos IsPolynomialRingsExistsPred146 4).ne' h_step_hyp_19710
    (fun e => h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212])) (fun x a d d' b c => abelianHeightsDef_244 m x a d d' b c.le) (fun e a _ => by
      have := (C.S e.1).polynomial_rings_lt_lem_158.map_add_le (la e.1 a e.2 m).2.1.le ((le_max_right _ _).trans (top _ a))
      rw [sub_add_cancel] at this
      rw [map_mul, (N.subsetEqualIndicator a).matrixLinearDef_936 h.ne, one_mul, map_pow]; exact pow_le_pow_left' this 4)
    fun e a => h.fin (N.core_arithmetic_le_lem_4224 e m a) (h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212]))
      (fun R r g _ => (r.ncard_supp_eq_zero_of_lin_indep_lem g).2.2.2.2.1 fun z => by simpa [z] using (h.core_arithmetic_eq_lem_12950 hz (N.core_arithmetic_le_lem_4224 e m a)).1)
      fun v z n c => (h.val_ne_zero_lem_70 hz c (N.core_arithmetic_le_lem_4224 e m a)).2.1
  obtain ⟨e0, m, s0, linear_recurrence_eq_lem_476⟩ : ∃ (e : MatrixLinearRingNs4 C) (m : Fin 4), CoreArithmeticNs3798 u m (W C e) ∧ W C e (absSumAbsDef (coreArithmeticDef_26 m u) 0 * coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e) ^ 4) = Y ^ 4 := by
    obtain ⟨L, hL⟩ : ∃ L, L = MatrixLinearNs2444 E u θ η ((C.S x0).δ (d0 x0)) * ι y⁻¹ := ⟨_, rfl⟩
    have sc : ∀ (w : Valuation F Γ) x, w (ι y) = Y → w (x * ι y⁻¹) = w x / Y := fun w x a => by
      rw [map_inv₀, ← div_eq_mul_inv, map_div₀, a]
    have wittSubspaceDef_1018 := fun d => (core_arithmetic_lt_lem_44 (C.S x0) d y).trans hy
    have L1 : (C.S x0).polynomial_rings_lt_lem_158 L ≤ 1 := by rw [hL, sc _ _ hy, div_le_one₀ IsPolynomialRingsExistsPred146, hY]; exact le_max_right _ _
    have norm_sum_eq_lem_28 : ∀ {X}, (C.S x0).polynomial_rings_lt_lem_158 (X - MatrixLinearNs2444 E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).polynomial_rings_lt_lem_158 (X * ι y⁻¹ - L) < 1 :=
      fun a => by rwa [hL, ← sub_mul, sc _ _ hy, div_lt_one₀ IsPolynomialRingsExistsPred146]
    have IsArtinGaloisEqPred1428 := N.subsetEqualIndicator matrix_linear_lt_lem_128
    have h_step_hyp_25160 : ∀ j, (C.S x0).polynomial_rings_lt_lem_158 (absSumAbsDef u j) = 1 := (matrix_linear_le_lem_16 (h.polynomial_rings_nonempty_lem IsArtinGaloisEqPred1428 0)).1
    have val : ∀ d m {X}, ConvexMeasureSitesNs2 u m ((C.S x0).w d) → (C.S x0).polynomial_rings_lt_lem_158 L = 1 →
        (C.S x0).polynomial_rings_lt_lem_158 (X - MatrixLinearNs2444 E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).w d (absSumAbsDef u 0 * absSumAbsDef u 1 * absSumAbsDef u 2 * L ^ 4) =
          (C.S x0).w d (absSumAbsDef (coreArithmeticDef_26 m u) 0 * X ^ 4) / Y ^ 4 * (C.S x0).w d (absSumAbsDef u (coreArithmeticDef_26 m id 3)) ^ 4 := fun d m X a b c => by
      rw [core_arithmetic_eq_lem_12876 h.ne m, map_mul, map_mul, map_mul, map_mul, map_mul, a.sum_eq_lem_26 h.ne (i := 1) (by decide),
        a.sum_eq_lem_26 h.ne (i := 2) (by decide), map_pow, map_pow, map_pow, ← sum_ne_zero_of_abs_lem _ d ((norm_sum_eq_lem_28 c).trans_eq b.symm), sc _ _ (wittSubspaceDef_1018 d),
        mul_one, mul_one, div_pow, mul_right_comm, mul_div_assoc]
    have matrix_linear_le_lem_2338 : (C.S x0).polynomial_rings_lt_lem_158 L < 1 → (C.S x0).polynomial_rings_lt_lem_158 (absSumAbsDef u 0 * absSumAbsDef u 1 * absSumAbsDef u 2 * L ^ 4) < 1 := fun a => by
      rw [map_mul, map_mul, map_mul, h_step_hyp_25160, h_step_hyp_25160, h_step_hyp_25160, map_pow, one_mul, one_mul, one_mul]
      exact pow_lt_one₀ zero_le' a four_ne_zero
    have v : CoreArithmeticNs2588 E (C.S x0) u θ η (C.q x0) := h.valDef_38 hz matrix_linear_lt_lem_128 0
    obtain ⟨d, i, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := v.exit ((C.prop_fld_2232 x0).imp fun _ a => ⟨a.1, a.2.1, fun g matrixLinearDef_936 b d =>
        ⟨(a.2.2 g matrixLinearDef_936 b d).1, (a.2.2 g matrixLinearDef_936 b d).2.1, fun z => z.elim⟩⟩) (y := y⁻¹) (L := L)
      (show (C.S x0).polynomial_rings_lt_lem_158 _ ≤ 1 by rwa [sc _ _ hy, div_le_one₀ IsPolynomialRingsExistsPred146, h.two]) L1
      (by
        rw [hL, sc _ _ hy, sc _ _ hy, div_eq_one_iff_eq IsPolynomialRingsExistsPred146.ne', div_eq_one_iff_eq IsPolynomialRingsExistsPred146.ne', h.two, hY]
        exact (max_choice _ _).imp Eq.symm Eq.symm)
      (fun d => norm_sum_eq_lem_28 (la x0 matrix_linear_lt_lem_128 d 0).1) (fun d a => by
        have a' : ∀ i, (C.S x0).w d (u i) = (C.S x0).w d (u 3) := fun i => by
          have := a i
          rwa [absSumAbsDef, map_div₀, Valuation.map_neg, div_eq_one_iff_eq (matrix_linear_iff_lem_1166 _ (h.ne 3)).ne'] at this
        have un : CoreArithmeticNs1252 u (W C ⟨x0, d⟩) := fun i => core_arithmetic_iff_lem_402.2 fun j => ((a' j).trans (a' i).symm).le
        refine ⟨L1.lt_or_eq.elim (fun c => (core_arithmetic_eq_zero_lem_950 _ d norm_eventually_lem_12 c).le) fun c => ?_, ?_⟩
        · rw [← sum_ne_zero_of_abs_lem _ d ((norm_sum_eq_lem_28 (la x0 matrix_linear_lt_lem_128 d 0).1).trans_eq c.symm), sc _ _ (wittSubspaceDef_1018 d), div_le_one₀ IsPolynomialRingsExistsPred146]; exact contDef_18 _ un
        · rw [sc _ _ (wittSubspaceDef_1018 d), div_le_one₀ IsPolynomialRingsExistsPred146]; exact submoduleDef_132 0 N.core_arithmetic_eq_lem_738 (fun _ z => z.IsAnalyticLtPred 0) _ un)
      fun d => by
        rcases L1.lt_or_eq with c | c
        · exact ⟨3, by
            rw [← map_pow]; exact (CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d ((matrix_linear_le_lem_2338 c).trans_eq (by rw [map_pow, h_step_hyp_25160, one_pow]))).le⟩
        rcases core_arithmetic_exists_lem_1122 ((C.S x0).w d) u with a | ⟨m, a⟩
        · refine ⟨_, (val d 0 (a.IsAnalyticLtPred 0) c (la x0 matrix_linear_lt_lem_128 d 0).1).trans_le (mul_le_of_le_one_left' ?_)⟩
          rw [div_le_one₀ (pow_pos IsPolynomialRingsExistsPred146 4), map_mul, a.matrixLinearDef_936 h.ne, one_mul, map_pow]
          exact pow_le_pow_left' (contDef_18 ⟨x0, d⟩ a) 4
        · exact ⟨_, (val d m (N.core_arithmetic_le_lem_4224 ⟨x0, d⟩ m a) c (la x0 matrix_linear_lt_lem_128 d m).2.1).trans_le
            (mul_le_of_le_one_left' ((div_le_one₀ (pow_pos IsPolynomialRingsExistsPred146 4)).2 (cardDef_120 m ⟨x0, d⟩ a)))⟩
    rw [absSumAbsDef, map_div₀, Valuation.map_neg, div_lt_one₀ (matrix_linear_iff_lem_1166 _ (h.ne 3))] at mvpoly_poly_eq_lem_1986
    have a : CoreArithmeticNs3798 u i (W C ⟨x0, d⟩) := mvpoly_poly_eq_lem_1986.trans_le (combinatorics_graph_le_lem_174 _ _ _)
    rw [val d i (N.core_arithmetic_le_lem_4224 _ i a) (L1.lt_or_eq.resolve_left fun c => polynomial_rings_eq_lem_3516.not_gt (core_arithmetic_eq_zero_lem_950 _ d norm_eventually_lem_12 (matrix_linear_le_lem_2338 c)))
      (la x0 matrix_linear_lt_lem_128 d i).2.1] at polynomial_rings_eq_lem_3516
    exact ⟨⟨x0, d⟩, i, a, le_antisymm (cardDef_120 i _ a) ((one_le_div₀ (pow_pos IsPolynomialRingsExistsPred146 4)).1
      (polynomial_rings_eq_lem_3516.trans (mul_le_of_le_one_right' (pow_le_one' (polynomial_rings_eq_lem_4406 _) 4))))⟩
  have R := (N.core_arithmetic_eq_lem_7108 m).top (fun δ => absSumAbsDef (coreArithmeticDef_26 m u) 0 * coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) δ ^ 4) h_step_hyp_19710 (fun e => h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212])) (abelianHeightsDef_244 m) (cardDef_120 m)
  have h_ne_zero_hyp_1104 : ∀ {e v z n}, WittSubspaceNs1102 E u θ η C m e v z n → CoreArithmeticNs3798 u m (W C e) ∧ W C e (absSumAbsDef (coreArithmeticDef_26 m u) 0 * coreArithmeticDef_1412 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e) ^ 4) = Y ^ 4 →
      n = 0 ∨ n = 8 := fun c a => (Classical.em _).imp_right fun n0 => (h.val_ne_zero_lem_70 hz c (N.core_arithmetic_le_lem_4224 _ m a.1)).2.2 n0
    (h.matrix_linear_ne_zero_lem_16 c (by simp [IsMatrixLinearExistsPred212]) (pow_pos IsPolynomialRingsExistsPred146 4).ne' h_step_hyp_19710 a.2)
  have matrixLinearDef_936 : ∀ e, CoreArithmeticNs3798 u m (W C e) → W C e (absSumAbsDef (coreArithmeticDef_26 m u) 0) < 1 := fun e a => ((N.core_arithmetic_le_lem_4224 e m a).matrixLinearDef_936 h.ne).2.2 a
  have h_eq_hyp_1870 := R.core_arithmetic_le_lem_36 (fun _ => absSumAbsDef (coreArithmeticDef_26 m u) 0 * coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 0 3 ^ 8) one_ne_zero norm_eventually_lem_12 (fun e => h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212]))
    (fun _ _ _ _ _ a => statement_type_bridge (zero_lt_one.trans_le a)) (fun e a b => by
      rw [map_mul, map_pow, h.core_arithmetic_eq_lem_166 e (by decide) ((matrix_linear_le_lem_16 (h.polynomial_rings_nonempty_lem (N.subsetEqualIndicator a) m)).2 0 (by decide)).1, one_pow, mul_one]
      exact matrixLinearDef_936 e b.1)
    fun e a => h.fin (N.core_arithmetic_le_lem_4224 e m a.1) (h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212])) (fun R r g _ => (r.ncard_supp_eq_zero_of_lin_indep_lem g).2.2.2.2.2.1) fun v z n c => by
      simpa [c.reg.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922] using core_arithmetic_le_of_val_lem c.pl c.ht c.reg.IsConvexMeasureEqPred148 (c.reg.toPolynomialRingsNs280.matrixLinearDef_936 0) c.hm (one_mem _) (zero_mem _)
        ((h_ne_zero_hyp_1104 c a).imp_right Eq.ge)
  have h_le_hyp_2194 := R.core_arithmetic_le_lem_36 (fun δ => absSumAbsDef (coreArithmeticDef_26 m u) 0 * CoreArithmeticNs820 E (coreArithmeticDef_26 m u) δ ^ 8) (pow_pos h.absDef_12 8).ne' (h.tod 8) (fun e => h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212]))
    (fun x nb d d' a b => by
      have o := (N.core_arithmetic_le_lem_4224 _ m a.1).up
      obtain ⟨z, p⟩ := h.IsConvexMeasureExistsPred2 o
      refine core_arithmetic_lt_lem_690 _ (lt_of_lt_of_le ?_ b)
      rw [map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (h.mvpolyPolyDef_12 hz o p d d').2.2.2 8)).trans_lt ?_
      rw [mul_pow, mul_left_comm]
      refine mul_lt_of_lt_one_right (pow_pos h.absDef_12 8) ?_
      rcases max_choice 1 ((C.S x).polynomial_rings_lt_lem_158 (coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 0 3)) with c | c <;> rw [c]
      · rw [one_pow, mul_one]; exact (o.matrixLinearDef_936 h.ne).2.2 (N.matrix_linear_mem_lem_908 nb a.1)
      · rw [← map_pow, ← map_mul]; exact core_arithmetic_ne_zero_lem_778 _ d norm_eventually_lem_12 fun d' => h_eq_hyp_1870 ⟨x, d'⟩ (R.inner x nb d d' a))
    (fun e a b => by
      rw [map_mul, map_pow]
      exact (mul_le_mul' le_rfl (pow_le_pow_left' (((h.valDef_38 hz a m).combinatoricsGraphDef_306 e.2).trans_eq (h.absDef_436 e)) 8)).trans_lt
        (mul_lt_of_lt_one_left (pow_pos h.absDef_12 8) (matrixLinearDef_936 e b.1)))
    fun e a => h.fin (N.core_arithmetic_le_lem_4224 e m a.1) (h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212])) (fun R r g _ => (r.ncard_supp_eq_zero_of_lin_indep_lem g).2.2.2.2.2.2) fun v z n c => by
      have := core_arithmetic_le_of_val_lem c.pl c.ht c.reg.IsConvexMeasureEqPred148 (c.reg.toPolynomialRingsNs280.matrixLinearDef_936 0) c.hm (neg_mem (c.reg.all 1 (by decide)).2.2.2)
        (mul_mem (h.val_ne_zero_lem_70 hz c (N.core_arithmetic_le_lem_4224 e m a.1)).1 (c.reg.all 1 (by decide)).1) ((h_ne_zero_hyp_1104 c a).imp_right Eq.ge)
      rw [c.reg.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922] at this
      exact (congrArg v (by rw [CoreArithmeticNs820]; ring)).trans_le this
  have t1 := fun e => h.tm e m 1 (by simp [IsMatrixLinearExistsPred212]) (absSumAbsDef (coreArithmeticDef_26 m u) 0) (by simp [IsMatrixLinearExistsPred212])
  have fin := R.le (fun _ => 1 / absSumAbsDef (coreArithmeticDef_26 m u) 0) one_ne_zero norm_eventually_lem_12 t1 (fun _ _ _ _ _ => statement_type_bridge)
    (fun e a _ => by rw [map_div₀, (N.subsetEqualIndicator a).matrixLinearDef_936 h.ne, map_one, div_one])
    (fun e a => h.fin (N.core_arithmetic_le_lem_4224 e m a.1) (t1 e) (fun R _ g _ => by rw [one_div]; exact g.2) fun v z n c => by
      have o := N.core_arithmetic_le_lem_4224 e m a.1
      rcases h_ne_zero_hyp_1104 c a with rfl | rfl
      · rw [map_div₀, core_arithmetic_iff_lem_882 c.pl (c.reg.toPolynomialRingsNs280.matrixLinearDef_936 0) c.hm, map_one, div_one]
      refine ((matrix_linear_prop_of_mvpoly_poly_lem_14 c.pl c.ht c.reg c.hd c.hm (fun x hx y hy b => ?_)
        (h.matrix_linear_ne_zero_lem_16 c (by simp [IsMatrixLinearExistsPred212]) one_ne_zero norm_eventually_lem_12 (h.core_arithmetic_eq_lem_12950 hz o).1) (h.matrix_linear_ne_zero_lem_16 c (by simp [IsMatrixLinearExistsPred212]) one_ne_zero norm_eventually_lem_12 (h.core_arithmetic_eq_lem_12950 hz o).2)
        (h.matrix_linear_ne_zero_lem_16 c (by simp [IsMatrixLinearExistsPred212]) (pow_pos IsPolynomialRingsExistsPred146 4).ne' h_step_hyp_19710 a.2) ((h.absDef_436 e).trans_lt h.lin_indep_iff_of_mvpoly_poly_lem) (h.core_arithmetic_eq_lem_12950 hz o).1 (h.core_arithmetic_eq_lem_12950 hz o).2
        ((h.absDef_436 e).trans_le artinGaloisDef_682) ?_ (submoduleDef_132 m (N.core_arithmetic_eq_lem_7108 m) (fun e => N.core_arithmetic_le_lem_4224 e m) e a.1) (by rw [h.absDef_436]; exact h_le_hyp_2194 e a)).ne a.2).elim
      · rcases eq_or_ne y 0 with rfl | sumDef_200
        · rw [map_zero] at b ⊢; exact matrix_linear_iff_lem_1166 _ (v.ne_zero_iff.1 b.ne')
        · refine lt_of_not_ge fun k => b.not_ge ?_
          have := (c.tm _ (h.tm e m x hx y hy)).2 (by rwa [map_div₀, div_le_one₀ (matrix_linear_iff_lem_1166 _ sumDef_200)])
          rwa [map_div₀, div_le_one₀ (matrix_linear_iff_lem_1166 _ sumDef_200)] at this
      · have := hw e m a.1
        rw [map_mul, coreArithmeticDef_610, map_div₀, map_mul, map_pow, o.sum_eq_lem_26 h.ne (i := 1) (by decide), o.sum_eq_lem_26 h.ne (i := 2) (by decide),
          mul_one, one_pow, div_one, ← map_mul] at this
        rwa [h.absDef_436]) e0 ⟨s0, linear_recurrence_eq_lem_476⟩
  rw [map_div₀, map_one, div_le_one₀ (matrix_linear_iff_lem_1166 _ ((h.dt.coreArithmeticDef_26 m).matrixLinearDef_936 0))] at fin
  exact fin.not_gt (matrixLinearDef_936 e0 s0)
omit hz in
theorem matrix_eq_zero_lem_78 {e : MatrixLinearRingNs4 C} {v : Valuation F Γ} (b : IsCoreArithmeticExistsPred140 (C.S e.1) (C.q e.1 e.2) (WittSubspaceNs282 C e) e.2 v) (i : Fin 4) :
    nat_deg_exists_lem v u i = 0 ∨ nat_deg_exists_lem v u i = 8 := by
  by_cases a : CoreArithmeticNs3798 u i (W C e)
  · obtain ⟨z, n, c⟩ := h.core_arithmetic_exists_lem_920 (h.core_arithmetic_le_lem_4224 e i a) b
    have := h.convexMeasureDef_712.resolve_left (fun k => h.polynomial_rings_prop_lem_186 k.2 k.1) e i a v z n c
    rw [c.ord]; omega
  · left
    rw [nat_deg_exists_lem, core_arithmetic_eq_lem_512 h.ne (fun i j => (b.2.2.2.2 _ (h.IsMvpolyPolyCoeffNeZeroPred e i j)).2) (le_antisymm (combinatorics_graph_le_lem_174 _ _ _) (not_lt.1 a)), sub_self]
end CoreArithmeticNs3124

end Arithmetic2.CoreArithmeticNs862
