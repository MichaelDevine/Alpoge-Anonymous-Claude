import Proofs.CoreArithmetic.ConvexMeasureNs670StepsAbelianHeightsLe
import Proofs.CoreArithmetic.CoreArithmeticNs1250CoreArithmeticLe

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780.MatrixLinearNs126
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2938 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2090 Arithmetic2.ArtinGaloisNs780.ConvexMeasureNs670 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs1250

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {sum_eq_lem_2612 : (F → F) → Set F}
  {C : Complex 2 K F D base sum_eq_lem_2612} {IsCoreArithmeticEqPred2136 : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem core_arithmetic_lt_lem_518 (hN : ∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) (hF : ConvexMeasureNs1988 C IsCoreArithmeticEqPred2136 t k θ) (hθ : θ < 0) (matrix_linear_exists_lem_1318 : t ≠ 0)
    {m : F} (hm : m = 1 ∨ m = t) {z : C.V} {d : (C.S z).Dir}
    (hI : (C.S z).w d m = max 1 ((C.S z).w d t)) (hz : ¬ IsAbsMemPred56 C t z ∨ matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0) (d' : (C.S z).Dir) :
    (C.S z).polynomial_rings_lt_lem_158 ((IsCoreArithmeticEqPred2136 ((C.S z).δ d') - IsCoreArithmeticEqPred2136 (C.S z).δ0) / m ^ k) < 1 := by
  by_cases h0 : IsCoreArithmeticEqPred2136 ((C.S z).δ d') - IsCoreArithmeticEqPred2136 (C.S z).δ0 = 0
  · rw [h0, zero_div, map_zero]; exact zero_lt_one
  have cl := hF.cl z d'
  rcases cl with c | c
  · exact absurd ((Valuation.zero_iff _).1 c) h0
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, matrix_linear_exists_lem_1318]
  have n := (Valuation.ne_zero_iff (C.S z).polynomial_rings_lt_lem_158).2 (div_ne_zero h0 (pow_ne_zero k m0))
  refine polynomial_rings_le_lem_1120 n ?_
  rcases hz with hz | hz
  · rw [(combinatoricsGraphDef C hN k matrix_linear_exists_lem_1318 h0 hm hz hI).1]; unfold val_exists_lem; linarith
  · have mkPlacedTensor : (C.S z).polynomial_rings_lt_lem_158 t ≠ 0 := (Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318
    have lm : matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 m) = 0 := by
      rcases hm with rfl | rfl
      · rw [map_one, matrix_linear_eq_zero_lem_146]
      · exact hz
    rw [core_arithmetic_eq_lem_4638 k ((Valuation.ne_zero_iff _).2 h0) ((Valuation.ne_zero_iff _).2 m0)]
    rw [hz, max_self, mul_zero, add_zero] at c
    rw [lm, mul_zero, sub_zero]; linarith

theorem core_arithmetic_lt_lem_536 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a - b) < 1 :=
  lt_of_le_of_lt (w.map_sub a b) (max_lt ha hb)
theorem core_arithmetic_ne_zero_lem_416 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a + b) < 1 :=
  lt_of_le_of_lt (w.map_add a b) (max_lt ha hb)

theorem core_arithmetic_prop_of_norm_lem_12 (hN : ∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) (hF : ConvexMeasureNs1988 C IsCoreArithmeticEqPred2136 t k θ) (hθ : θ < 0) (matrix_linear_exists_lem_1318 : t ≠ 0) (val_prod_le_lem_4 : t ∈ base)
    {m : F} (hm : m = 1 ∨ m = t) (h_step_hyp_20156 : ∀ δ, IsCoreArithmeticEqPred2136 δ / m ^ k ∈ sum_eq_lem_2612 δ) (hb : ∀ z, coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ sum_eq_lem_2612 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : CoreArithmeticNs24 C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (core_arithmetic_eq_lem_15176 : (C.S e1.1).w e1.2 (IsCoreArithmeticEqPred2136 ((C.S e1.1).δ e1.2) / m ^ k - ι c) < 1) :
    (C.S e2.1).w e2.2 (IsCoreArithmeticEqPred2136 ((C.S e2.1).δ e2.2) / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    have h_step_hyp_21206 : (C.S e1.1).δ e1.2 = (C.S e2.1).δ e2.2 := (C.edge _ _ he).1
    rw [← h_step_hyp_21206]
    refine hlast _ _ he _ (h_step_hyp_20156 _) c ?_ core_arithmetic_eq_lem_15176
    rw [show IsCoreArithmeticEqPred2136 ((C.S e1.1).δ e1.2) / m ^ k = (IsCoreArithmeticEqPred2136 ((C.S e1.1).δ e1.2) / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le core_arithmetic_eq_lem_15176.le (abelian_heights_le_lem_6 _ (hN _) hc _))
  | @coreArithmeticDef_2112 z d d' hz =>
    dsimp only at hI core_arithmetic_eq_lem_15176 ⊢
    have small : ∀ d1 d2, (C.S z).w d2 ((IsCoreArithmeticEqPred2136 ((C.S z).δ d1) - IsCoreArithmeticEqPred2136 (C.S z).δ0) / m ^ k) < 1 := fun d1 d2 =>
      core_arithmetic_lt_lem_446 (S := C.S z) d2 (core_arithmetic_lt_lem_518 hN hF hθ matrix_linear_exists_lem_1318 hm hI (Or.inl hz) d1)
    have h_step_hyp_9328 : (C.S z).w d (IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k - ι c) < 1 := by
      rw [show IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k - ι c = (IsCoreArithmeticEqPred2136 ((C.S z).δ d) / m ^ k - ι c) -
        (IsCoreArithmeticEqPred2136 ((C.S z).δ d) - IsCoreArithmeticEqPred2136 (C.S z).δ0) / m ^ k by ring]
      exact core_arithmetic_lt_lem_536 core_arithmetic_eq_lem_15176 (small d d)
    have key : ∀ d2, (C.S z).w d2 (IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k - ι c) < 1 := by
      by_cases matrixLinearDef_936 : IsCoreArithmeticEqPred2136 (C.S z).δ0 = 0
      · rw [matrixLinearDef_936, zero_div, zero_sub, Valuation.map_neg] at h_step_hyp_9328
        intro d2; rw [matrixLinearDef_936, zero_div, zero_sub, Valuation.map_neg]; exact coeff_val_iff_lem _ h_step_hyp_9328 d2
      have sh := combinatoricsGraphDef C hN k matrix_linear_exists_lem_1318 matrixLinearDef_936 hm hz hI
      have hp : val_exists_lem (C.S z) (IsCoreArithmeticEqPred2136 (C.S z).δ0) t k ≤ 0 := by
        have := hb z; unfold coreArithmeticDef_1362 at this; rwa [if_neg matrixLinearDef_936] at this
      have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, matrix_linear_exists_lem_1318]
      have artinGaloisDef_94 : ∀ (v : Valuation F Γ), v (IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k) ≠ 0 := fun v =>
        (Valuation.ne_zero_iff _).2 (div_ne_zero matrixLinearDef_936 (pow_ne_zero _ m0))
      rcases hp.lt_or_eq with hp | hp
      · have witt_subspace_eq_lem_336 : (C.S z).polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k) < 1 := polynomial_rings_le_lem_1120 (artinGaloisDef_94 _) (by rw [sh.1]; exact hp)
        have cd : (C.S z).w d (ι c) < 1 := by
          rw [show ι c = IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k - (IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k - ι c) by ring]
          exact core_arithmetic_lt_lem_536 (core_arithmetic_lt_lem_446 (S := C.S z) d witt_subspace_eq_lem_336) h_step_hyp_9328
        exact fun d2 => core_arithmetic_lt_lem_536 (core_arithmetic_lt_lem_446 (S := C.S z) d2 witt_subspace_eq_lem_336) (coeff_val_iff_lem _ cd d2)
      · have hns : ¬ ((C.S z).polynomial_rings_lt_lem_158 t = 1 ∧ ∀ c : K, ¬ (C.S z).polynomial_rings_lt_lem_158 (t - ι c) < 1) := fun ⟨a, b⟩ =>
          hz (witt_subspace_prop_lem_326 _ (hN z) a b)
        have matrix_linear_exists_of_mvpoly_poly_lem_80 : matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0 → ∀ d, IsPolynomialRingsIffPred48 ((C.S z).w d t) = 0 := fun h0 d => by
          rw [flat (C.S z) matrix_linear_exists_lem_1318 hns h0 d, norm_eventually_lem_12]
        have abelianHeightsDef_16 : coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z = 0 := by unfold coreArithmeticDef_1362; rw [if_neg matrixLinearDef_936, hp]
        have zero := (core_arithmetic_eq_zero_lem_320 hF matrix_linear_exists_lem_1318 val_prod_le_lem_4 matrix_linear_exists_of_mvpoly_poly_lem_80 (by rw [abelianHeightsDef_16]; exact hθ) (fun z' => by rw [abelianHeightsDef_16]; exact hb z')).1
        obtain ⟨c', hc'⟩ := (C.S z).regular (IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k) fun d'' =>
          abs_ne_zero_lem_118 (artinGaloisDef_94 _) (by rw [(C.S z).size, sh.1, hp]) (by rw [sh.2 d'', zero d''])
        have cd : (C.S z).w d (ι c' - ι c) < 1 := by
          rw [show ι c' - ι c = (IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k - ι c) - (IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k - ι c') by ring]
          exact core_arithmetic_lt_lem_536 h_step_hyp_9328 (core_arithmetic_lt_lem_446 (S := C.S z) d hc')
        rw [← map_sub] at cd
        intro d2
        rw [show IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k - ι c = (IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k - ι c') + ι (c' - c) by rw [map_sub]; ring]
        exact core_arithmetic_ne_zero_lem_416 (core_arithmetic_lt_lem_446 (S := C.S z) d2 hc') (coeff_val_iff_lem _ cd d2)
    rw [show IsCoreArithmeticEqPred2136 ((C.S z).δ d') / m ^ k - ι c = (IsCoreArithmeticEqPred2136 (C.S z).δ0 / m ^ k - ι c) +
      (IsCoreArithmeticEqPred2136 ((C.S z).δ d') - IsCoreArithmeticEqPred2136 (C.S z).δ0) / m ^ k by ring]
    exact core_arithmetic_ne_zero_lem_416 (key d') (small d' d')

theorem core_arithmetic_prop_lem_1328 (hN : ∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) (hc : ∀ x, LevelSeven.IsCoreArithmeticExistsPred284 (C.S x) ∅)
    (hcov : ∀ w ∈ PolynomialRingsNs106 K t, ∃ x, (C.S x).polynomial_rings_lt_lem_158.IsEquiv w) (x0 : {x // IsAbsMemPred56 C t x})
    (hF : ConvexMeasureNs1988 C IsCoreArithmeticEqPred2136 t k θ) (hθ : θ < 0) (matrix_linear_exists_lem_1318 : t ≠ 0) (val_prod_le_lem_4 : t ∈ base)
    (val_fld_5822 : ∀ δ, IsCoreArithmeticEqPred2136 δ / 1 ^ k ∈ sum_eq_lem_2612 δ) (h_tendsto_hyp_58 : ∀ δ, IsCoreArithmeticEqPred2136 δ / t ^ k ∈ sum_eq_lem_2612 δ) (hb : ∀ z, coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ sum_eq_lem_2612 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (CoreArithmeticNs2938.matrixDef_10 hc hcov x0).CoreArithmeticNs3170 k fun x => IsCoreArithmeticEqPred2136 (C.S x.1).δ0 := by
  refine ⟨fun x d => core_arithmetic_le_lem_6280 hF hθ matrix_linear_exists_lem_1318 val_prod_le_lem_4 hb x.2 d, fun e e' he m hm hI => ?_⟩
  have hm' : m = 1 ∨ m = t := by simpa using hm
  have h_step_hyp_20156 : ∀ δ, IsCoreArithmeticEqPred2136 δ / m ^ k ∈ sum_eq_lem_2612 δ := by rcases hm' with rfl | rfl; exacts [val_fld_5822, h_tendsto_hyp_58]
  have h_step_hyp_26376 : ∀ δ, t ∈ sum_eq_lem_2612 δ ∧ t⁻¹ ∈ sum_eq_lem_2612 δ := fun δ => ⟨(hF.tm δ).2.1, (hF.tm δ).2.2⟩
  obtain ⟨x, d⟩ := e
  obtain ⟨x', d'⟩ := e'
  change (C.S x.1).w d m = max 1 ((C.S x.1).w d t) at hI
  change Relation.TransGen (CoreArithmeticNs24 C t) ⟨x.1, d⟩ ⟨x'.1, d'⟩ at he
  change (C.S x'.1).w d' m = max 1 ((C.S x'.1).w d' t) ∧ ∃ c : K,
    (C.S x.1).w d (IsCoreArithmeticEqPred2136 (C.S x.1).δ0 / m ^ k - ι c) < 1 ∧ (C.S x'.1).w d' (IsCoreArithmeticEqPred2136 (C.S x'.1).δ0 / m ^ k - ι c) < 1
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, matrix_linear_exists_lem_1318]
  have mvpolyPolySumDef_62 : (C.S x.1).w d m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
  have start : (C.S x.1).w d (IsCoreArithmeticEqPred2136 (C.S x.1).δ0 / m ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 mvpolyPolySumDef_62) _), hI]
    exact core_arithmetic_le_lem_6280 hF hθ matrix_linear_exists_lem_1318 val_prod_le_lem_4 hb x.2 d
  obtain ⟨c, h_exp_le_hyp_16⟩ := (C.S x.1).value d _ start
  have hc1 : ‖c‖ ≤ 1 := by
    refine norm_le_lem_1114 _ (hN _) (d := d) ?_
    rw [show ι c = IsCoreArithmeticEqPred2136 (C.S x.1).δ0 / m ^ k - (IsCoreArithmeticEqPred2136 (C.S x.1).δ0 / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le start h_exp_le_hyp_16.le)
  have convexMeasureDef_642 : ∀ y : {x // IsAbsMemPred56 C t x}, matrixLinearDef_900 ((C.S y.1).polynomial_rings_lt_lem_158 t) = 0 := fun y => by rw [poly_eq_lem_326 y.2, matrix_linear_eq_zero_lem_146]
  refine ⟨?_, c, h_exp_le_hyp_16, ?_⟩
  · exact core_arithmetic_prop_lem_882 (fun a b h hh => core_arithmetic_eq_lem_486 C hN matrix_linear_exists_lem_1318 h_step_hyp_26376 hm' h hh) he hI
  · have P : ∀ a b : Σ x, (C.S x).Dir, CoreArithmeticNs24 C t a b →
        ((C.S a.1).w a.2 m = max 1 ((C.S a.1).w a.2 t) ∧ (C.S a.1).w a.2 (IsCoreArithmeticEqPred2136 ((C.S a.1).δ a.2) / m ^ k - ι c) < 1) →
        ((C.S b.1).w b.2 m = max 1 ((C.S b.1).w b.2 t) ∧ (C.S b.1).w b.2 (IsCoreArithmeticEqPred2136 ((C.S b.1).δ b.2) / m ^ k - ι c) < 1) :=
      fun a b h hh => ⟨core_arithmetic_eq_lem_486 C hN matrix_linear_exists_lem_1318 h_step_hyp_26376 hm' h hh.1, core_arithmetic_prop_of_norm_lem_12 hN hF hθ matrix_linear_exists_lem_1318 val_prod_le_lem_4 hm' h_step_hyp_20156 hb hlast hc1 h hh.1 hh.2⟩
    have s0 : (C.S x.1).w d (IsCoreArithmeticEqPred2136 ((C.S x.1).δ d) / m ^ k - ι c) < 1 := by
      rw [show IsCoreArithmeticEqPred2136 ((C.S x.1).δ d) / m ^ k - ι c = (IsCoreArithmeticEqPred2136 (C.S x.1).δ0 / m ^ k - ι c) +
        (IsCoreArithmeticEqPred2136 ((C.S x.1).δ d) - IsCoreArithmeticEqPred2136 (C.S x.1).δ0) / m ^ k by ring]
      exact core_arithmetic_ne_zero_lem_416 h_exp_le_hyp_16 (core_arithmetic_lt_lem_446 (S := C.S x.1) d (core_arithmetic_lt_lem_518 hN hF hθ matrix_linear_exists_lem_1318 hm' hI (Or.inr (convexMeasureDef_642 x)) d))
    obtain ⟨hI', hv'⟩ := core_arithmetic_prop_lem_882 P he ⟨hI, s0⟩
    dsimp only at hI' hv'
    rw [show IsCoreArithmeticEqPred2136 (C.S x'.1).δ0 / m ^ k - ι c = (IsCoreArithmeticEqPred2136 ((C.S x'.1).δ d') / m ^ k - ι c) -
      (IsCoreArithmeticEqPred2136 ((C.S x'.1).δ d') - IsCoreArithmeticEqPred2136 (C.S x'.1).δ0) / m ^ k by ring]
    exact core_arithmetic_lt_lem_536 hv' (core_arithmetic_lt_lem_446 (S := C.S x'.1) d' (core_arithmetic_lt_lem_518 hN hF hθ matrix_linear_exists_lem_1318 hm' hI' (Or.inr (convexMeasureDef_642 x')) d'))

end Arithmetic2.ArtinGaloisNs780.MatrixLinearNs126
