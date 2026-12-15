import Proofs.PolynomialRings.CurveReductionPolynomialRings766

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CurveReduction
open Polynomial

variable {L : Type} [Field L] [CharZero L] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

theorem mvpoly_poly_tot_deg_le_lem_134 {V : ValuationSubring L} {w : L} (h0 : w ≠ 0) (h : w ∈ V) (h' : w⁻¹ ∈ V) : V.valuation w = 1 :=
  ((V.valuation_le_one_iff _).2 h).eq_or_lt.resolve_right fun l =>
    (V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 l)).elim h0 fun e => e h'

theorem val_le_of_mvpoly_poly_lem_30 {σ : Type} {x : σ → L} {V : ValuationSubring L} {γ : V.ValueGroup} (hγ : 1 ≤ γ)
    (h : ∀ i, V.valuation (x i) ≤ γ) {J : MvPolynomial σ ℤ} {C : ℕ} (matrix_eq_zero_lem_168 : J.totalDegree ≤ C) :
    V.valuation (mvpolyPolyDef_146 x J) ≤ γ ^ C := by
  conv_lhs => rw [J.as_sum, map_sum]
  refine V.valuation.map_sum_le fun μ hμ => ?_
  rw [artin_galois_iff_of_mvpoly_poly_lem_54, MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  refine (mul_le_of_le_one_left' (artin_galois_le_lem_2120 _ _)).trans ((Finset.prod_le_prod' (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left' (h i) _).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hγ ((MvPolynomial.le_totalDegree hμ).trans matrix_eq_zero_lem_168)

def PolynomialRingsNs514 (T : Fin (n + 1) → L) (w a : L) : Prop :=
  ∀ V : ValuationSubring L, (∀ i, T i ∈ V) → (∀ q : ℚ, (q : L) ∈ V) → w⁻¹ ∈ V → a ∈ V

variable (δ : Derivation ℤ L L)

theorem polynomial_rings_mem_of_mvpoly_poly_lem_172 {V : ValuationSubring L} (h1 : ∀ i, T i ∈ V) (h2 : ∀ q : ℚ, (q : L) ∈ V) (h3 : ∀ i, δ (T i) ∈ V)
    (x : MvPolynomial (Fin (n + 1)) ℚ) : δ (mvpolyPolyDef_766 T x) ∈ V := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [polynomial_rings_ne_zero_lem_86]
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (polynomial_rings_mem_of_mvpoly_poly_lem_4 V h1 h2 p) (by simpa using h3 i)) (mul_mem (polynomial_rings_mem_of_mvpoly_poly_lem_4 V h1 h2 _) hp)

variable [IsAlgClosed L] [Algebra.IsAlgebraic (CoreArithmeticNs98 T) L]

theorem PolynomialRingsNs514.polynomial_rings_eq_lem_90 {w a : L} (hw : w ∈ CoreArithmeticNs98 T) (h : PolynomialRingsNs514 T w a) (g : L ≃ₐ[CoreArithmeticNs98 T] L) : PolynomialRingsNs514 T w (g a) := fun V h1 h2 h3 =>
  ValuationSubring.mem_comap.1 (h (V.comap (g : L →+* L)) (fun i => polynomial_rings_mem_lem_380 g (artin_galois_mem_lem_278 T i) (h1 i))
    (fun q => polynomial_rings_mem_lem_380 g (SubfieldClass.ratCast_mem _ q) (h2 q)) (polynomial_rings_mem_lem_380 g (inv_mem hw) h3))

theorem polynomial_rings_eq_of_deriv_lem {K : Type} [Field K] [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] (b : L) :
    ∃ s : Multiset L, aeval b (derivative (minpoly K b)) = (s.map (b - ·)).prod ∧
      ∀ x, x ∈ s ↔ x ≠ b ∧ ∃ g : L ≃ₐ[K] L, g b = x := by
  classical
  have := artin_galois_eq_lem_7774 (K := K) (L := L)
  have hi : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  have hm := (minpoly.monic hi).map (algebraMap K L)
  have hr : ∀ x, x ∈ ((minpoly K b).map (algebraMap K L)).roots ↔ ∃ g : L ≃ₐ[K] L, g b = x := fun x => by
    rw [mem_roots hm.ne_zero, IsRoot, eval_map_algebraMap]
    exact ⟨minpoly.exists_algEquiv_of_root' hi.isAlgebraic, by
      rintro ⟨g, rfl⟩; rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have e := (IsAlgClosed.splits _).eval_root_derivative hm ((hr b).2 ⟨1, rfl⟩)
  rw [derivative_map, eval_map_algebraMap] at e
  exact ⟨_, e, fun x => by
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K b))).mem_erase_iff, hr]⟩

theorem PolynomialRingsNs514.deriv_sum_eq_of_coeff_lem (hT : AlgebraicIndependent ℚ T) (hδ : ∀ i, δ (T i) ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) {W : MvPolynomial (Fin (n + 1)) ℚ}
    (hW : W ≠ 0) {MatrixLinearNs770 : IntermediateField (CoreArithmeticNs98 T) L} [FiniteDimensional (CoreArithmeticNs98 T) MatrixLinearNs770] (hS : CoreArithmeticNs82 T MatrixLinearNs770 (mvpolyPolyDef_766 T W))
    (a : MatrixLinearNs770) (ha : PolynomialRingsNs514 T (mvpolyPolyDef_766 T W) a) : PolynomialRingsNs514 T (mvpolyPolyDef_766 T W) (δ a) := by
  classical
  intro V h1 h2 h3
  have hF := polynomial_rings_eq_lem_784 (y := T) hT fun _ => .inl rfl
  have hw : mvpolyPolyDef_766 T W ∈ CoreArithmeticNs98 T := polynomial_rings_mem_of_mvpoly_poly_lem_4 _ (artin_galois_mem_lem_278 T) (SubfieldClass.ratCast_mem _) W
  have u := mvpoly_poly_tot_deg_le_lem_134 (hF.matrix_linear_ne_zero_of_matrix_lem_2 hW) (polynomial_rings_mem_of_mvpoly_poly_lem_4 V h1 h2 W) h3
  have sum_eq_lem_1946 := polynomial_rings_mem_of_mvpoly_poly_lem_172 δ h1 h2 fun i => artin_galois_iff_lem_48.1 (hδ i) V h1
  have abelianHeightsDef_568 : ∀ c : CoreArithmeticNs98 T, PolynomialRingsNs514 T (mvpolyPolyDef_766 T W) c → δ c ∈ V := fun c hc => by
    obtain ⟨m, hm⟩ := hF.clear mvpoly_poly_ne_zero_lem_138 (a := (c : L)) hW fun π hπ d => by
      obtain ⟨V', hV⟩ := artin_galois_eq_lem_2128 _ L _ π hF.inj hπ
      refine ⟨V', hV, fun g => hc.polynomial_rings_eq_lem_90 hw g V' (fun i => by simpa using (hV (MvPolynomial.X i)).1)
        (fun q => by simpa using (hV (MvPolynomial.C q)).1) ?_⟩
      rw [← V'.valuation_le_one_iff, map_inv₀, hV.tensor_liouville_prop_lem_2 d, inv_one]
    obtain ⟨x, hx⟩ := hF.matrix_linear_mem_lem_874 (b := ⟨_, mul_mem (pow_mem hw m) c.2⟩) hm
    change _ = mvpolyPolyDef_766 T W ^ m * (c : L) at hx
    have := sub_mem (sum_eq_lem_1946 x) (mul_mem (hc V h1 h2 h3) (sum_eq_lem_1946 (W ^ m)))
    rw [hx, δ.leibniz, map_pow (mvpolyPolyDef_766 T), smul_eq_mul, smul_eq_mul, add_sub_cancel_right] at this
    exact val_ne_zero_lem_78 (by rw [map_pow, u, one_pow]) this
  have key : ∀ b : MatrixLinearNs770, PolynomialRingsNs514 T (mvpolyPolyDef_766 T W) b → (∀ ι ∈ Finset.univ.erase MatrixLinearNs770.val, V.valuation (b - ι b) = 1) → δ b ∈ V := by
    intro b hb hs
    obtain ⟨s, e, hs'⟩ := polynomial_rings_eq_of_deriv_lem (K := CoreArithmeticNs98 T) (b : L)
    have u' : V.valuation (aeval (b : L) (derivative (minpoly (CoreArithmeticNs98 T) (b : L)))) = 1 := by
      rw [e, map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨ne, g, rfl⟩ := (hs' ρ).1 hρ
      exact hs (matrixLinearDef_666 MatrixLinearNs770 g) (Finset.mem_erase.2 ⟨fun e => ne (AlgHom.congr_fun e b), Finset.mem_univ _⟩)
    rw [← V.valuation_le_one_iff, deriv_eq_lem_614 (K := CoreArithmeticNs98 T) δ, map_div₀, u', div_one, Valuation.map_neg]
    exact artin_galois_le_of_coeff_lem_6 _ (fun c => δ (algebraMap (CoreArithmeticNs98 T) L c)) ((V.valuation_le_one_iff _).2 (hb V h1 h2 h3)) fun i =>
      (V.valuation_le_one_iff _).2 (abelianHeightsDef_568 _ fun V' a1 a2 a3 => witt_subspace_mem_of_submodule_lem V'.toSubring (fun g => hb.polynomial_rings_eq_lem_90 hw g V' a1 a2 a3) i)
  have cl : ∀ (x y : MatrixLinearNs770) (m : ℕ), PolynomialRingsNs514 T (mvpolyPolyDef_766 T W) x → PolynomialRingsNs514 T (mvpolyPolyDef_766 T W) y → PolynomialRingsNs514 T (mvpolyPolyDef_766 T W) (x - m * y : MatrixLinearNs770) :=
    fun x y m hx hy V' a1 a2 a3 => by
      simpa using sub_mem (hx V' a1 a2 a3) (mul_mem (natCast_mem V' m) (hy V' a1 a2 a3))
  obtain ⟨y, hy, core_arithmetic_le_lem_1694, y2⟩ := polynomial_rings_mem_lem_2 (v := V.valuation) (fun m hm => mvpoly_poly_tot_deg_le_lem_134 (Nat.cast_ne_zero.2 hm) (natCast_mem V m)
      (by simpa using h2 (m : ℚ)⁻¹)) (fun x : MatrixLinearNs770 => PolynomialRingsNs514 T (mvpolyPolyDef_766 T W) x) (fun V' _ _ _ => zero_mem V') cl
    (fun (ι : MatrixLinearNs770 →ₐ[CoreArithmeticNs98 T] L) x => x - ι x) (fun ι x y m => by simp; ring) (fun ι x hx => by
      obtain ⟨g, hg⟩ := artin_galois_eq_lem_4124 MatrixLinearNs770 ι
      exact (V.valuation_le_one_iff _).2 (sub_mem (hx V h1 h2 h3) (hg x ▸ hx.polynomial_rings_eq_lem_90 hw g V h1 h2 h3)))
    (Finset.univ.erase MatrixLinearNs770.val) fun ι hι => by
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hS V h1 h2 u MatrixLinearNs770.val ι (Finset.ne_of_mem_erase hι).symm
      exact ⟨b, fun V' a1 a2 _ => artin_galois_mem_lem_256.1 mvpoly_poly_eq_lem_1986 V' a1 a2, polynomial_rings_eq_lem_4406⟩
  obtain ⟨m, hm⟩ := y2 a ha
  have := add_mem (key _ (cl a y m ha hy) hm) (mul_mem (natCast_mem V m) (key y hy core_arithmetic_le_lem_1694))
  simpa using this

theorem Over.IsSumLtPred (hT : AlgebraicIndependent ℚ T) (hO : Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) : (∀ b : CoreArithmeticNs98 T, ∃ c, δ (algebraMap (CoreArithmeticNs98 T) L b) = algebraMap (CoreArithmeticNs98 T) L c) ∧
      (∀ a, O.valuation (δ a) ≤ O.valuation a) ∧ ∀ a, O.valuation a ≤ 1 → O.valuation (δ a) < 1 := by
  have h := hO.deriv_coeff_abs_mem_lem hT
  have hκ := mvpoly_poly_val_eq_lem (mvpoly_poly_eq_lem_2446 hT)
  have hF := h.mvpoly_poly_exists_lem_126 hκ h.lt (artin_galois_mem_lem_278 T 0) (c := 1) (by simp)
  have hX := h.over hκ h.lt
  have sum_eq_lem_1946 := poly_deriv_abs_eq_lem δ (fun x => abs_eq_zero_lem_20 δ d1 (hκ.k x)) d0
  have hL := (val_prop_of_mvpoly_poly_lem hT hO).IsSumLtPred δ (hX.log_eq_lem_2 hF prime_X δ (fun x => sum_eq_lem_1946 x ▸ (hX _).1) (by rw [polynomial_rings_eq_lem_330, d0]))
  exact ⟨hF.deriv_sum_eq_of_coeff_lem δ fun x => ⟨_, sum_eq_lem_1946 x⟩, hL, fun a => artin_galois_lt_lem_740 δ (val_prop_of_mvpoly_poly_lem hT hO).nat hL
    (hX.val_lt_of_prime_lem_14 hF prime_X δ fun x => sum_eq_lem_1946 x ▸ (hX _).2.2 (dvd_mul_right _ _))⟩

theorem finrank_nat_deg_le_lem_12 {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this

omit [IsAlgClosed L] [Algebra.IsAlgebraic (CoreArithmeticNs98 T) L] in
theorem convex_measure_le_lem_1108 {MatrixLinearNs770 : IntermediateField (CoreArithmeticNs98 T) L} [FiniteDimensional (CoreArithmeticNs98 T) MatrixLinearNs770] {a : L} (ha : a ∈ MatrixLinearNs770) :
    deg_ne_lem T a ≤ Module.finrank (CoreArithmeticNs98 T) MatrixLinearNs770 := finrank_nat_deg_le_lem_12 ha

theorem matrix_det_prod_eq_lem_42 (ext : IsMatrixExistsPred210) (refl : MvpolyPolyDegStruct8) (h4 : ArtinGaloisNs2688) (core_arithmetic_eq_lem_23628 : ArtinGaloisNs122) (hT : IsTranscendenceBasis ℚ T) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {MatrixLinearNs770 : IntermediateField (CoreArithmeticNs98 T) L} [FiniteDimensional (CoreArithmeticNs98 T) MatrixLinearNs770] {N C : ℕ}
    (hN : Module.finrank (CoreArithmeticNs98 T) MatrixLinearNs770 = N) {J : MvPolynomial (Fin (n + 1)) ℤ} (matrix_eq_zero_lem_168 : ¬ MvPolynomial.X 0 ∣ J)
    (hC : J.totalDegree ≤ C) (hS : CoreArithmeticNs82 T MatrixLinearNs770 (T 0 * mvpolyPolyDef_146 T J)) (hO : Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O)
    {B : Finset (MatrixLinearNs770 →ₐ[CoreArithmeticNs98 T] L)} (hB : IsSaturated O B) (g : (MatrixLinearNs770 →ₐ[CoreArithmeticNs98 T] L) → L ≃ₐ[CoreArithmeticNs98 T] L) (hg : ∀ ι (a : MatrixLinearNs770), g ι a = ι a)
    (Δ : MvPolynomial (Fin (n + 1)) ℤ) {f : L} (artinGaloisDef_710 : f ∈ MatrixLinearNs770) {D D₁ e k : ℕ} {B₀ B₁ : ℝ} (matrix_linear_eq_lem_4104 : 1 ≤ B₀) (mvpoly_poly_eq_lem_1986 : 1 ≤ B₁)
    (hf : CoreArithmeticNs1650 T f D B₀) (hΔ : CoreArithmeticNs1650 T (T 0 ^ e * mvpolyPolyDef_146 T Δ * polyDef_4 δ (MatrixLinearNs596 N k) f) D₁ B₁) :
    ∃ (c : L) (G : MvPolynomial (Fin n) ℚ) (F : MvPolynomial (Fin n) ℤ),
      O.valuation (∑ ι ∈ B, g ι (polyDef_4 δ (MatrixLinearNs596 N k) f) / T 0 ^ k - c) < 1 ∧ (∀ i, G.degreeOf i ≤ D + (C + 1) * k) ∧
      mvpolyPolyDef_766 (polynomialRingsDef_766 T) G = mvpolyPolyDef_146 (polynomialRingsDef_766 T) (linear_recurrence_eq_lem_476 n J) ^ k * c ∧ MatrixLinearNs1270 F D₁ (N * (N * (2 * B₁) ^ N)) ∧
      mvpolyPolyDef_146 (polynomialRingsDef_766 T) F = mvpolyPolyDef_146 (polynomialRingsDef_766 T) (linear_recurrence_eq_lem_476 n Δ) * c := by
  classical
  have h := hO.deriv_coeff_abs_mem_lem hT.1
  have d := val_prop_of_mvpoly_poly_lem hT.1 hO
  have hy := mvpoly_poly_eq_lem_2446 hT.1
  have hκ := mvpoly_poly_val_eq_lem hy
  obtain ⟨hK, hL, hL'⟩ := hO.IsSumLtPred δ hT.1 d0 d1
  have st : ∀ a (e m : ℕ), a ∈ MatrixLinearNs770 → e * δ a - m * a ∈ MatrixLinearNs770 := fun a e m ha =>
    sub_mem (mul_mem (natCast_mem _ e) (artin_galois_mem_lem_154 δ hK MatrixLinearNs770 ha)) (mul_mem (natCast_mem _ m) ha)
  have h_step_hyp_47238 : ∀ i, T i ∈ MatrixLinearNs770 := fun i => MatrixLinearNs770.algebraMap_mem ⟨T i, artin_galois_mem_lem_278 T i⟩
  set x := polyDef_4 δ (MatrixLinearNs596 N k) f with hx
  have schemesCurvesDef_372 : x ∈ MatrixLinearNs770 := polynomial_rings_prop_lem_484 δ _ st _ artinGaloisDef_710
  have val_mem_fld : ∀ g : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (g x) ≤ O.valuation (T 0) ^ k := fun g => by
    rw [hx, ← polynomial_rings_eq_lem_6486 δ g (artin_galois_eq_lem_8300 δ hK g)]
    refine d.polynomial_rings_le_of_nat_deg_lem δ d0 hL hL' (fun a => ∃ b ∈ MatrixLinearNs770, a = g b) ?_ ?_ k ⟨f, artinGaloisDef_710, rfl⟩
      ((O.valuation_le_one_iff _).2 (hO.polynomial_rings_mem_of_mvpoly_poly_lem_112 (hf.polynomial_rings_eq_lem_90 g).1))
    · rintro _ e m ⟨b, hb, rfl⟩
      exact ⟨_, st b e m hb, by simp only [artin_galois_eq_lem_8300 δ hK g, map_sub, map_mul, map_natCast]⟩
    · rintro _ ⟨b, hb, rfl⟩
      rw [minpoly.algEquiv_eq, ← hN]; exact convex_measure_le_lem_1108 hb
  have convexMeasureDef_464 : ∀ g : L ≃ₐ[CoreArithmeticNs98 T] L, g (x / T 0 ^ k) = g x / T 0 ^ k := fun g => by rw [map_div₀, map_pow, artin_galois_eq_lem_5568]
  have prime_val_lt_lem_8 : ∀ g : L ≃ₐ[CoreArithmeticNs98 T] L, g x / T 0 ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow]; exact div_le_one_of_le₀ (val_mem_fld g) zero_le
  set A := ∑ ι ∈ B, g ι x / T 0 ^ k with hA
  have LinearRecurrenceNs164 : A ∈ O := sum_mem fun ι _ => prime_val_lt_lem_8 _
  obtain ⟨c, hc, l⟩ : ∃ c ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T), O.valuation (A - c) < 1 := by
    obtain ⟨b, hb⟩ := d.linear_recurrence_le_lem hB 1 ⟨_, div_mem schemesCurvesDef_372 (pow_mem (h_step_hyp_47238 0) k)⟩ fun σ => by rw [← hg, convexMeasureDef_464]; exact prime_val_lt_lem_8 _
    simp only [← hg, convexMeasureDef_464, pow_one] at hb
    have hb' : O.valuation (A - b) < 1 := hb.trans_lt d.lt
    obtain ⟨c, hc, l⟩ := h.val_exists_lem_176 hκ b (by simpa using sub_mem LinearRecurrenceNs164 ((O.valuation_le_one_iff _).1 hb'.le))
    exact ⟨c, hc, by simpa using O.valuation.map_add_lt hb' l⟩
  have ConvexMeasureNs1902 : J ≠ 0 := by rintro rfl; exact matrix_eq_zero_lem_168 (dvd_zero _)
  have jJ : mvpolyPolyDef_146 T J ≠ 0 := (mvpoly_poly_val_eq_lem hT.1).matrix_linear_ne_zero_of_matrix_lem_2 ConvexMeasureNs1902
  have IsMatrixLinearIffPred124 : mvpolyPolyDef_146 T J ∈ CoreArithmeticNs98 T := artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_278 T) J
  have matrix_linear_eq_lem_2540 : PolynomialRingsNs514 T (T 0 * mvpolyPolyDef_146 T J) x := by
    have e : T 0 * mvpolyPolyDef_146 T J = mvpolyPolyDef_766 T (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J)) := by
      rw [mvpoly_poly_mem_lem_118, MvPolynomial.aeval_map_algebraMap, map_mul, MvPolynomial.aeval_X, artin_galois_iff_of_mvpoly_poly_lem_54]
    have CoreArithmeticNs2152 : MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J) ≠ 0 := fun e' =>
      mul_ne_zero h.ne jJ (by rw [e, e', map_zero])
    rw [e] at hS ⊢
    refine (polynomial_rings_prop_lem_484 δ (fun a => a ∈ MatrixLinearNs770 ∧ PolynomialRingsNs514 T _ a) (fun a e m ha => ⟨st a e m ha.1, fun V a1 a2 a3 => ?_⟩) _
      ⟨artinGaloisDef_710, fun V a1 _ _ => artin_galois_iff_lem_48.1 hf.1 V a1⟩).2
    refine sub_mem (mul_mem (natCast_mem _ e) (PolynomialRingsNs514.deriv_sum_eq_of_coeff_lem δ hT.1 (fun i => ?_) CoreArithmeticNs2152 hS ⟨a, ha.1⟩ ha.2 V a1 a2 a3))
      (mul_mem (natCast_mem _ m) (ha.2 V a1 a2 a3))
    by_cases hi : i = 0
    · rw [hi, d0]; exact artin_galois_mem_lem_346 T 0
    · rw [d1 i hi]; exact zero_mem _
  have ideal_zmod_eventually_lem := hκ.matrix_linear_ne_zero_of_matrix_lem_2 (mvpoly_poly_ne_zero_lem_210 matrix_eq_zero_lem_168)
  have IsPolynomialRingsEqPred1002 : ∀ V : ValuationSubring L, (∀ x, mvpolyPolyDef_766 (polynomialRingsDef_766 T) x ∈ V) → T 0 ∈ V → ∀ i, T i ∈ V := fun V a1 a2 =>
    Fin.cases a2 fun i => by simpa using a1 (MvPolynomial.X i)
  obtain ⟨G, hG⟩ := h.artin_galois_exists_lem_16 δ (polynomial_rings_eq_lem_784 (y := polynomialRingsDef_766 T) hy fun _ => .inl rfl) mvpoly_poly_ne_zero_lem_138 d0 d1 IsMatrixLinearIffPred124 (hκ.k _) ideal_zmod_eventually_lem (hO.val_lt_of_mvpoly_poly_lem_10 J)
    (fun V a1 a2 => artin_galois_mem_of_mvpoly_poly_lem_90 V (IsPolynomialRingsEqPred1002 V a1 a2) J) (fun V a1 a2 => artin_galois_iff_lem_48.1 hf.1 V (IsPolynomialRingsEqPred1002 V a1 a2)) (MatrixLinearNs596 N k) k
    (fun V a1 a2 a3 => matrix_linear_eq_lem_2540 V (IsPolynomialRingsEqPred1002 V a1 a2) (fun q => by simpa using a1 (MvPolynomial.C q)) a3) val_mem_fld B g hc l
  obtain ⟨r1, r2⟩ := refl _ L (polynomialRingsDef_766 T) hy
  set p := ∏ i, (polynomialRingsDef_766 T i)⁻¹ with hp
  have core_arithmetic_ne_zero_lem_632 : p ∈ CoreArithmeticNs98 (polynomialRingsDef_766 T) := prod_mem fun i _ => inv_mem (artin_galois_mem_lem_278 _ i)
  have p0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hy.ne_zero i)
  have pu := h.one p core_arithmetic_ne_zero_lem_632 p0
  have gp : ∀ (g : L ≃ₐ[CoreArithmeticNs98 T] L), g (polyDef_4 δ (MatrixLinearNs596 N k) (p ^ D * f)) = p ^ D * g x := fun g => by
    have : g p = p := g.commutes ⟨p, mvpoly_poly_le_lem_180 T core_arithmetic_ne_zero_lem_632⟩
    rw [abs_eq_lem_1016 δ (abs_eq_zero_lem_20 δ d1 (pow_mem core_arithmetic_ne_zero_lem_632 D)), map_mul, map_pow, this]
  have inf : ∀ V : ValuationSubring L, (∀ x, mvpolyPolyDef_766 (fun i => (polynomialRingsDef_766 T i)⁻¹) x ∈ V) → T 0 ∈ V →
      p ∈ V ∧ (∀ i, T i * p ∈ V) ∧ mvpolyPolyDef_146 T J * p ^ C ∈ V ∧ p ^ D * f ∈ V := fun V a1 a2 => by
    have a3 : ∀ i, (polynomialRingsDef_766 T i)⁻¹ ∈ V := fun i => by simpa using a1 (MvPolynomial.X i)
    have polynomial_rings_eq_lem_934 : p ∈ V := prod_mem fun i _ => a3 i
    have polynomial_rings_le_lem_1128 : ∀ i, T i * p ∈ V := Fin.cases (mul_mem a2 polynomial_rings_eq_lem_934) fun i => by
      rw [hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_inv_cancel_left₀ (hy.ne_zero i)]
      exact prod_mem fun i _ => a3 i
    have vp : 0 < V.valuation p := zero_lt_iff.2 (V.valuation.ne_zero_iff.2 p0)
    have g1 : 1 ≤ (V.valuation p)⁻¹ := (one_le_inv₀ vp).2 ((V.valuation_le_one_iff _).2 polynomial_rings_eq_lem_934)
    have g2 : ∀ i, V.valuation (T i) ≤ (V.valuation p)⁻¹ := fun i => by
      rw [← one_mul (V.valuation p)⁻¹, le_mul_inv_iff₀ vp, ← map_mul]; exact (V.valuation_le_one_iff _).2 (polynomial_rings_le_lem_1128 i)
    have coreArithmeticDef_2204 : ∀ (a : L) (m : ℕ), V.valuation a ≤ (V.valuation p)⁻¹ ^ m → a * p ^ m ∈ V := fun a m ha => by
      rw [← V.valuation_le_one_iff, map_mul, map_pow]
      exact (mul_le_mul' ha le_rfl).trans_eq (by rw [← mul_pow, inv_mul_cancel₀ vp.ne', one_pow])
    exact ⟨polynomial_rings_eq_lem_934, polynomial_rings_le_lem_1128, coreArithmeticDef_2204 _ _ (val_le_of_mvpoly_poly_lem_30 g1 g2 hC), mul_comm f _ ▸ coreArithmeticDef_2204 _ _ ((core_arithmetic_eq_lem_23628 _ L T hT f D B₀ matrix_linear_eq_lem_4104).1 hf V _ g1 g2)⟩
  obtain ⟨G', hG'⟩ := h.artin_galois_exists_lem_16 δ (polynomial_rings_eq_lem_784 (y := polynomialRingsDef_766 T) r1 fun _ => .inr rfl) mvpoly_poly_ne_zero_lem_138 d0 d1 (f := p ^ D * f) (c := p ^ D * c)
    (mul_mem IsMatrixLinearIffPred124 (pow_mem (mvpoly_poly_le_lem_180 T core_arithmetic_ne_zero_lem_632) (C + 1))) (mul_mem (hκ.k (linear_recurrence_eq_lem_476 n J)) (pow_mem core_arithmetic_ne_zero_lem_632 (C + 1)))
    (mul_ne_zero ideal_zmod_eventually_lem (pow_ne_zero _ p0)) (by rw [← sub_mul, map_mul, map_pow, pu, one_pow, mul_one]; exact hO.val_lt_of_mvpoly_poly_lem_10 J)
    (fun V a1 a2 => by rw [pow_succ, ← mul_assoc]; exact mul_mem (inf V a1 a2).2.2.1 (inf V a1 a2).1)
    (fun V a1 a2 => (inf V a1 a2).2.2.2) (MatrixLinearNs596 N k) k
    (fun V a1 a2 a3 => by
      obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, -⟩ := inf V a1 a2
      have z0 := h.ne
      have core_arithmetic_le_lem_3792 : p⁻¹ ∈ V := by
        convert mul_mem (mul_mem a2 core_arithmetic_le_lem_3670) a3 using 1; field_simp; ring
      rw [abs_eq_lem_1016 δ (abs_eq_zero_lem_20 δ d1 (pow_mem core_arithmetic_ne_zero_lem_632 D))]
      refine mul_mem (pow_mem core_arithmetic_le_lem_4728 D) (matrix_linear_eq_lem_2540 V (fun i => ?_) (fun q => by simpa using a1 (MvPolynomial.C q)) ?_)
      · simpa [p0] using mul_mem (core_arithmetic_le_lem_2850 i) core_arithmetic_le_lem_3792
      · convert mul_mem (pow_mem core_arithmetic_le_lem_4728 (C + 1)) a3 using 1; field_simp)
    (fun g => by rw [gp, map_mul, map_pow, pu, one_pow, one_mul]; exact val_mem_fld g) B g (mul_mem (pow_mem core_arithmetic_ne_zero_lem_632 D) hc) (by
      simp only [gp, mul_div_assoc, ← Finset.mul_sum]
      rwa [← mul_sub, map_mul, map_pow, pu, one_pow, one_mul])
  have IsPolyCoeffNatDegLePred6 := (r2 G (D + (C + 1) * k)).2 ⟨G', by
    rw [← mvpoly_poly_mem_lem_118, ← mvpoly_poly_mem_lem_118, hG, hG']; ring⟩
  have matrix_linear_eq_lem_13958 : T 0 ^ (e + k) * (mvpolyPolyDef_146 T Δ * (x / T 0 ^ k)) = T 0 ^ e * mvpolyPolyDef_146 T Δ * x := by
    have := h.ne; field_simp; ring
  have ga : ∀ g : L ≃ₐ[CoreArithmeticNs98 T] L, g (mvpolyPolyDef_146 T Δ * (x / T 0 ^ k)) = mvpolyPolyDef_146 T Δ * (g x / T 0 ^ k) := fun g => by
    rw [map_mul, convexMeasureDef_464, (mvpoly_poly_val_eq_lem hT.1).polynomial_rings_eq_lem_90]
  have IsAbsEqZeroPred22 : mvpolyPolyDef_146 T Δ * (x / T 0 ^ k) ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := poly_coeff_iff_lem_4.2 ((mvpoly_poly_val_eq_lem hT.1).matrix_linear_prop_lem_304 (MvPolynomial.X 0) (e + k)
    (by rw [← poly_coeff_iff_lem_4, artin_galois_iff_of_mvpoly_poly_lem_54, MvPolynomial.aeval_X, matrix_linear_eq_lem_13958]; exact hΔ.1) fun π hπ val_iff_lem_160 =>
      ⟨O, hO.convex_measure_eq_lem_18 MvPolynomial.X_prime hπ val_iff_lem_160, fun g => ga g ▸ mul_mem (hO Δ).1 (prime_val_lt_lem_8 g)⟩)
  have dl := (convex_measure_le_lem_1108 (mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 MatrixLinearNs770 h_step_hyp_47238 Δ) (div_mem schemesCurvesDef_372 (pow_mem (h_step_hyp_47238 0) k)))).trans_eq hN
  have s1 := ((h4 _ L T hT _ D₁ B₁ mvpoly_poly_eq_lem_1986).2.2 0 (e + k) IsAbsEqZeroPred22 (matrix_linear_eq_lem_13958 ▸ hΔ)).mono le_rfl (B' := N * (2 * B₁) ^ N)
    (mul_le_mul (Nat.cast_le.2 dl) (pow_le_pow_right₀ (by linarith) dl) (by positivity) (by positivity))
  have artinGaloisDef_92 : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (CoreArithmeticNs98 T) MatrixLinearNs770 L).trans hN)
  have s2 := (CoreArithmeticNs1650.core_arithmetic_prop_lem_8 B fun ι _ => s1.polynomial_rings_eq_lem_90 (g ι)).mono le_rfl (B' := N * (N * (2 * B₁) ^ N))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 artinGaloisDef_92) (by positivity))
  simp only [ga, ← Finset.mul_sum] at s2
  have sqrtNormIntegralDef : O.valuation (mvpolyPolyDef_146 T Δ * A - mvpolyPolyDef_146 (polynomialRingsDef_766 T) (linear_recurrence_eq_lem_476 n Δ) * c) < 1 := by
    rw [show mvpolyPolyDef_146 T Δ * A - mvpolyPolyDef_146 (polynomialRingsDef_766 T) (linear_recurrence_eq_lem_476 n Δ) * c = (mvpolyPolyDef_146 T Δ - mvpolyPolyDef_146 (polynomialRingsDef_766 T) (linear_recurrence_eq_lem_476 n Δ)) * A + mvpolyPolyDef_146 (polynomialRingsDef_766 T) (linear_recurrence_eq_lem_476 n Δ) * (A - c)
      by ring]
    refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 LinearRecurrenceNs164)) (hO.val_lt_of_mvpoly_poly_lem_10 Δ)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h.convex_measure_mem_lem_12 (hκ.k _)))) l
  obtain ⟨F, hF⟩ := h.polynomial_rings_exists_of_val_lem_2 hκ h.lt ((artin_galois_iff_lem_806 _).2 fun V hV => artin_galois_iff_lem_48.1 s2.1 V
    (Fin.cases (by simpa using hV X) fun i => by simpa using hV (Polynomial.C (MvPolynomial.X i))))
    (mul_mem (hκ.k _) hc) sqrtNormIntegralDef
  exact ⟨c, G, F, l, IsPolyCoeffNatDegLePred6, hG, h.submodule_mem_lem_284 ext hT.1 s2 (hF ▸ sqrtNormIntegralDef), hF⟩

end MatrixLinearNs2372.CurveReduction
