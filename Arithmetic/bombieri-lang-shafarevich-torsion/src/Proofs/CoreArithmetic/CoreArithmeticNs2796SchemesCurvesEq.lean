import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticNePart2
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmetic1696
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixLinearIff
import Proofs.CoreArithmetic.CoreArithmeticNs2796ProdEqMatrix
import Proofs.CoreArithmetic.CoreArithmeticNs2796CoreArithmeticNs1252

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M L : AlgClosureLoc10} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}

theorem CoreArithmeticNs1252.schemes_curves_eq_lem_2 (z : CoreArithmeticNs1252 X π W φ l) :
    ∃ c θ, MatrixLinearNs1644 e W c ε θ ∧ ∀ γ : CoreArithmeticNs92 K, SchemesCurvesNs922 ε π φ γ → ∀ N : ℕ, N ≠ 0 → ∃ U, SchemesCurvesNs286.IsCoreArithmeticPropPred12 ε θ γ.1 N U ∧
      ∀ a, N • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.abs_lt_lem_418
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ : ∃ (d : ℂ) (G : PolynomialRingsStruct384 n → AlgebraicNumbers), ∀ a, CoreArithmeticNs1748 W (linear_recurrence_eq_of_computable_lem a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.card_le_lem_14 s X.finrankDef_12
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := sum_exists_lem_110 ⟨s, X.finrankDef_12.ex, y2⟩ 0
  have mvpoly_poly_eq_lem_1986 := PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 two_ne_zero β
  generalize polynomialRingsDef_1072 β = b at mvpoly_poly_eq_lem_1986 hβ
  have matrixLinearDef_936 : G b ≠ 0 := fun z => hβ (by simp [combinatoricsGraphDef_528, z])
  obtain ⟨c, θ, finrankDef_12, h_le_hyp_7984⟩ : ∃ c θ, MatrixLinearNs1644 e W c ε θ ∧ θ b = 1 := ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.finrankDef_12.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ matrixLinearDef_936]⟩, div_self matrixLinearDef_936⟩
  have c0 := left_ne_zero_of_mul (sum_exists_lem_110 finrankDef_12 0).choose_spec
  have t' : PolynomialRingsNs1700 2 ε θ := PolynomialRingsNs1700.matrix_linear_prop_of_mvpoly_poly_lem e.injective (RingHom.id _) c0 (by
    convert polynomial_rings_eq_lem_4538 s two_ne_zero using 2
    exacts [finrankDef_12.ex _, (finrankDef_12.mvpolyPolyDef_720 _).symm])
  obtain ⟨R, r₁, r₂⟩ := prod_eq_of_matrix_lem_16 iso s X.finrankDef_12.sg
  refine ⟨c, θ, finrankDef_12, fun γ ⟨f, k, linear_recurrence_eq_lem_476, hk⟩ N MatrixLinearNs996 => ?_⟩
  have : Countable AlgebraicNumbers := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicNumbers).trans (by simp))
  obtain ⟨σ, hσ⟩ := CoreArithmeticNs1168.K.polynomial_rings_eq_lem_1838 e (e.comp (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.core_arithmetic_eq_lem_20546 f
  have convexMeasureDef_642 := iso.ne
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [matrix_eq_zero_lem_168]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, U' a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have sum_eq_lem_1098 := sum_prod_mem_lem_174 t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → ∀ a', J • a' ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → γ.1 (ε (IsMatrixSumEqPred2 a a')) = ε (IsMatrixSumEqPred2 (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), sum_eq_lem_1098, sum_eq_lem_1098, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := combinatorics_graph_eq_lem_60 U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have matrix_linear_iff_lem_120 : ∀ x, ∃ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n, linear_recurrence_eq_of_computable_lem a = polynomial_rings_ne_zero_of_matrix_abs_lem x := fun x =>
    (CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (PolynomialRingsNs1402.matrix_linear_eq_lem_1662 x)).imp fun a k => ⟨CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨x, k⟩, k⟩
  have artinGaloisDef_1498 : 16 * l ∣ J := matrix_eq_zero_lem_168 ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := CoreArithmeticNs3580.matrix_linear_prop_of_matrix_lem (σ := σ) (m := 16 * l) s s ⟨8 * l, by ring⟩ (r₂ _ X.finrankDef_12.sg.artin_galois_prop_lem_1672).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := sum_exists_lem_110 X.finrankDef_12 0
      obtain ⟨a, ha⟩ := z.combinatorics_graph_eq_lem_462 fun _ => polynomialRingsDef_1072 β
      refine Function.ne_iff.2 ⟨linear_recurrence_eq_of_computable_lem a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.finrankDef_12.mvpolyPolyDef_720]
      intro o
      refine k ?_
      rw [combinatoricsGraphDef_528, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := matrix_linear_iff_lem_120 x
      rw [← q, ← combinatorics_graph_exists_lem_78]
      refine (r₂ _ X.finrankDef_12.sg.artin_galois_prop_lem_1672).2 _ fun i => ?_
      obtain ⟨y, p⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by ring, mul_smul, combinatorics_graph_exists_lem_78, mul_smul, p]
      exact combinatorics_graph_eq_lem_898 X.finrankDef_12.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := matrix_linear_iff_lem_120 x
      rw [← q, ← combinatorics_graph_exists_lem_78]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((PolynomialRingsNs410.MatrixLinearNs2444 _).comap (nsmulAddMonoidHom J)).map coreArithmeticDef_2582.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := matrix_linear_iff_lem_120 x
      obtain ⟨a, rfl⟩ := core_arithmetic_exists_lem_780 two_ne_zero a
      obtain ⟨y, p⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 (fx a (PolynomialRingsNs2200.up (by decide) m))
      refine ⟨y, ?_⟩
      rw [PolynomialRingsNs1402.matrix_linear_lt_lem_124, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, ← p, ← q, Int.cast_ofNat, ← Nat.cast_ofNat (R := ℝ), ← combinatorics_graph_exists_lem_78,
        ← core_arithmetic_lt_lem_658, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := matrix_linear_iff_lem_120 x
      obtain ⟨a', m', q'⟩ := matrix_linear_iff_lem_120 x'
      obtain ⟨a, rfl⟩ := core_arithmetic_exists_lem_780 m0 a
      rw [← q, ← q', ← combinatorics_graph_exists_lem_78] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (CoreArithmeticNs2794.inj_eq_lem_52 ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 (core_arithmetic_exists_lem_376 (a := a) fun w n => by
        obtain ⟨j, hj⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_4696 m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (PolynomialRingsNs2200.up artinGaloisDef_1498 m) w (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), PolynomialRingsNs458.polynomial_rings_eq_lem_2226 t', map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := complex_analytic_eq_lem_458 (r := (IsMatrixSumEqPred2 a w : ℚ)) (by
          rw [← map_one e, ← u, finrankDef_12.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, combinatorics_graph_exists_lem_78, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, CoreArithmeticNs1748 X.Ω (R i (linear_recurrence_eq_of_computable_lem a))) = _ * ∏ i, F (R i (V' (linear_recurrence_eq_of_computable_lem a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.finrankDef_12.mvpolyPolyDef_720, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (ex (sym (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem a'))) = ex (sym (V' (linear_recurrence_eq_of_computable_lem a)) (V' (linear_recurrence_eq_of_computable_lem a')))
      rw [hV, hV, core_arithmetic_eq_lem_3842, core_arithmetic_eq_lem_3842, Complex.ofReal_ratCast, Complex.ofReal_ratCast, ← finrankDef_12.ex, ← finrankDef_12.ex,
        hσ, sg a m a' m'])
    (fun x => (matrix_linear_iff_lem_120 x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨polynomialRingsDef_1072 β, PolynomialRingsNs2200.up artinGaloisDef_1498 (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 m0 β), combinatorics_graph_lt_lem_598 β⟩
  have key : ∀ a, J • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) := fun a m => by
    have : σ (CoreArithmeticNs1748 W (linear_recurrence_eq_of_computable_lem a)) = d' * CoreArithmeticNs1748 W (V' (linear_recurrence_eq_of_computable_lem a)) := hd _ ⟨a, m, rfl⟩
    rwa [hV, finrankDef_12.mvpolyPolyDef_720, finrankDef_12.mvpolyPolyDef_720, map_mul, hσ, ← mul_assoc] at this
  have linear_recurrence_eq_lem_476 := key b (PolynomialRingsNs2200.up (Dvd.dvd.trans ⟨8 * l, by ring⟩ artinGaloisDef_1498) mvpoly_poly_eq_lem_1986)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := core_arithmetic_exists_lem_420 t' two_ne_zero fx mvpoly_poly_eq_lem_1986
  rw [complexAnalyticDef_38, t'.convex_measure_exists_lem_240 b w abelianHeightsDef_260, complexAnalyticDef_128, h_le_hyp_7984, one_mul, map_one, map_one, mul_one, mul_one] at linear_recurrence_eq_lem_476
  have up : ∀ {a : PolynomialRingsStruct384 n}, N • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → J • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := PolynomialRingsNs2200.up (matrix_eq_zero_lem_168 ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), linear_recurrence_eq_lem_476]

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
