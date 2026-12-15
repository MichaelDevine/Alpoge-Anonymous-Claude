import Proofs.MatrixLinear.CoreArithmeticNs3178MatrixLinearNs1012
import Proofs.MatrixLinear.CoreArithmeticNs170MatrixEq1448
import Proofs.MatrixLinear.CombinatoricsGraphNs8MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2296Cone2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
open Matrix MatrixLinearNs2372 CoreArithmeticNs170 NormedSpace
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 CoreArithmeticNs4008 SchemesCurvesNs450 Pair IsMatrixMatrixExistsPred24)
open CoreArithmeticNs3740 (matrixDef_582 AbelianHeightsNs490 euclid_norm_eq_lem_8 MatrixLinearNs974 ConvexMeasureNs1758 core_arithmetic_le_lem_14)
open CoreArithmeticNs3740.A
variable {D : PolynomialRingsNs280} {m g g' X Y : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a e' : CoreArithmeticNs1920 m ℚ} {z A : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {h : CoreArithmeticNs1920 D.n ℝ} {x y v : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ} {i : Fin 2} {l α : CoreArithmeticNs1920 D.n ℚ}
theorem card_exists_lem_12 {n : ℕ} (b c : CoreArithmeticNs1920 n ℚ) : artin_galois_iff_lem_86 (b * c) = artin_galois_iff_lem_86 b * artin_galois_iff_lem_86 c := map_mul matrixDef_730 b c
theorem matrix_linear_eq_lem_12836 (b : CoreArithmeticNs1920 m ℚ) : (artin_galois_iff_lem_86 b).trace = b.trace := (AddMonoidHom.map_trace (Rat.castHom ℝ) b).symm
theorem MatrixLinearNs1012.r {b b' : CoreArithmeticNs1920 m ℚ} (j : MatrixLinearNs1012 ψ b b') : MatrixLinearNs1012 (artin_galois_iff_lem_86 ψ) (artin_galois_iff_lem_86 b) (artin_galois_iff_lem_86 b') := (card_exists_lem_12 bᵀ ψ).symm.trans ((congrArg artin_galois_iff_lem_86 j).trans (card_exists_lem_12 _ _))
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem matrix_linear_eq_lem_13202 (f : coreArithmeticDef_224 (t i) v = v) : Commute (combinatoricsGraphDef_26 ρ v) (artin_galois_iff_lem_86 (e i)) := by
  have := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulRight ℝ (artin_galois_iff_lem_86 (e i)) ∘ₗ contDef_18 ρ ∘ₗ (artin_galois_iff_lem_86 (1 + t i)).mulVecLin)
    (f₂ := LinearMap.mulLeft ℝ (artin_galois_iff_lem_86 (e i)) ∘ₗ contDef_18 ρ ∘ₗ (artin_galois_iff_lem_86 (1 + t i)).mulVecLin) fun k => by
      have u : Pi.basisFun ℝ _ k = matrix_linear_prop_of_prime_lem_26 (Pi.single k 1) := funext fun j => by by_cases c : j = k <;> simp [matrix_linear_prop_of_prime_lem_26, c]
      have := congrArg artin_galois_iff_lem_86 (((p.inv i).2.2.2.2.2.2 ((1 + t i) *ᵥ Pi.single k 1)).1 (by
        rw [mulVec_mulVec, mul_add, mul_one, (p.inv i).2.1, add_comm]))
      rwa [card_exists_lem_12, card_exists_lem_12, sum_eq_lem_2360, ← matrix_linear_eq_lem_7686, ← u] at this) ((2 : ℝ)⁻¹ • v)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, sum_eq_lem_954 (1 + _), map_add,
    map_one, mulVec_smul, add_mulVec, one_mulVec, show matrixDef_730 (t i) *ᵥ v = v from f, ← two_smul ℝ v, inv_smul_smul₀ two_ne_zero] at this
theorem matrix_linear_eq_lem_7932 (v) : MatrixLinearNs1012 (artin_galois_iff_lem_86 ψ) (combinatoricsGraphDef_26 ρ v) (-combinatoricsGraphDef_26 ρ v) := (artin_galois_eq_zero_lem_764 p v).trans (mul_neg _ _).symm
theorem matrix_linear_eq_lem_700 (v) : MatrixLinearNs1012 (artin_galois_iff_lem_86 ψ) (matrixDef_326 ρ z v) (-matrixDef_326 ρ z v) := by
  rw [MatrixLinearNs1012, matrixDef_326, transpose_add, transpose_smul, add_mul, smul_mul_assoc, artin_galois_eq_zero_lem_764 p, matrix_iff_lem_128.2 p.cm.2.2.2.2.1]; simp [mul_add, add_comm]
omit p in
theorem matrix_linear_eq_lem_4634 {x'} (u : A * matrixDef_326 ρ z x = matrixDef_326 ρ z x' * A) : A * wittSubspaceDef_1018 ρ z x = wittSubspaceDef_1018 ρ z x' * A := by
  have : A * (Real.pi / 2) • matrixDef_326 ρ z x = (Real.pi / 2) • matrixDef_326 ρ z x' * A := by rw [mul_smul_comm, u, smul_mul_assoc]
  open scoped Matrix.Norms.Operator in exact SemiconjBy.exp_right this
theorem matrix_linear_eq_lem_9636 (u : SchemesCurvesNs116 ρ ψ a h (e i) e') : e' * e' = e' ∧ MatrixLinearNs1012 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := det_abs_eq_lem_8 p u
  obtain ⟨-, -, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := p.inv i
  have k : artin_galois_iff_lem_86 e' = val_lt_lem_128 core_arithmetic_le_lem_4728 (artin_galois_iff_lem_86 (e i)) := by rw [← mul_one (artin_galois_iff_lem_86 e'), ← core_arithmetic_le_lem_2850, ← mul_assoc, w]; rfl
  have j : MatrixLinearNs1012 (artin_galois_iff_lem_86 ψ) A A⁻¹ := by rw [MatrixLinearNs1012, ← mul_one (_ * _), ← core_arithmetic_le_lem_2850, ← mul_assoc, u.1]
  have j' : MatrixLinearNs1012 (artin_galois_iff_lem_86 ψ) A⁻¹ A := by rw [MatrixLinearNs1012, ← congrArg (A⁻¹ᵀ * ·) u.1, ← mul_assoc, ← mul_assoc, ← transpose_mul, core_arithmetic_le_lem_2850, transpose_one, one_mul]
  have d : e' * e' = e' := matrix_inj_eq_lem_40 ((card_exists_lem_12 _ _).trans (by rw [k, ← map_mul, ← card_exists_lem_12, mvpoly_poly_eq_lem_1986, ← k]; rfl))
  have c : artin_galois_iff_lem_86 a = val_lt_lem_128 core_arithmetic_le_lem_4728 (artin_galois_iff_lem_86 a) := show artin_galois_iff_lem_86 a = A * artin_galois_iff_lem_86 a * A⁻¹ by rw [u.2.1, mul_assoc, core_arithmetic_le_lem_2850, mul_one]
  refine ⟨d, matrix_inj_eq_lem_40 ((card_exists_lem_12 _ _).trans (.trans ?_ (card_exists_lem_12 _ _).symm)), matrix_inj_eq_lem_40 ((card_exists_lem_12 _ _).trans (.trans ?_ (card_exists_lem_12 _ _).symm)),
    Nat.cast_injective (R := ℚ) (Rat.cast_injective (α := ℝ) ?_)⟩
  · have := (j.mul (MatrixLinearNs1012.r polynomial_rings_eq_lem_4406)).mul j'
    rw [← mul_assoc] at this
    exact (congrArg (fun E => MatrixLinearNs1012 (artin_galois_iff_lem_86 ψ) E E) k).mpr this
  · rw [k, c, ← map_mul, ← map_mul, ← card_exists_lem_12, polynomial_rings_eq_lem_3516, card_exists_lem_12]
  · rw [← matrix_linear_eq_lem_11092 d, ← matrix_linear_eq_lem_11092 mvpoly_poly_eq_lem_1986, ← matrix_linear_eq_lem_12836, ← matrix_linear_eq_lem_12836, k]
    exact (trace_mul_cycle A _ A⁻¹).trans (by rw [core_arithmetic_le_lem_4728, one_mul])
omit p in
theorem matrixLinearDef_962 (hh : h ∈ CoreArithmeticNs4008 D) (c : artin_galois_iff_lem_86 l * h = h * artin_galois_iff_lem_86 (t i)) (f : coreArithmeticDef_224 l v = v) : ∃ w, h *ᵥ w = v ∧ coreArithmeticDef_224 (t i) w = w :=
  have I := core_arithmetic_eq_lem_15496 (closed_abs_eq_lem_4 hh)
  ⟨_, I.symm.core_arithmetic_mem_lem_6 v, by rw [← I.core_arithmetic_mem_lem_6 (coreArithmeticDef_224 _ _), coreArithmeticDef_224, mulVec_mulVec _ h]; exact congrArg _ (by rw [← artin_galois_iff_lem_86, ← c, ← mulVec_mulVec, I.symm.core_arithmetic_mem_lem_6]; exact f)⟩
theorem matrix_linear_eq_lem_12982 (hh : h ∈ CoreArithmeticNs4008 D) (c : artin_galois_iff_lem_86 l * h = h * artin_galois_iff_lem_86 (t i)) (u : SchemesCurvesNs116 ρ ψ a h (e i) e') (f : coreArithmeticDef_224 l v = v) : Commute (combinatoricsGraphDef_26 ρ v) (artin_galois_iff_lem_86 e') := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨v, rfl, f'⟩ := matrixLinearDef_962 hh c f
  exact (IsUnit.of_mul_eq_one _ (det_abs_eq_lem_8 p u).2.1).mul_right_cancel (by
    rw [mul_assoc, w, ← mul_assoc, ← u.2.2, mul_assoc, (matrix_linear_eq_lem_13202 p f').eq, mul_assoc, ← u.2.2, ← mul_assoc, ← mul_assoc, w])
end
variable (ρ ψ a z y e q i l e') in
structure ConvexMeasureSitesNs : Prop where
  id : e' * e' = e' ∧ MatrixLinearNs1012 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank
  polynomialRingsDef_124 : ∀ v, coreArithmeticDef_224 l v = v → Commute (combinatoricsGraphDef_26 ρ v) (artin_galois_iff_lem_86 e')
  ne : (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)).Nonempty
  mv : ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), (∃ h ∈ CoreArithmeticNs4008 D, h *ᵥ y = x ∧ SchemesCurvesNs116 ρ ψ a h (e i) e') ∧ matrixDef_326 ρ z x ^ 2 * artin_galois_iff_lem_86 e' = -artin_galois_iff_lem_86 e' ∧
    Commute (artin_galois_iff_lem_86 e') (matrixDef_326 ρ z x) ∧ artin_galois_iff_lem_86 ψ * wittSubspaceDef_1018 ρ z x * artin_galois_iff_lem_86 e' = artin_galois_iff_lem_86 ψ * matrixDef_326 ρ z x * artin_galois_iff_lem_86 e' ∧
    ∀ v ∈ D.pp x, coreArithmeticDef_224 l v = v → (combinatoricsGraphDef_26 ρ v ^ 2 * artin_galois_iff_lem_86 e').trace = q * euclid_norm_eq_lem_8 D x v
variable (R : CoreArithmeticNs3162 ρ ψ a z y t e X q)
include R
theorem mvpolyPolyIdealDef_138 (hx : x ∈ D.X) : (artin_galois_iff_lem_86 ψ * wittSubspaceDef_1018 ρ z x).PosDef := matrix_linear_eq_lem_5316 R.pair.1 R.cut.2.1 R.pair.2.2 hx
theorem artin_galois_le_lem_2152 (hx : x ∈ D.X) : MatrixLinearNs1012 (artin_galois_iff_lem_86 ψ * wittSubspaceDef_1018 ρ z x) (artin_galois_iff_lem_86 a) (-artin_galois_iff_lem_86 a) := by
  rw [MatrixLinearNs1012, ← mul_assoc, matrix_linear_eq_lem_2466 R.pair.1, mul_neg, neg_mul, mul_assoc, mul_assoc, (matrix_linear_mem_lem_486 R.pair.1 (.refl _) (matrix_linear_eq_lem_3282 R.pair.1 x).symm).eq]
theorem convex_measure_le_lem_54 (n : MatrixLinearNs974 D Y α) (c : l * α = α * t i) (r : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (artin_galois_iff_lem_86 l)) (u : SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 α) (e i) e') : ConvexMeasureSitesNs ρ ψ a e' z e y q i l := by
  have p := R.pair.1
  replace c := (card_exists_lem_12 _ _).symm.trans ((congrArg artin_galois_iff_lem_86 c).trans (card_exists_lem_12 _ _))
  have cm := fun v => matrix_linear_eq_lem_12982 (v := v) p n.2.1 c u
  have x0 : artin_galois_iff_lem_86 α *ᵥ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := ⟨(closed_abs_eq_lem_4 n.2.1).2 y R.cut.2.1, by
    rw [mulVec_mulVec, c, ← mulVec_mulVec]; exact congrArg _ (R.cut.2.2.2 i)⟩
  refine ⟨matrix_linear_eq_lem_9636 p u, cm, ⟨_, x0⟩, fun x hx => ?_⟩
  obtain ⟨v, -, rfl, f⟩ := combinatorics_graph_exists_lem_98 x0.1 hx.1
  replace f := f _ r hx.2 x0.2
  have matrix_linear_eq_lem_13958 : Commute (artin_galois_iff_lem_86 e') (artin_galois_iff_lem_86 a) := (card_exists_lem_12 _ _).symm.trans ((congrArg artin_galois_iff_lem_86 (matrix_linear_eq_lem_9636 p u).2.2.1.symm).trans (card_exists_lem_12 _ _))
  obtain ⟨A, u, w⟩ := u
  have u' := matrix_linear_eq_lem_102 (matrix_linear_eq_lem_616 p v) u
  have w' : artin_galois_iff_lem_86 e' * (exp (combinatoricsGraphDef_26 ρ v) * A) = exp (combinatoricsGraphDef_26 ρ v) * A * artin_galois_iff_lem_86 (e i) := by
    rw [← mul_assoc, ← (cm v f).exp_left.eq, mul_assoc, w, mul_assoc]
  have c' : artin_galois_iff_lem_86 l * (exp (ad D.L ℝ v) * artin_galois_iff_lem_86 α) = exp (ad D.L ℝ v) * artin_galois_iff_lem_86 α * artin_galois_iff_lem_86 (t i) := by
    rw [← mul_assoc, (Commute.exp_right (show Commute (artin_galois_iff_lem_86 l) _ from (r.1.2 v).trans (by rw [f]))).eq, mul_assoc, c, mul_assoc]
  have hh := matrix_linear_mem_lem_2124 (matrix_linear_mem_lem_1518 v) n.2.1
  rw [mulVec_mulVec] at hx ⊢
  generalize exp (combinatoricsGraphDef_26 ρ v) * A = A at u' w'
  generalize exp (ad D.L ℝ v) * artin_galois_iff_lem_86 α = h at u' c' hh hx
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := det_abs_eq_lem_8 p u'
  have two : matrixDef_326 ρ z (h *ᵥ y) ^ 2 * artin_galois_iff_lem_86 e' = -artin_galois_iff_lem_86 e' := (IsUnit.of_mul_eq_one _ core_arithmetic_le_lem_2850).mul_right_cancel (by
    rw [mul_assoc, neg_mul, w', ← mul_assoc, ← (SemiconjBy.pow_right (matrix_linear_eq_lem_866 p u' y) 2).eq, mul_assoc, ← mul_neg]
    exact congrArg _ (p.two i y R.cut.2.1 (R.cut.2.2.2 i)).1)
  refine ⟨⟨h, hh, rfl, A, u', w'⟩, two, matrix_linear_eq_lem_7920 p matrix_linear_eq_lem_13958 (cm _ hx.2).symm, ?_, fun v coreArithmeticDef_584 f => ?_⟩
  · rw [mul_assoc, mul_assoc, ← congrArg (wittSubspaceDef_1018 ρ z _ * ·) (LT.A.CombinatoricsGraphNs8.matrix_linear_eq_lem_988 ((mul_assoc _ _ _).symm.trans (sq (matrixDef_326 ρ z _) ▸ two))),
      ← mul_assoc (wittSubspaceDef_1018 ρ z _), L.core_arithmetic_eq_lem_19690, one_mul]
  obtain ⟨v, rfl, f'⟩ := matrixLinearDef_962 hh c' f
  have I := core_arithmetic_eq_lem_15496 (closed_abs_eq_lem_4 hh)
  obtain ⟨s, b⟩ := coreArithmeticDef_584
  rw [show euclid_norm_eq_lem_8 D _ _ = euclid_norm_eq_lem_8 D y v from I.euclid_norm_eq_lem_8 y v, ← R.mvpoly_poly_tot_deg_le_lem_20.2.1 i v ⟨h⁻¹ *ᵥ s, by
    rw [← I.core_arithmetic_mem_lem_6 v, ← b, mulVecLin_apply, mulVecLin_apply, I.ad, ← mulVec_mulVec, ← mulVec_mulVec, I.core_arithmetic_mem_lem_6]⟩ f', ← mul_one (_ * artin_galois_iff_lem_86 e'), ← core_arithmetic_le_lem_2850,
    ← mul_assoc, mul_assoc _ _ A, w', ← mul_assoc, ← (SemiconjBy.pow_right (u'.2.2 v) 2).eq, mul_assoc A, trace_mul_cycle, core_arithmetic_le_lem_4728, one_mul]
theorem matrix_linear_mem_lem_8 : z ∈ Submodule.span ℝ {b | ∃ k ≤ m, Odd k ∧ b = artin_galois_iff_lem_86 a ^ k} := by
  have p := R.pair.1
  obtain ⟨P, k⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ (artin_galois_iff_lem_86 a)).le p.cm.2.2.2.2.2.1
  replace k : z = _ := k.symm.trans ((aeval_eq_aeval_mod_charpoly _ P).trans (Polynomial.aeval_eq_sum_range' (n := m + 1)
    (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le P (charpoly_monic _)).trans_eq (by simp))) _))
  generalize P %ₘ (artin_galois_iff_lem_86 a).charpoly = P at k
  have j : -z = ∑ k ∈ Finset.range (m + 1), P.coeff k • (-artin_galois_iff_lem_86 a) ^ k := (det_abs_eq_lem_10 p).mul_left_cancel (by
    rw [← matrix_iff_lem_128.2 p.cm.2.2.2.2.1, k, transpose_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, MatrixLinearNs1012.pow ((matrix_linear_eq_lem_2466 p).trans (mul_neg _ _).symm) k])
  rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℝ), two_smul, ← sub_neg_eq_add, j, k, ← Finset.sum_sub_distrib]
  refine sum_mem fun k b => ?_
  rcases k.even_or_odd with o | o <;> rw [o.neg_pow]
  · rw [sub_self]; exact zero_mem _
  · have := Submodule.subset_span (R := ℝ) (s := {b | ∃ k ≤ m, Odd k ∧ b = artin_galois_iff_lem_86 a ^ k}) ⟨k, Nat.le_of_lt_succ (Finset.mem_range.1 b), o, rfl⟩
    exact sub_mem (Submodule.smul_mem _ _ this) (Submodule.smul_mem _ _ (neg_mem this))
theorem matrix_linear_le_lem_226 (V : ConvexMeasureSitesNs ρ ψ a e' z e y q i l) {k : ℕ} (b : k ≤ m) : ((-a) ^ k * a ^ k * e').trace ≤ (X + 2) ^ (2 * (m * (1 + m) + m)) := by
  have p := R.pair.1
  obtain ⟨x, hx⟩ := V.ne
  have j : MatrixLinearNs1012 (artin_galois_iff_lem_86 ψ) (artin_galois_iff_lem_86 a) (-artin_galois_iff_lem_86 a) := (matrix_linear_eq_lem_2466 p).trans (mul_neg _ _).symm
  have w := matrix_linear_mem_lem_486 p (.refl _) (matrix_linear_eq_lem_3282 p x).symm
  obtain ⟨P, P', o, Q⟩ := matrix_linear_eq_lem_7766 (mvpolyPolyIdealDef_138 R hx.1)
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have j' : MatrixLinearNs1012 (Pᵀ * P) (artin_galois_iff_lem_86 a) (-artin_galois_iff_lem_86 a) := Q ▸ artin_galois_le_lem_2152 R hx.1
  have mvpoly_poly_eq_lem_1986 := matrix_linear_prop_lem_2090 o j' (by linarith) (T := X + 2) (by
    have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
    rw [neg_mul, trace_neg, ← card_exists_lem_12, matrix_linear_eq_lem_12836]
    push_cast at this
    nlinarith [X.cast_nonneg (α := ℝ)])
  have polynomial_rings_eq_lem_4406 : ∀ k, AbelianHeightsNs314 (X + 2) (k * (1 + m)) (val_lt_lem_128 (mul_eq_one_comm.1 o) (artin_galois_iff_lem_86 a ^ k)) := fun k => by
    induction k with
    | zero => exact fun a b => by rw [pow_zero, map_one, one_apply]; split_ifs <;> simp
    | succ k ih => rw [pow_succ, map_mul, add_mul, one_mul, ← add_assoc]; exact ih.mul PolynomialRingsNs1210 mvpoly_poly_eq_lem_1986
  have := (poly_tot_deg_mem_of_mvpoly_lem (mvpolyPolyIdealDef_138 R hx.1) (mvpolyPolyIdealDef_138 R hx.1) (w.pow_left k).eq (j.pow k) ((card_exists_lem_12 _ _).symm.trans (congrArg artin_galois_iff_lem_86 V.id.1)) V.id.2.1.r
    ((V.mv x hx).2.2.1.smul_right _).exp_right).trans ((matrix_linear_le_lem_264 o (j'.pow k) PolynomialRingsNs1210 (polynomial_rings_eq_lem_4406 k)).trans (computable_le_lem_16 PolynomialRingsNs1210 (b := 2 * (m * (1 + m) + m)) (by nlinarith)))
  rw [sum_eq_lem_954 a, sum_eq_lem_954 e', ← map_neg, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← sum_eq_lem_954, matrix_linear_eq_lem_12836] at this
  exact_mod_cast this

end PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
