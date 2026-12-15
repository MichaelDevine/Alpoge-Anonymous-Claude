import Proofs.CoreArithmetic.MatrixLinearNs1292MatrixCardExists
import Proofs.CoreArithmetic.KSumEq62
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat
import Proofs.ArtinGalois.ArtinGaloisNs2210TensorLiouvilleEq
import Proofs.CoreArithmetic.MMatrixSumEq
import Proofs.MatrixLinear.MMatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1022
open PureShimura Matrix Finset PolynomialRingsNs274 K K.P Module IntermediateField
open PureShimura.Lie (CombinatoricsGraphNs366)
open PureShimura.Top (CoreArithmeticNs2402)
open PureShimura.LT.M (ArtinGaloisNs206)

section
variable {s : K.Sc} {i j : ℕ} {x y : ℂ}
theorem up (h : PolynomialRingsNs410 (s.convex_measure_le_lem_54 i) x) (l : i ≤ j := by omega) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) x := polynomial_rings_le_lem_1476 h (s.up l)
theorem core_arithmetic_le_lem_90 (h : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) x) (h' : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) y) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 (j + 1)) (x * y) := polynomial_rings_le_lem_1476 (card_sum_le_lem_134 h h' (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 j))) (s.matrix_linear_le_lem_32 j 4)
theorem mvpoly_poly_coeff_ne_zero_lem (h : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) x) (h' : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) y) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 (j + 1)) (x + y) := polynomial_rings_le_lem_1476 (polynomial_rings_le_lem_932 h h' (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 j))) (s.matrix_linear_le_lem_32 j 4)
theorem matrix_linear_le_lem_2338 {ι : Type} {t : Finset ι} {f : ι → ℂ} (c : #t ≤ s.convex_measure_le_lem_54 j) (h : ∀ a ∈ t, PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) (f a)) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 (j + 1)) (∑ a ∈ t, f a) :=
  polynomial_rings_le_lem_1476 (card_sum_prod_le_lem_10 c h) (s.matrix_linear_le_lem_32 j 4)
theorem submoduleDef_176 {c : ℤ} (h : |c| ≤ s.convex_measure_le_lem_54 j) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) (c : ℂ) := polynomial_rings_le_of_abs_lem_8 h (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 j))
theorem polynomial_rings_eq_lem_2 {c : ℕ} (h : c ≤ s.convex_measure_le_lem_54 j) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) (c : ℂ) := Int.cast_natCast (R := ℂ) c ▸ submoduleDef_176 (by simpa using h)
theorem matrix_linear_le_lem_2040 : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) (1 : ℂ) := Nat.cast_one (R := ℂ) ▸ polynomial_rings_eq_lem_2 (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 j))
theorem artin_galois_eq_lem_252 : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) (0 : ℂ) := polynomial_rings_le_lem_102 (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 j))
theorem artin_galois_le_lem_2234 (h : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) x) (h' : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) y) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 (j + 2)) (x - y) := by
  simpa [sub_eq_add_neg] using mvpoly_poly_coeff_ne_zero_lem (up h) (core_arithmetic_le_lem_90 (submoduleDef_176 (c := -1) (by simpa using IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 j) (k := 1))) h')
theorem matrix_linear_le_lem_32 {R : ℕ} (h : PolynomialRingsNs410 R x) : PolynomialRingsNs410 R (star x) := coeff_ne_zero_lem_18 (starRingEnd ℂ) h
theorem mvpoly_poly_submodule_iff_lem_2 {n : ℕ} (h : PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) x) (c : n ≤ s.convex_measure_le_lem_54 j) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 (j + 1)) (x ^ n) := by
  simpa using polynomial_rings_le_lem_1476 (prod_le_of_card_lem_2 (s := range n) (f := fun _ => x) ((card_range n).trans_le c) fun _ _ => h) (s.matrix_linear_le_lem_32 j 4)
end
variable {F G : Sc} {R : ℕ} {E : CoreArithmeticNs2402}
theorem fin (h : ArtinGaloisNs3068 F G) (b : ContainsSpecialLinear R) (j : ℕ) (l : j ≤ 99 := by omega) : (coreArithmeticDef_1832 h.1 b).convex_measure_le_lem_54 j ≤ G R := ((coreArithmeticDef_1832 h.1 b).up l).trans (h.2 R)
theorem polynomial_rings_le_lem_12 (g : PolynomialRingsNs712 F) (R : ℕ) : A 1 R ≤ F R := core_arithmetic_le_lem_2526 g (j := 1) (n := 1) (by omega) R
theorem PolynomialRingsNs90.up {R' : ℕ} (h : PolynomialRingsNs90 R E) (l : R ≤ R') : PolynomialRingsNs90 R' E := h.trans (adjoin.mono _ _ _ fun _ a => ⟨a.1, polynomial_rings_le_lem_1476 a.2 l⟩)

theorem gen (b : ContainsSpecialLinear R) (h : PolynomialRingsNs90 R E) : ∃ ζ, PolynomialRingsNs410 (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧ adjoin ℚ {ζ} = E ∧ FiniteDimensional ℚ E ∧
    finrank ℚ E ≤ A 1 R := by
  obtain ⟨-, -, ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, -, polynomialRingsDef_754⟩ := ArtinGaloisNs2210.artin_galois_le_lem_292 MatrixLinearNs2644.norm_le_lem_130 R {z ∈ E | PolynomialRingsNs410 R z} b fun _ => And.right
  rw [show adjoin ℚ {z ∈ E | PolynomialRingsNs410 R z} = E from le_antisymm (adjoin_le_iff.2 fun _ => And.left) h] at matrix_linear_mem_lem_616 polynomialRingsDef_754
  have : FiniteDimensional ℚ E := matrix_linear_mem_lem_616 ▸ adjoin.finiteDimensional matrix_linear_ne_zero_lem_38.tower_top
  have := NumberField.of_module_finite ℚ E
  exact ⟨ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, inferInstance, polynomialRingsDef_754.1⟩
theorem finrank_exists_lem_40 [FiniteDimensional ℚ E] (β : Basis (Fin (finrank ℚ E)) ℚ E) : ∃ K : ArtinGaloisNs206 E, K.d = finrank ℚ E ∧ ∀ k, ∃ j, K.a k = β j := by
  choose s hs using fun φ : E →ₐ[ℚ] ℂ =>
    (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 φ.toRingHom
  replace hs : ∀ φ (x : E), s φ x = φ x := hs
  let o := Fintype.equivFinOfCardEq (AlgHom.card ℚ E ℂ)
  have tr : ∀ x : E, ∑ t, s (o.symm t) x = (Algebra.trace ℚ E x : ℚ) := fun x => by
    simp only [hs]
    exact (o.symm.sum_comp fun φ => φ x).trans (trace_eq_sum_embeddings ℂ).symm
  refine ⟨⟨_, fun t => s (o.symm t), fun k => β k, fun k => β.traceDual k, fun k => ⟨(β k).2, (β.traceDual k).2⟩, fun σ =>
    ⟨o (σ.toRingHom.toRatAlgHom.comp E.val), fun x m => ?_⟩, fun x m => ⟨_, tr ⟨x, m⟩⟩, fun k l => ?_⟩, rfl, fun k => ⟨k, rfl⟩⟩
  · rw [o.symm_apply_apply]; exact (hs (σ.toRingHom.toRatAlgHom.comp E.val) ⟨x, m⟩).symm
  · simp only [← map_mul]
    refine (tr (β.traceDual k * β l)).trans ?_
    rw [β.trace_traceDual_mul]
    simp [apply_ite, eq_comm]
theorem abs_sum_le_lem_140 {X : ℕ} (K : ArtinGaloisNs206 E) (d : K.d ≤ X) (a : LinearRecurrenceNs128 X K.a) (b : LinearRecurrenceNs128 X K.b) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (ε : Fin K.d → ℝ)
    (e : ∀ t, |ε t| = 1) : ∃ q : Fin K.d → ℤ, (∀ k, |q k| ≤ (tensorPower (tensorPower X) : ℕ)) ∧ ∀ t, 0 < ε t * (K.s t (∑ k, q k * K.a k)).re := by
  obtain ⟨c, h⟩ := K.sum_exists_lem_100 re ε
  have norm_sum_eq_lem_28 : ∀ t z, PolynomialRingsNs410 X z → ‖K.s t z‖ ≤ X + 1 := fun t z u => (MatrixLinearNs2644.norm_le_lem_130 X _ (coeff_ne_zero_lem_18 (K.s t).toRingHom u)).1
  have dX : (K.d : ℝ) ≤ X := Nat.cast_le.2 d
  have MatrixLinearNs766 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have sl : ∀ f : Fin K.d → ℝ, (∀ k, f k ≤ X + 1) → ∑ k, f k ≤ X * (X + 1) := fun f u =>
    (sum_le_card_nsmul _ _ _ fun k _ => u k).trans (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr)
  have IsCoreArithmeticLtPred24 : ∀ k, |c k| ≤ X * (X + 1) := fun k => by
    have : (c k : ℂ) = ∑ t, K.s t (K.b k) * ε t := by
      simp only [← h, mul_sum, mul_left_comm _ (c _ : ℂ)]
      rw [sum_comm]
      simp [← mul_sum, K.du]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
    exact (norm_sum_le _ _).trans (sl _ fun t => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e, mul_one]; exact norm_sum_eq_lem_28 t _ (b k))
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = X * (X + 1) + 1 := ⟨_, rfl⟩
  have MatrixLinearNs996 : 0 < N := by rw [hN]; positivity
  refine ⟨fun k => round (N * c k), fun k => ?_, fun t => ?_⟩
  · have u : N ≤ tensorPower X := le_trans (by rw [hN]; push_cast; nlinarith) (Nat.cast_le.2 (sqrt_norm_sum_le_lem X))
    have v : ((tensorPower X : ℝ) + 2) * (tensorPower X + 2) ≤ tensorPower (tensorPower X) := by exact_mod_cast sqrt_norm_sum_le_lem (tensorPower X)
    have w := abs_sub_abs_le_abs_sub (round (N * c k) : ℝ) (N * c k)
    rw [abs_sub_comm, abs_mul, abs_of_pos MatrixLinearNs996] at w
    have := abs_sub_round (N * c k)
    have := mul_le_mul u ((IsCoreArithmeticLtPred24 k).trans (by linarith : _ ≤ (tensorPower X : ℝ))) (abs_nonneg _) (by positivity)
    refine (Int.cast_le (R := ℝ)).1 ?_
    push_cast
    nlinarith
  · have u : (K.s t (∑ k, (round (N * c k) : ℤ) * K.a k)).re = N * ε t - ∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re := by
      have := congrArg Complex.re (h t)
      simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at this
      simp [← this, mul_sum, sub_mul, mul_assoc]
    have v : |∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re| ≤ X * (X + 1) := (abs_sum_le_sum_abs _ _).trans (sl _ fun k => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
        ((Complex.abs_re_le_norm _).trans (norm_sum_eq_lem_28 t _ (a k))))
    rw [u]
    obtain ⟨v1, v2⟩ := abs_le.1 v
    rcases eq_or_eq_neg_of_abs_eq (e t) with q | q <;> rw [q] <;> linarith

section
variable (g : PolynomialRingsNs712 F) (lin : SumStruct4 F) (b : ContainsSpecialLinear R) {j : ℕ} (h : PolynomialRingsNs90 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 j) E)
include lin h
theorem matrix_linear_eq_lem_7804 : ∃ K : ArtinGaloisNs206 E, K.d ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (j + 3) ∧ LinearRecurrenceNs128 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (j + 3)) K.a ∧ LinearRecurrenceNs128 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (j + 3)) K.b := by
  classical
  obtain ⟨ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, rfl, _, polynomialRingsDef_754⟩ := gen ((coreArithmeticDef_1832 g b).abs_lt_lem_418 j) h
  have l : A 1 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 j) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (j + 1) := (polynomial_rings_le_lem_12 g _).trans ((coreArithmeticDef_1832 g b).computable_eq_lem_30 j).ge
  let p := adjoin.powerBasis (K := ℚ) matrix_linear_ne_zero_lem_38.tower_top
  obtain ⟨K, d, a⟩ := finrank_exists_lem_40 (p.basis.reindex (finCongr p.finrank.symm))
  replace d := d.le.trans (polynomialRingsDef_754.trans l)
  replace a : LinearRecurrenceNs128 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (j + 2)) K.a := fun k => by
    obtain ⟨i, e⟩ := a k
    rw [e, Basis.reindex_apply, p.basis_eq_pow]
    exact (congrArg _ (IntermediateField.coe_pow _ _ _)).mpr (mvpoly_poly_submodule_iff_lem_2 (polynomial_rings_le_lem_1476 matrix_linear_mem_lem_1776 l) (i.2.le.trans (polynomialRingsDef_754.trans l)))
  refine ⟨K, d.trans (coreArithmeticDef_1832 g b).up, fun k => up (a k), fun k => ?_⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, -⟩ := ((lin _ _ _ (of fun l t => K.s t (K.a l)) (fun l => if l = k then 1 else 0) ⊤ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 (j + 2))
    ((Fintype.card_fin _).trans_le (d.trans (coreArithmeticDef_1832 g b).up)) (fun l t => coeff_ne_zero_lem_18 (K.s t).toRingHom (a l))
    fun l => by dsimp only; split_ifs; exacts [matrix_linear_le_lem_2040, artin_galois_eq_lem_252]).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 (fun t => K.s t (K.b k))
    (funext fun l => K.symm.du l k)
  have e : ∑ l, (∑ u, K.s u (K.a l) * y u) * K.s k (K.b l) = y k := K.symm.matrix_linear_prop_of_mvpoly_poly_lem_16 y k
  replace core_arithmetic_le_lem_1694 : ∀ l, ∑ u, K.s u (K.a l) * y u = if l = k then 1 else 0 := congrFun core_arithmetic_le_lem_1694
  simp only [core_arithmetic_le_lem_1694, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at e
  exact ((coreArithmeticDef_1832 g b).computable_eq_lem_30 (j + 2)).symm ▸ polynomial_rings_eq_of_coeff_lem_18 (K.s k).toRingHom (e.symm ▸ y2 k :)
theorem TensorLiouvilleStruct26 (K : ArtinGaloisNs206 E) (w : Fin K.d → ℝ) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (n : ∀ t, w t ≠ 0) :
    ∃ x ∈ E, PolynomialRingsNs410 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (j + 6)) x ∧ ∀ t, 0 < w t * (K.s t x).re := by
  obtain ⟨K', d, a, a'⟩ := matrix_linear_eq_lem_7804 g lin b h
  choose c hc using fun t => K.polynomial_rings_iff_lem_290 (K'.s t)
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := abs_sum_le_lem_140 K' d a a' (fun t x m => hc t x m ▸ re _ x m) (fun t => w (c t) / |w (c t)|) fun t => by
    rw [abs_div, abs_abs, div_self (abs_ne_zero.2 (n _))]
  have m : ∑ k, q k * K'.a k ∈ E := sum_mem fun k _ => mul_mem (intCast_mem E _) (K'.mem k).1
  refine ⟨_, m, matrix_linear_le_lem_2338 (by simpa using d.trans (coreArithmeticDef_1832 g b).up) fun k _ => core_arithmetic_le_lem_90 (submoduleDef_176 ((witt_subspace_eq_lem_336 k).trans (Int.ofNat_le.2 ((coreArithmeticDef_1832 g b).matrix_linear_le_lem_32 _ 2))))
    (up (a k)), fun t => ?_⟩
  obtain ⟨u, e⟩ := K'.polynomial_rings_iff_lem_290 (K.s t)
  obtain rfl : t = c u := ArtinGaloisNs206.cont_eq_zero_lem fun x v => (e x v).trans (hc u x v)
  have := core_arithmetic_exists_lem_182 u
  rwa [hc u _ m, div_mul_eq_mul_div, div_pos_iff_of_pos_right (abs_pos.2 (n _))] at this
variable (cm : CombinatoricsGraphNs366 E)
include cm
theorem matrix_linear_iff_lem_120 (E' : CoreArithmeticNs2402) (e : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) : PolynomialRingsNs90 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (j + 4)) E' := fun x m => by
  obtain ⟨K, -, a, -⟩ := matrix_linear_eq_lem_7804 g lin b h
  obtain ⟨q, -, u⟩ := K.exp ((e x).1 m).1
  have : x = ∑ k, (q k / 2 : ℚ) * (K.a k + star (K.a k)) := by
    have v := congrArg star u
    rw [((e x).1 m).2] at v
    simp only [star_sum, star_mul', star_ratCast] at v
    simp only [Rat.cast_div, Rat.cast_ofNat, div_mul_eq_mul_div, ← sum_div, mul_add, sum_add_distrib, u, v]
    ring
  rw [this]
  exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _ ⟨(e _).2 ⟨add_mem (K.mem k).1
    (LT.A.submodule_mem_lem_62 cm (K.mem k).1), by rw [star_add, star_star, add_comm]⟩, mvpoly_poly_coeff_ne_zero_lem (a k) (matrix_linear_le_lem_32 (a k))⟩)
theorem norm_lt_of_prime_lem : ∃ θ ∈ E, PolynomialRingsNs410 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (j + 7)) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : LinearRecurrenceNs94, σ θ = ρ θ → LT.A.CoreArithmeticNs226 E σ ρ) ∧
    ∃ T : Finset LinearRecurrenceNs94, #T ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (j + 7) ∧ (∀ ρ : LinearRecurrenceNs94, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  classical
  have := cm.1
  obtain ⟨E', -, e⟩ := LT.M.matrix_linear_iff_lem_442 E
  have h' := matrix_linear_iff_lem_120 g lin b h cm E' e
  obtain ⟨K, d, -⟩ := matrix_linear_eq_lem_7804 g lin b h'
  obtain ⟨θ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, -⟩ := gen ((coreArithmeticDef_1832 g b).abs_lt_lem_418 _) h'
  have m : θ ∈ E' := matrix_linear_mem_lem_616 ▸ mem_adjoin_simple_self ℚ θ
  have k : ∀ σ ρ : LinearRecurrenceNs94, σ θ = ρ θ → ∀ x ∈ E', σ x = ρ x := fun σ ρ u => (matrix_linear_mem_lem_616.ge.trans (adjoin_simple_le_iff.2 u) :
    E' ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q => (map_ratCast σ q).trans (map_ratCast ρ q).symm)
  refine ⟨θ, ((e θ).1 m).1, up (polynomial_rings_le_lem_1476 matrix_linear_mem_lem_1776 ((polynomial_rings_le_lem_12 g _).trans ((coreArithmeticDef_1832 g b).computable_eq_lem_30 _).ge)), matrix_linear_ne_zero_lem_38, ((e θ).1 m).2,
    fun σ ρ u x v w => k σ ρ u x ((e x).2 ⟨v, w⟩), univ.image K.s, card_image_le.trans (by simpa using d),
    fun ρ => (K.polynomial_rings_iff_lem_290 ρ).elim fun t u => ⟨_, mem_image_of_mem _ (mem_univ t), (u θ m).symm⟩, fun σ u ρ v w => ?_⟩
  obtain ⟨⟨t, -, rfl⟩, t', -, rfl⟩ := And.intro (mem_image.1 u) (mem_image.1 v)
  exact congrArg _ (ArtinGaloisNs206.cont_eq_zero_lem (k _ _ w))
theorem deriv_val_exists_of_mvpoly_poly_lem : ∃ α ∈ E, PolynomialRingsNs410 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (j + 9)) α ∧ star α = -α ∧ ∀ σ τ : LinearRecurrenceNs94, σ α = τ α → ∀ x ∈ E, σ x = τ x := by
  classical
  obtain ⟨K, d, a, -⟩ := matrix_linear_eq_lem_7804 g lin b h
  obtain ⟨θ, h_le_hyp_7984, h_step_hyp_47404, -, h_step_hyp_20378, h_step_hyp_52408, -⟩ := norm_lt_of_prime_lem g lin b h cm
  have matrix_linear_le_lem_2338 := fun x => LT.A.submodule_mem_lem_62 cm (a := x)
  obtain ⟨δ, d0, d1, d2, d3⟩ : ∃ δ ≠ 0, δ ∈ E ∧ star δ = -δ ∧ PolynomialRingsNs410 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 (j + 5)) δ := by
    obtain ⟨x, m, n⟩ := cm.2.1
    obtain ⟨q, -, rfl⟩ := K.exp m
    obtain ⟨k, u⟩ := not_forall.1 fun u : ∀ k, K.a k - star (K.a k) = 0 => n (Complex.conj_eq_iff_im.1 (show star _ = _ by
      simp only [star_sum, star_mul', star_ratCast, ← sub_eq_zero.1 (u _)]))
    exact ⟨_, u, sub_mem (K.mem k).1 (matrix_linear_le_lem_2338 _ (K.mem k).1), by simp, artin_galois_le_lem_2234 (a k) (matrix_linear_le_lem_32 (a k))⟩
  obtain ⟨_, u, v⟩ := exists_mem_notMem_of_card_lt_card (t := (range (K.d * K.d + 1)).image (Nat.cast : ℕ → ℂ))
    (s := univ.image fun p : Fin K.d × Fin K.d => (K.s p.1 δ * K.s p.1 θ - K.s p.2 δ * K.s p.2 θ) / (K.s p.2 δ - K.s p.1 δ))
    (card_image_le.trans_lt (by simp [card_image_of_injective _ Nat.cast_injective]))
  obtain ⟨N, n, rfl⟩ := mem_image.1 u
  refine ⟨δ * (θ + N), mul_mem d1 (add_mem h_le_hyp_7984 (_root_.natCast_mem E N)), core_arithmetic_le_lem_90 (up d3) (mvpoly_poly_coeff_ne_zero_lem h_step_hyp_47404 (polynomial_rings_eq_lem_2 ((Nat.lt_succ_iff.1 (mem_range.1 n)).trans
    ((tensor_liouville_le_lem_8 d d).trans (((coreArithmeticDef_1832 g b).matrix_linear_le_lem_32 _ 1).trans (coreArithmeticDef_1832 g b).up))))), by simp [d2, h_step_hyp_20378], fun σ τ e x m => ?_⟩
  simp only [map_mul, map_add, map_natCast] at e
  have e1 : τ δ = σ δ := by_contra fun z => by
    obtain ⟨⟨t, p⟩, t', p'⟩ := And.intro (K.polynomial_rings_iff_lem_290 σ) (K.polynomial_rings_iff_lem_290 τ)
    refine v (mem_image.2 ⟨(t, t'), mem_univ _, ?_⟩)
    rw [← p δ d1, ← p θ h_le_hyp_7984, ← p' δ d1, ← p' θ h_le_hyp_7984, div_eq_iff (sub_ne_zero.2 z)]
    linear_combination e
  have z := (map_ne_zero σ).2 d0
  have p := h_step_hyp_52408 σ τ (add_right_cancel (mul_left_cancel₀ z (e1 ▸ e)))
  have p1 := p _ (add_mem m (matrix_linear_le_lem_2338 x m)) (by rw [star_add, star_star, add_comm])
  have p2 := p _ (mul_mem d1 (sub_mem m (matrix_linear_le_lem_2338 x m))) (by rw [star_mul', star_sub, star_star, d2]; ring)
  simp only [map_mul, map_add, map_sub, e1] at p1 p2
  linear_combination (p1 + mul_left_cancel₀ z p2) / 2
end

theorem core_arithmetic_prop_lem_1806 (h : ArtinGaloisNs3068 F G) (lin : SumStruct4 F) : IsSubmoduleIffPred48 G := fun R E b u => by
  obtain ⟨-, -, -, -, f, d⟩ := gen b u
  replace u : PolynomialRingsNs90 ((coreArithmeticDef_1832 h.1 b).convex_measure_le_lem_54 0) E := u
  refine ⟨f, d.trans ((polynomial_rings_le_lem_12 h.1 R).trans (fin h b 1)), (matrix_linear_eq_lem_7804 h.1 lin b u).imp fun K k => ⟨k.1.trans (fin h b _), fun i => polynomial_rings_le_lem_1476 (k.2.1 i) (fin h b _),
    fun i => polynomial_rings_le_lem_1476 (k.2.2 i) (fin h b _)⟩, fun K w p q => (TensorLiouvilleStruct26 h.1 lin b u K w p q).imp fun x k => ⟨k.1, polynomial_rings_le_lem_1476 k.2.1 (fin h b _), k.2.2⟩,
    fun cm => ⟨fun E' e => PolynomialRingsNs90.up (matrix_linear_iff_lem_120 h.1 lin b u cm E' e) (fin h b _), (deriv_val_exists_of_mvpoly_poly_lem h.1 lin b u cm).imp fun x k => ⟨k.1, polynomial_rings_le_lem_1476 k.2.1 (fin h b _), k.2.2⟩,
      (norm_lt_of_prime_lem h.1 lin b u cm).imp fun x ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, T, core_arithmetic_le_of_matrix_zmod_lem, core_arithmetic_eq_lem_21820⟩ => ⟨linear_recurrence_eq_lem_486, polynomial_rings_le_lem_1476 linear_recurrence_eq_lem_500 (fin h b _), linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, T, core_arithmetic_le_of_matrix_zmod_lem.trans (fin h b _), core_arithmetic_eq_lem_21820⟩⟩⟩

theorem mvpoly_poly_iff_of_prime_lem : IsMatrixCardExistsPred2 := fun R E K ι _ _ b u v => by
  let o := (Fintype.equivFin (ι × Fin K.d)).symm
  refine ⟨of fun p j => if p = (o j).1 then K.a (o j).2 else 0, of fun j p => if p = (o j).1 then K.b (o j).2 else 0,
    ⟨fun p j => ?_, fun j p => ?_, fun t u => Matrix.ext fun p q => (o.sum_comp fun j => K.s t (if p = j.1 then K.a j.2 else 0) *
      K.s u (if q = j.1 then K.b j.2 else 0)).trans ?_, Matrix.ext fun j l => ?_⟩, fun p j => ?_, fun j p => ?_⟩
  · rw [of_apply]; split_ifs; exacts [(K.mem _).1, zero_mem _]
  · rw [of_apply]; split_ifs; exacts [(K.mem _).2, zero_mem _]
  · by_cases d : q = p <;> simp [Fintype.sum_prod_type_right, apply_ite (K.s _), d, K.core_arithmetic_le_lem_1128] <;> split_ifs <;>
      simp_all [one_apply]
  · rw [one_apply, if_congr (o.apply_eq_iff_eq.symm.trans Prod.ext_iff) rfl rfl]
    by_cases d : (o l).1 = (o j).1 <;> simp [Matrix.sum_apply, mul_apply, apply_ite (K.s _), d, K.du, @eq_comm _ (o j).1 (o l).1]
  · rw [of_apply]; split_ifs; exacts [u _, polynomial_rings_le_lem_102 (IsCoreArithmeticEqPred2 b)]
  · rw [of_apply]; split_ifs; exacts [v _, polynomial_rings_le_lem_102 (IsCoreArithmeticEqPred2 b)]
end PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1022
