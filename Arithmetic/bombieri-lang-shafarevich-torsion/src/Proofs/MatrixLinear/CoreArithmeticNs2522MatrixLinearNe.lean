import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112
import Proofs.CoreArithmetic.CoreArithmeticNs2522CombinatoricsGraph1286
import Proofs.PolynomialRings.CoreArithmeticNs2522MvpolyPolyEqPart4
import Proofs.MatrixLinear.CoreArithmeticNs2522CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticSum
import Proofs.CoreArithmetic.KCoreArithmeticEqPart3

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix SchemesCurvesGaloisNs4 MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : AlgebraicNumbers →+* ℂ}

def IsMatrixLinearNeZeroPred10 (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ V (Fin g) := .mk' polynomial_rings_ne_zero_of_matrix_abs_lem matrix_linear_lt_lem_124

noncomputable def matrixLinearDef_746 (h : MatrixLinearNs1282 Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : CombinatoricsGraphNs30 g k (V (Fin g) ⧸ L.map (IsMatrixLinearNeZeroPred10 g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  absDef_314 := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (IsMatrixLinearNeZeroPred10 g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨CoreArithmeticNs1748 Ω, h.artin_galois_prop_lem_1672, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.complex_analytic_eq_lem_544 _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem AbelianHeightsNs520.matrix_linear_eq_zero_lem_1550 {F : V (Fin g) → ℂ} (hF : AbelianHeightsNs520 N Ω r F) (h : MatrixLinearNs1282 Ω) (hN : Even N) (M₀ : M ≠ 0)
    (hM : N * r ∣ M) (z : ∀ l : MatrixLinearNs1568 (Fin g) (N * M), F (core_arithmetic_eq_lem_118 M (up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.polynomial_rings_exists_of_mvpoly_poly_lem_20 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨s, hs⟩ := zmodZmodDef (m := N * M) l
  obtain ⟨q, hq⟩ := hs 0
  rw [show up (0 : MatrixLinearNs1568 (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have e : core_arithmetic_eq_lem_118 M l = core_arithmetic_eq_lem_118 M (up s) + (N : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem q := by
    rw [hq, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018]
    push_cast
    match_scalars <;> field_simp
  exact mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (e ▸ hl) ((congrFun (hF.period q) _).trans (z s))

theorem matrix_linear_prop_lem_1432 (h : MatrixLinearNs1282 Ω) (inf_place_fld_8 : κ ≠ 0) (alg : ∀ b, IsAlgebraic ℚ (matrixMatrixDef_44 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : MatrixLinearNs1568 (Fin g) N) : IsAlgebraic ℚ (core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := abelian_heights_exists_of_matrix_lem h M₀ hM l b
  rw [q, mul_div_assoc, ← matrix_exists_lem_124]
  refine IsAlgebraic.mul (by simpa using matrix_linear_eq_lem_9814 (n * (1 / M ^ (2 : ℕ))))
    (core_arithmetic_prop_of_sum_lem_98 (α := MatrixLinearNs1568 (Fin g) 2) (y := fun s => matrixMatrixDef_44 M Ω s / κ) (fun s => ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := sum_exists_lem_96 h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (matrixSumMatrixDef_10 Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (torus_fourier_ne_zero_lem_4 _)).2 (sum_eq_lem_86 h (t d)), mul_div_assoc]
    exact (matrix_linear_eq_lem_9814 _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (matrixMatrixDef_44 M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace CombinatoricsGraphNs30
variable {C : Type} [AddCommGroup C] {X : CombinatoricsGraphNs30 g k C ⊥}

theorem CoreArithmeticNs218.matrix_linear_eq_lem_2868 {F : V (Fin g) → ℂ} (h : X.CoreArithmeticNs218 F) (σ) : X.MatrixLinearNs944 σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := core_arithmetic_eq_lem_5014 e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.core_arithmetic_eq_lem_7818 (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [core_arithmetic_ne_zero_lem_90] at hz
  rw [core_arithmetic_eq_lem_3676, core_arithmetic_ne_zero_lem_90]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem matrix_linear_prop_of_submodule_abs_lem_6 (inf_place_fld_8 : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (matrixMatrixDef_44 8 X.Ω b / κ)) {w : MatrixLinearNs1568 (Fin g) (16 * k * M) → MatrixLinearNs1568 (Fin g) (16 * k) → AlgebraicNumbers}
    (hw : ∀ l b, core_arithmetic_nonempty_lem (16 * k) X.Ω (core_arithmetic_eq_lem_118 M (up l)) b = κ * e (w l b)) {v : Fin m → _ → AlgebraicNumbers}
    (span : Submodule.span AlgebraicNumbers (Set.range v) =
      Submodule.span AlgebraicNumbers ((fun b l => w l b) '' {b | TorusFourierNs6 X.map.ker ((16 : ℝ) • IsConvexMeasureExistsPred2 b)})) :
    ∃ ψ : Fin m → V (Fin g) → ℂ, X.SchemesCurvesNs554 ψ ∧ (∀ i l, ψ i (core_arithmetic_eq_lem_118 M (up l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.CoreArithmeticNs218 F) (h' : X.CoreArithmeticNs218 G) : X.CoreArithmeticNs218 (F + G) := ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.CoreArithmeticNs218 0 := by simpa using (core_arithmetic_eq_lem_20076 (X := X)).smul 0
  have value {b} (hb : TorusFourierNs6 X.map.ker ((16 : ℝ) • IsConvexMeasureExistsPred2 b)) (x) : X.matrix_linear_prop_lem_16 b x = core_arithmetic_nonempty_lem (16 * k) X.Ω x b := by
    rw [matrix_linear_prop_lem_16, ite_eq_left hb, witt_subspace_ne_zero_lem_248 X.absDef_314]
  have lift : ∀ u ∈ Submodule.span AlgebraicNumbers (Set.range v), ∃ F, X.CoreArithmeticNs218 F ∧ (∀ l, F (core_arithmetic_eq_lem_118 M (up l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (core_arithmetic_eq_lem_11064 b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ inf_place_fld_8]
      · obtain ⟨l, hl⟩ := X.integral _ (core_arithmetic_eq_zero_lem_350 hx (dvd_mul_left n M))
        obtain rfl : x = core_arithmetic_eq_lem_118 (M * n) l := by
          rw [core_arithmetic_eq_lem_118, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact matrix_linear_prop_lem_1432 X.absDef_314 inf_place_fld_8 alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).matrix_linear_eq_lem_2868 σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : TorusFourierNs6 X.map.ker ((16 : ℝ) • IsConvexMeasureExistsPred2 b)
  swap
  · rw [matrix_linear_prop_lem_16, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicNumbers).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (core_arithmetic_eq_lem_11064 b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ => add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).matrix_linear_iff_lem_10.matrix_linear_eq_zero_lem_1550 X.absDef_314 (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum, mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem IsModel.sum_prod_iff_of_submodule_lem {ψ : Fin m → V (Fin g) → ℂ} {f Λ} (h : X.IsModel ψ f Λ) (s : X.SchemesCurvesNs554 ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * wittSubspaceDef_174 g (16 * k) ∣ M) {v : Fin m → MatrixLinearNs1568 (Fin g) (16 * k * M) → AlgebraicNumbers}
    (val : ∀ i l, ψ i (core_arithmetic_eq_lem_118 M (up l)) = e (v i l)) {S : Set ((Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → AlgebraicNumbers)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span AlgebraicNumbers S) {y : Fin m → ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (wittSubspaceDef_174 g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := AbelianHeightsNs520.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).matrix_linear_iff_lem_10) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.matrix_linear_eq_zero_lem_1550 X.absDef_314 (Even.mul_right (by decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.sum_exists_lem_64 s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := MatrixLinearNs122.sum_prod_eq_of_mvpoly_poly_lem_2 _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize wittSubspaceDef_174 g (16 * k) = d at *
    refine ne ((CoreArithmeticNs1650.K.MatrixLinearNs1934.sum_eq_zero_lem_2 e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j, v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end CombinatoricsGraphNs30

end CoreArithmeticNs2522
