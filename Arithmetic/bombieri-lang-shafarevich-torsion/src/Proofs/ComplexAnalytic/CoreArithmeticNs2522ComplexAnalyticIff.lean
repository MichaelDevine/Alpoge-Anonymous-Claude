import Proofs.CoreArithmetic.CoreArithmeticUnitPart24
import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureEq
import Proofs.PolynomialRings.CoreArithmeticNs2522DerivEqMvpoly
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs2230

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

variable {L : Type} [Field L]

private theorem complex_analytic_iff_of_mvpoly_poly_lem_12 {i : L →+* ℂ} {P : MvPolynomial (CoreArithmeticNs3768 g M) L} :
    P ∈ mvpolyPolyIdealDef_176 L i Ω M ↔ ∀ z, eval (matrixDef_362 M Ω z) (map i P) = 0 := by
  rw [mvpolyPolyIdealDef_176, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  rw [eval_map]
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

theorem mvpoly_poly_ideal_eq_lem_112 (i : L →+* ℂ) (h : Siegel Ω) : (mvpolyPolyIdealDef_176 L i Ω M).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun e => by simpa using complex_analytic_iff_of_mvpoly_poly_lem_12.1 e 0, fun {P Q} e => ?_⟩
  have d (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) : Differentiable ℂ fun z => eval (matrixDef_362 M Ω z) P :=
    fun z => (AnalyticOnNhd.eval_mvPolynomial P _ trivial).differentiableAt.comp z
      (differentiable_pi.2 (diff_eq_lem_16 h) z)
  simp only [complex_analytic_iff_of_mvpoly_poly_lem_12, map_mul, mul_eq_zero] at e ⊢
  by_contra o
  rw [not_or] at o
  have n := MeasureTheory.measure_union_null (abs_eq_zero_of_diff_lem_4 (d (map i P)) fun k => o.1 (congrFun k))
    (abs_eq_zero_of_diff_lem_4 (d (map i Q)) fun k => o.2 (congrFun k))
  exact isOpen_univ.measure_ne_zero _ Set.univ_nonempty (MeasureTheory.measure_mono_null (fun z _ => e z) n)

theorem complex_analytic_exists_lem_100 (i : L →+* ℂ) (h : Siegel Ω) (c : CoreArithmeticNs3768 g M) : X c ∉ mvpolyPolyIdealDef_176 L i Ω M := by
  exact fun e => convex_measure_ne_zero_lem_208 h c (funext fun z => by simpa using complex_analytic_iff_of_mvpoly_poly_lem_12.1 e z)

private theorem complex_analytic_exists_lem_38 (z : WittSubspaceNs800 g (M * k) L) (hM : M ≠ 0) (hk : k ≠ 0) (b : MatrixLinearNs1568 (Fin g) M) :
    ∃ φ, z.i φ = coreArithmeticDef_2526 b := by
  obtain ⟨ζ, e⟩ := z.root
  refine ⟨ζ ^ (k ^ 2 * ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)), ?_⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have k₀ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [map_pow, e, ← zpow_natCast, ← matrix_exists_lem_124, coreArithmeticDef_2526]
  congr 1
  simp only [dotProduct, artinGaloisDef_132, IsConvexMeasureExistsPred2]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem complex_analytic_eq_of_mvpoly_poly_lem_52 (h : MatrixLinearNs1282 Ω) (h₂ : Even M) {Q : MvPolynomial (MatrixLinearNs1568 (Fin g) M) ℂ}
    (hQ : Q.IsHomogeneous k) : AbelianHeightsNs520 M Ω k fun a => eval (fun b => coreArithmeticDef_2526 b * core_arithmetic_nonempty_lem M Ω a b) Q :=
  AbelianHeightsNs520.eval (w := 1) (fun b => (AbelianHeightsNs520.const (coreArithmeticDef_2526 b)).mul (witt_subspace_eq_lem_2652 h h₂ b)) hQ

private theorem sum_ne_zero_lem_12 (i : L →+* ℂ) {α β : Type} [Fintype α] {v : α → β → L} {w : α → ℂ} {a : α}
    (w₀ : w a ≠ 0) (hw : ∀ l, ∑ a, w a * i (v a l) = 0) : ∃ c : α → L, c a ≠ 0 ∧ ∀ l, ∑ a, c a * v a l = 0 := by
  let := i.toAlgebra
  obtain ⟨f, hf⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff L (w a)).1 w₀)
  refine ⟨fun a => f (w a), hf, fun l => ?_⟩
  rw [← map_zero f, ← hw l, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, mul_comm (w a), ← smul_eq_mul, ← map_smul]
  rfl

theorem sum_ne_zero_of_mvpoly_poly_lem_2 [NumberField L] (z : WittSubspaceNs800 g (M * k) L) (hM : M ≠ 0) (h₂ : Even M) (hk : k ≠ 0)
    {α : Type} [Fintype α] {G : α → MvPolynomial (CoreArithmeticNs3768 g M) L} (hG : ∀ a, (G a).IsHomogeneous k)
    (hc : (k * M ^ 2) ^ g < Fintype.card α) : ∃ c : α → L, c ≠ 0 ∧ ∑ a, c a • G a ∈ mvpolyPolyIdealDef_176 L z.i z.Ω M := by
  choose φ hφ using complex_analytic_exists_lem_38 z hM hk
  choose x hx _ using abelian_heights_eq_lem_2260 g M (M * k) L z (mul_ne_zero hM hk) (dvd_mul_right M k)
  choose κ inf_place_fld_8 hx using hx
  have value (l) {P : MvPolynomial (CoreArithmeticNs3768 g M) L} (hP : P.IsHomogeneous k) :
      eval (fun b => coreArithmeticDef_2526 b * core_arithmetic_nonempty_lem M z.Ω (core_arithmetic_eq_lem_118 (M * k) l) b) (map z.i P) =
        κ l ^ k * z.i (eval (φ * x l) P) := by
    rw [map_eval, ← mvpoly_poly_eq_lem_864 (hP.map z.i), hx l]
    congr 2
    funext b
    simp only [Pi.smul_apply, Function.comp_apply, Pi.mul_apply, map_mul, hφ, smul_eq_mul]
    ring
  obtain ⟨w, hw, a, w₀⟩ := Fintype.not_linearIndependent_iff.1 fun li => hc.not_ge (by
    simpa using AbelianHeightsNs520.card_le_of_matrix_lem_2 z.absDef_314 h₂ hM hk (fun a => complex_analytic_eq_of_mvpoly_poly_lem_52 z.absDef_314 h₂ ((hG a).map z.i)) li)
  obtain ⟨c, c₀, e⟩ := sum_ne_zero_lem_12 z.i (v := fun a l => eval (φ * x l) (G a)) w₀ fun l =>
    mul_left_cancel₀ (pow_ne_zero k (inf_place_fld_8 l)) (by
      simpa only [value l (hG _), Finset.mul_sum, mul_left_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero] using congrFun hw (core_arithmetic_eq_lem_118 (M * k) l))
  have hP : (∑ a, c a • G a).IsHomogeneous k := (homogeneousSubmodule _ L k).sum_mem fun a _ =>
    (homogeneousSubmodule _ L k).smul_mem _ (hG a)
  refine ⟨c, fun o => c₀ (congrFun o a), complex_analytic_iff_of_mvpoly_poly_lem_12.2 fun w => ?_⟩
  have zero : (fun a => eval (fun b => coreArithmeticDef_2526 b * core_arithmetic_nonempty_lem M z.Ω a b) (map z.i (∑ a, c a • G a))) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (complex_analytic_eq_of_mvpoly_poly_lem_52 z.absDef_314 h₂ (hP.map z.i)).polynomial_rings_exists_of_mvpoly_poly_lem_20 z.absDef_314 h₂
      (mul_ne_zero hM hk) dvd_rfl o
    refine hl ?_
    rw [value l hP, show eval (φ * x l) (∑ a, c a • G a) = 0 by simpa [smul_eval] using e l, map_zero,
      mul_zero]
  obtain ⟨P, hper⟩ := z.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨t, rfl⟩ := P.surjective w
  obtain ⟨d, -, hd⟩ := convex_measure_eq_lem_4886 (M := M) z.absDef_314 t
  rw [hper, show matrixDef_362 M z.Ω (convex_measure_exists_lem_240 z.Ω t) = d • fun b => coreArithmeticDef_2526 b * core_arithmetic_nonempty_lem M z.Ω t b from
    funext fun b => (hd b).trans (mul_assoc ..), mvpoly_poly_eq_lem_864 (hP.map z.i), congrFun zero t,
    Pi.zero_apply, mul_zero]

end CoreArithmeticNs2522
