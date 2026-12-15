import Proofs.CoreArithmetic.SchemesCurvesNs588CoreArithmeticNs2678
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs494
import Proofs.CoreArithmetic.CoreArithmeticNs2402IdealPrimeAbs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs588
open Matrix Filter PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l m m' m'' p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : CoreArithmeticNs1920 n A} {u : Fin m → A}
namespace CoreArithmeticNs2678
variable (o : CoreArithmeticNs2678 p H Λ a)
include o
variable (hp : p.Prime) (h : MatrixLinearNs1610 p I π)
include hp h
variable (finrankDef_12 : TensorLiouvilleNs16 (.span {π}) x x')
include finrankDef_12
variable (t : SchemesCurvesNs588 H a I x x' Y)
include t
end CoreArithmeticNs2678
theorem core_arithmetic_eq_lem_19350 : IsIdealExistsPred38 := fun _ _ H s => (ideal_prime_abs_le_lem s).core_arithmetic_eq_lem_240 fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h finrankDef_12 => by
  have o := matrix_linear_eq_lem_3778 ok
  refine ⟨o.core_arithmetic_exists_lem_932 hp h finrankDef_12, fun Y t => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := o.core_arithmetic_dvd_lem_104 hp h finrankDef_12 t
  have := h.2.2.1
  exact ⟨mvpoly_poly_eq_lem_1986, fun i j => Ideal.mem_span_singleton.2 (polynomial_rings_eq_lem_4406 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).matrix_linear_exists_lem_1506 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) mvpoly_poly_eq_lem_1986 (low (e ▸ polynomial_rings_eq_lem_4406)), fun _ _ => o.core_arithmetic_eq_lem_24610 hp h finrankDef_12 t⟩⟩
theorem core_arithmetic_eq_lem_14766 : IsIdealEqPred := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_eq_hyp_5822 fl _ _ _ _ _ _ h finrankDef_12 t =>
  (matrix_linear_eq_lem_3778 ok).core_arithmetic_eq_lem_21182 hp h finrankDef_12 t (matrix_linear_eq_lem_3778 h_eq_hyp_5822) fl⟩
theorem core_arithmetic_eq_lem_2454 : IsIdealExistsPred2 := fun _ _ H s => (ideal_prime_abs_le_lem s).core_arithmetic_eq_lem_240 fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa mvpoly_poly_le_of_submodule_lem => by
  have o := matrix_linear_eq_lem_3778 ok
  have h := core_arithmetic_eq_of_prime_lem_26 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have finrankDef_12 := fun x : R →+* A => ideal_le_lem_62 (x := x) mvpoly_poly_le_of_submodule_lem ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.core_arithmetic_exists_lem_932 hp h (finrankDef_12 x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := o.core_arithmetic_dvd_lem_104 hp h (finrankDef_12 x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).matrix_linear_exists_lem_1506 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) mvpoly_poly_eq_lem_1986 (low polynomial_rings_eq_lem_4406)
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ok.wn
  refine ⟨⟨_, linear_recurrence_eq_lem_954 c1 (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_486 x), by rw [linear_recurrence_eq_lem_500, Matrix.map_mul, linear_recurrence_eq_lem_474, ← mul_assoc, c2, mul_assoc]⟩, fun d => combinatorics_graph_eq_lem_798
    (o.matrix_linear_eq_of_matrix_lem_1364 h.2.2.2.1 (core_arithmetic_eq_lem_6920 ok) d) (o.core_arithmetic_eq_lem_15564 hp h (finrankDef_12 x) t (d.map_natCast p) (ideal_lt_lem_10 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have log_sum_prod_exists_lem : TensorLiouvilleNs16 _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.core_arithmetic_exists_lem_932 hp h log_sum_prod_exists_lem
  have z' := core_arithmetic_prop_of_ideal_lem_10 φ (matrix_linear_le_lem φ) z
  have t₃ := o.core_arithmetic_eq_lem_24610 hp h log_sum_prod_exists_lem t₂ (finrankDef_12 x') t₁
  rw [ConvexMeasureCellNs6, mul_assoc, ← o.core_arithmetic_eq_lem_21182 hp h z.1 z o (core_arithmetic_eq_lem_6920 ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.core_arithmetic_exists_lem_932 hp h t₃.1).unique t₃ (o.core_arithmetic_eq_lem_24610 hp h (finrankDef_12 x) t z'.1 z')]⟩
theorem core_arithmetic_eq_lem_1206 : IsIdealExistsPred10 := fun _ _ H s => (ideal_prime_abs_le_lem s).core_arithmetic_eq_lem_240 fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.sumDef_80.elim fun e he => (matrix_linear_eq_lem_3778 ok).matrix_linear_prop_lem_1354 hp h G e he x, fun _ => G.matrix_linear_exists_of_ideal_lem_2 h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end PureShimura.SchemesCurvesNs588
