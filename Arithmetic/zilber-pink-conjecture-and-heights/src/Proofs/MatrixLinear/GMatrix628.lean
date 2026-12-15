import Proofs.MatrixLinear.GMatrixLinearEq
import Proofs.MatrixLinear.GMatrixLinearLe
import Proofs.MatrixLinear.GMatrixLinearEqPart5
import Proofs.MatrixLinear.OptimalSubvarietiesEuclideanPlaneR2
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def matrixDef_628 (𝔪 : Lie (g + r)) : Lie ((g + g) + (r + r)) := matrixLinearDef_438 (fun Y => artin_galois_le_lem_2234 false true Y = 0 ∧ artin_galois_le_lem_2234 true false Y = 0 ∧
    artin_galois_le_lem_2234 true true Y ∈ 𝔪) ⟨rfl, rfl, zero_mem _⟩
  (fun a b h k => by
    simp only [matrix_linear_eq_lem_12376, h.1, h.2.1, k.1, k.2.1, add_zero, true_and]; exact add_mem h.2.2 k.2.2)
  (fun c a h => by simp only [matrix_linear_eq_zero_lem_876, h.1, h.2.1, smul_zero, true_and]; exact 𝔪.smul_mem c h.2.2)
  fun a b h k => by
    simp only [matrix_linear_eq_lem_5876, matrix_linear_eq_lem_10842, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and]
    exact matrix_linear_mem_of_submodule_lem_232 h.2.2 k.2.2
theorem matrix_linear_mem_lem_1598 {𝔪 : Lie (g + r)} {Y} (h : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem (matrixDef_628 𝔪)) : artin_galois_le_lem_2234 true true Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔪 :=
  mvpoly_poly_iff_lem_178.2 fun l => (mvpoly_poly_iff_lem_178.1 h l).2.2
def contDef_4 (r : ℕ) (𝔪 : Lie g) : Lie (g + r) := matrixLinearDef_438 (fun A => (∃ c, MatrixLinearSpanNs2 c A) ∧ artin_galois_mem_lem_1100 A ∈ 𝔪) ⟨⟨0, matrix_linear_eq_lem_6800⟩, zero_mem _⟩
  (fun _ _ h k => ⟨add_mem (S := Lie _) (s := matrix_linear_eq_of_matrix_lem_4 g r) h.1 k.1, add_mem h.2 k.2⟩)
  (fun c _ h => ⟨(matrix_linear_eq_of_matrix_lem_4 g r).smul_mem c h.1, 𝔪.smul_mem c h.2⟩)
  fun _ _ ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, a.matrix_linear_le_of_matrix_lem_2 b⟩, by rw [matrix_linear_eq_lem_5698, matrix_linear_eq_lem_13980 a b, matrix_linear_eq_lem_13980 b a]; exact matrix_linear_mem_of_submodule_lem_232 h k⟩
theorem matrix_linear_mem_lem_2760 {𝔪 : Lie g} {Y : AbelianHeightsNs14 (g + r) ℂ} {X : AbelianHeightsNs14 g ℝ} (h : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem (contDef_4 r 𝔪)) (e : artin_galois_mem_lem_1100 Y = matrixMatrixDef_14 X) : X ∈ matrixLinearDef_666 𝔪 :=
  (matrix_linear_iff_of_submodule_matrix_lem (U := 𝔪.toSubmodule)).1 (e ▸ matrix_linear_mem_of_submodule_matrix_lem_38.2 fun l => (mvpoly_poly_iff_lem_178.1 h l).2)
theorem matrix_linear_eq_of_det_lem_90 {G : ℕ} {α : AbelianHeightsNs14 G ℚ} (d : IsUnit α.det) {a b : Lie G} (h : MatrixLinearNs2372.CoreArithmeticNs3204 α a b) : MatrixLinearNs2372.CoreArithmeticNs3204 α⁻¹ b a := fun A => by
  rw [h, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one]
theorem submodule_abs_mem_lem_10 : PolynomialRingsNs2078 (submoduleAbsDef_24 r) := fun S hS => by
  induction hS using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
namespace MatrixLinearNs718
variable (F : MatrixLinearNs718) {T : ArtinGaloisNs1088 (g + r)} {𝔲 : Sub r}
include F
theorem matrix_linear_iff_of_submodule_lem_24 (matrix_linear_eq_lem_3648 : IsSubmoduleAbsIffPred) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (a : Bool → ArtinGaloisNs1088 (g + r)) (N : ℕ), (∀ j, IsSubmoduleMatrixAbsLePred c (a j)) →
    MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) N → ∃ 𝔮, MatrixLinearNs466 𝔮 ((N + 2) ^ e) ∧ OptimalSubvarieties.submoduleDef_14 (a true) ≤ 𝔮 ∧ 𝔮 ≤ combinatorics_graph_mem_lem_360 ⊥ (a true) ∧
      ∀ T : Bool → ArtinGaloisNs1088 (g + r), (∀ j, T j ∈ absDef_574 g r) → OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) (IsIdealAbsExistsPred T) → matrixLinearDef_1292 (T true) ∈ OptimalSubvarieties.core_arithmetic_le_lem (OptimalSubvarieties.submoduleDef_14 (a true)) := by
  obtain ⟨e, matrix_linear_eq_lem_3648⟩ := matrix_linear_eq_lem_3648 (g + g) (r + r) c hc
  refine ⟨e, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.core_arithmetic_eq_lem_19562 fun j => (ha j).1
  have ad := F.matrix_linear_mem_lem_1506 m submodule_mem_lem_300
  obtain ⟨h, _, h1, h2, -⟩ := matrix_linear_eq_lem_3648 _ _ N (((F.val_fld_146 g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have mvpoly_poly_eq_lem_1986 : matrixLinearDef_1292 (IsIdealAbsExistsPred a) ∈ OptimalSubvarieties.core_arithmetic_le_lem (matrixDef_628 (OptimalSubvarieties.submoduleDef_14 (a true))) := mvpoly_poly_iff_lem_178.2 fun l => by
    rw [gb, matrix_linear_eq_lem_3138 _ (map_zero l)]
    exact ⟨matrix_linear_eq_lem_1220 _ _ _, matrix_linear_eq_lem_1220 _ _ _, by rw [matrix_linear_eq_lem_1220, if_pos rfl]; exact mvpoly_poly_iff_lem_178.1 (F.matrix_linear_eq_lem_13516 (ha true).1).2.2 l⟩
  have polynomial_rings_eq_lem_4406 : tensorLiouvilleDef_70 ⊥ (IsIdealAbsExistsPred a) ≤ matrixDef_628 (OptimalSubvarieties.submoduleDef_14 (a true)) := sup_le (F.matrix_linear_le_lem_1848 m mvpoly_poly_eq_lem_1986) (submodule_le_lem_46 _)
  let 𝔮 : Lie (g + r) := matrixLinearDef_438 (fun A => ∃ Y ∈ combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a) ⊓ matrixDef_628 ⊤, artin_galois_le_lem_2234 true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, matrix_linear_mem_of_submodule_lem_232 h k, by rw [matrix_linear_eq_lem_5876, matrix_linear_eq_lem_10842, matrix_linear_eq_lem_10842, h.2.1, k.2.1]; simp⟩)
  have witt_subspace_eq_lem_336 : ∀ Y ∈ combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a), artin_galois_le_lem_2234 true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_iff_lem_1000.1 hY
    obtain ⟨d, y2⟩ := polynomial_rings_ne_zero_lem_164.1 y2
    refine ⟨mvpoly_poly_eq_lem_12 fun j => artin_galois_le_lem_2234 j j Y, ⟨matrix_linear_iff_lem_1000.2 ⟨fun b hb => ?_, polynomial_rings_ne_zero_lem_164.2 ⟨d, matrix_linear_eq_lem_6046 y2.artin_galois_le_lem_2234⟩⟩, matrix_linear_eq_lem_1220 _ _ _, matrix_linear_eq_lem_1220 _ _ _,
      trivial⟩, matrix_linear_eq_lem_1220 _ _ _⟩
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := polynomial_rings_eq_lem_4406 hb
    obtain ⟨linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, -⟩ := polynomial_rings_eq_lem_4406 (core_arithmetic_le_lem_1694 b hb)
    refine (congrArg (· ∈ tensorLiouvilleDef_70 ⊥ (IsIdealAbsExistsPred a)) (matrix_linear_eq_lem_8482 fun s t => ?_)).mpr (core_arithmetic_le_lem_1694 b hb)
    rw [matrix_linear_eq_lem_5876, matrix_linear_lt_lem_386, matrix_linear_lt_lem_326]
    cases s <;> cases t
    · rw [matrix_linear_eq_lem_5876, matrix_linear_eq_lem_10842, matrix_linear_eq_lem_10842, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]; simp
    · rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320]; simp
    · rw [linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_844]; simp
    · rw [matrix_linear_eq_lem_5876, matrix_linear_eq_lem_10842, matrix_linear_eq_lem_10842, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]; simp
  refine ⟨𝔮, ⟨1, matrix_linear_eq_lem_12654, ?_⟩, F.matrix_linear_le_lem_1848 (ha true).1 (mvpoly_poly_iff_lem_178.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have core_arithmetic_le_lem_1694 : Y ∈ Submodule.span ℚ (Set.range fun k => combinatoricsGraphDef_32 (h k)) := matrix_linear_mem_of_submodule_matrix_lem_12 (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact submodule_matrix_mem_lem_40 (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (submodule_le_lem_112 hY.1)))
    refine (Submodule.mem_comap (f := matrixLinearDef_456 true true)).1 (Submodule.span_le.2 ?_ core_arithmetic_le_lem_1694)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨witt_subspace_eq_lem_336 _ (matrix_linear_mem_of_submodule_matrix_lem_12 (K := ℂ) (U := (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), artin_galois_le_lem_2234 true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (core_arithmetic_eq_lem_23376 _).symm⟩
  · have := witt_subspace_eq_lem_336 _ (mvpoly_poly_iff_lem_178.1 ad.2.2 l)
    rwa [gb, matrix_linear_eq_lem_3138 _ (map_zero l), matrix_linear_eq_lem_1220, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := matrix_linear_mem_lem_1598 (submodule_le_lem_38 polynomial_rings_eq_lem_4406 (F.matrix_linear_mem_lem_2450 m submodule_mem_lem_300 (submodule_le_lem_112 hY.1)))
    rw [gb, matrix_linear_eq_lem_5876, matrix_linear_lt_lem_386, matrix_linear_lt_lem_326] at this
    exact F.matrix_linear_mem_lem_1916 (ha true).1 submodule_mem_lem_300 (polynomial_rings_ne_zero_lem_164.2 ((polynomial_rings_ne_zero_lem_164.1 (matrix_linear_iff_lem_1000.1 hY.1).2).imp fun _ h => h.artin_galois_le_lem_2234 true))
      (submodule_le_lem_38 (le_sup_left.trans (F.artin_galois_le_lem_2424 (ha true).1 submodule_mem_lem_300)) this)
  · have := matrix_linear_mem_lem_1598 (F.matrix_linear_prop_of_mvpoly_poly_lem_2 m k mvpoly_poly_eq_lem_1986)
    rwa [(F.core_arithmetic_eq_lem_19562 hT).2, matrix_linear_eq_lem_1220, if_pos rfl] at this
theorem matrix_linear_le_lem_1150 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (h : T ∈ absDef_574 g r) (u : PolynomialRingsNs2078 𝔲) : tensorLiouvilleDef_70 𝔲 T ≤ contDef_4 r (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) :=
  sup_le (F.matrix_linear_le_lem_1848 h (mvpoly_poly_iff_lem_178.2 fun l => ⟨⟨_, (F.matrix_linear_mem_lem_2684 h).artin_galois_le_lem_818 l⟩, by
    change (artin_galois_mem_lem_1100 (matrixLinearDef_1292 T)).map l ∈ _
    rw [F.matrix_linear_eq_lem_10328 h]
    exact matrix_linear_mem_of_submodule_matrix_lem_38.1 ((matrix_linear_iff_of_submodule_matrix_lem (U := (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)).toSubmodule)).2 ((core_arithmetic_le_lem_2090 g).2.2.2.2 _ h.2).1.2.2) l⟩)) fun x hx =>
    ⟨polynomial_rings_ne_zero_lem_164.1 ((F.matrix_linear_eq_lem_9732 h u).2.1 x ((le_sup_right : subsetEqualIndicator g 𝔲 ≤ tensorLiouvilleDef_70 𝔲 T) hx)), by
      obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 x).1 hx
      rw [F.matrix_linear_eq_lem_12902]; exact zero_mem _⟩
theorem matrix_linear_mem_lem_2282 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (h : T ∈ absDef_574 g r) (u : PolynomialRingsNs2078 𝔲) {A} (hA : A ∈ combinatorics_graph_mem_lem_360 𝔲 T) : artin_galois_mem_lem_1100 A ∈ (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)).normalizer := by
  obtain ⟨c, hc⟩ := polynomial_rings_ne_zero_lem_164.1 (matrix_linear_iff_lem_1000.1 hA).2
  refine norm_integral_eq_of_measurable_lem core_arithmetic_le_lem_2090 h.2 (matrix_linear_mem_lem_2760 (submodule_le_lem_38 (F.matrix_linear_le_lem_1150 core_arithmetic_le_lem_2090 h u) (F.matrix_linear_mem_lem_2450 h u (submodule_le_lem_112 hA))) ?_)
  rw [matrix_linear_eq_lem_5698, matrix_linear_eq_lem_13980 hc.coreArithmeticDef_926 (F.matrix_linear_mem_lem_2684 h), matrix_linear_eq_lem_13980 (F.matrix_linear_mem_lem_2684 h) hc.coreArithmeticDef_926, F.matrix_linear_eq_lem_10328 h, matrix_eq_lem_682, matrix_eq_lem_692, matrix_eq_lem_692, matrix_linear_eq_of_matrix_lem_1142]; rfl
theorem matrix_linear_eq_lem_3628 (t : ℚ) (a a' : AbelianHeightsNs14 g ℚ) (v v' : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) (S S' : MatrixLinearNs1734 r ℚ) :
    linearRecurrenceDef 0 a v S + t • linearRecurrenceDef 0 a' v' S' = linearRecurrenceDef 0 (a + t • a') (v + t • v') (S + t • S') := by
  simpa only [mul_zero, add_zero] using ((F.m1 g r).1 ℚ 0 0 t a a' v v' S S').1
theorem core_arithmetic_eq_lem_3184 {c c' : ℚ} {a a' : AbelianHeightsNs14 g ℚ} {v v' : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} {S S' : MatrixLinearNs1734 r ℚ} (h : linearRecurrenceDef c a v S = linearRecurrenceDef c' a' v' S') :
    a = a' ∧ v = v' ∧ S = S' := (((F.m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 h).2
theorem matrix_linear_mem_lem_1798 (h : T ∈ absDef_574 g r) : ∃ w ∈ OptimalSubvarieties.submoduleDef_14 T, MatrixLinearSpanNs2 (-1) w ∧ artin_galois_mem_lem_1100 w = 0 ∧ ∃ v, ∀ (b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) S,
    linearRecurrenceDef 0 0 b S * w - w * linearRecurrenceDef 0 0 b S = linearRecurrenceDef 0 0 b (matrixLinearDef_962 b v + (2 : ℚ) • S) := by
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := F.complex_analytic_eq_of_exp_lem h
  obtain ⟨v, S', -, -, e⟩ := F.matrix_linear_exists_lem_154 abelianHeightsDef_260
  refine ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38, v, fun b S => ?_⟩
  rw [e, complexAnalyticDef_38, F.matrix_linear_eq_lem_6970 _ _ _ _ _ _ tendsto_sum_mem_lem_12 tendsto_sum_mem_lem_12]
  simp
theorem matrix_linear_exists_lem_844 (h : T ∈ absDef_574 g r) {b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} {S} (k : linearRecurrenceDef 0 0 b S ∈ combinatorics_graph_mem_lem_360 𝔲 T) : ∃ S', linearRecurrenceDef 0 0 b S' ∈ tensorLiouvilleDef_70 𝔲 T := by
  obtain ⟨w, polynomial_rings_lt_lem_158, -, -, v, e⟩ := F.matrix_linear_mem_lem_1798 h
  exact ⟨_, e b S ▸ (matrix_linear_iff_lem_1000.1 k).1 w ((le_sup_left : OptimalSubvarieties.submoduleDef_14 T ≤ tensorLiouvilleDef_70 𝔲 T) polynomial_rings_lt_lem_158)⟩
theorem matrix_linear_mem_lem_1604 (h : T ∈ absDef_574 g r) {b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} {S} (k : linearRecurrenceDef 0 0 b S ∈ tensorLiouvilleDef_70 (submoduleAbsDef_24 r) T) :
    linearRecurrenceDef 0 0 b 0 ∈ tensorLiouvilleDef_70 (submoduleAbsDef_24 r) T := by
  obtain ⟨c, hc⟩ := polynomial_rings_ne_zero_lem_164.1 ((F.matrix_linear_eq_lem_9732 h submodule_abs_mem_lem_10).2.1 _ k)
  obtain ⟨v, S', -, s, e⟩ := F.matrix_linear_exists_lem_154 hc
  have := add_mem k (LieSubalgebra.smul_mem _ (-1) ((le_sup_right : subsetEqualIndicator g _ ≤ tensorLiouvilleDef_70 (submoduleAbsDef_24 r) T)
    (((F.m1 g r).2.2.1 _ _).2 ⟨S, Submodule.subset_span ((F.core_arithmetic_eq_lem_3184 e).2.2 ▸ s), rfl⟩)))
  rw [F.matrix_linear_eq_lem_3628] at this
  simpa using this
theorem matrixLinearDef_936 (b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) {c : MatrixLinearNs1734 r ℚ} (hc : c.IsSymm) : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 b c) ∧ IsUnit (combinatorics_graph_eq_lem_20 1 b c).det ∧
    (∀ a v S, PolynomialRingsNs660 a → combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef 0 a v S * (combinatorics_graph_eq_lem_20 1 b c)⁻¹ =
      linearRecurrenceDef 0 a (v - a * b) (S + matrixLinearDef_962 b v - (2 : ℚ)⁻¹ • matrixLinearDef_962 b (a * b))) ∧
    ∀ T ∈ absDef_574 g r, artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c)⁻¹ T ∈ absDef_574 g r ∧ artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c) (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c)⁻¹ T) = T ∧
      tau_2 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c)⁻¹ T) = tau_2 T ∧ polynomial_rings_eq_lem_2610 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c)⁻¹ T) = polynomial_rings_eq_lem_2610 T - submoduleMatrixMatrixDef_2 b := by
  obtain ⟨a1, -, a3⟩ := (F.log_sum_prod_exists_lem g r).1 ℚ
  have p : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 b c) := (a1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have d := SymplecticGroup.symplectic_det p.1
  refine ⟨p, d, fun a v S h => ?_, fun T h => ?_⟩
  · rw [(a3 1 (one_mem _) b c).2.2 0 a v S h, mul_assoc, mul_nonsing_inv _ d]; simp
  · obtain ⟨m, -, k⟩ := (F.val_fld_1812 g r T h).2.2.2 _ (F.val_fld_2816 g r _ p).1
    have e := k _ p
    rw [mul_nonsing_inv _ d, ((F.sqrtNormIntegralDef _).2.2.1 T).1] at e
    refine ⟨m, e.symm, ?_⟩
    generalize artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c)⁻¹ T = T' at m e
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (F.abelian_heights_eq_lem_2914 g r).1 T' m
    have e2 := ((F.abelian_heights_eq_lem_2914 g r).2.1 _ m.2 (polynomial_rings_eq_lem_2610 T') _ polynomial_rings_eq_lem_4406).2.2.2.2 1 (one_mem _) b c hc
    rw [show toR (1 : AbelianHeightsNs14 g ℚ) = 1 from matrix_eq_lem_2794, Matrix.one_mul, ((F.sqrtNormIntegralDef _).2.2.1 _).1] at e2
    have matrix_linear_eq_lem_9940 := (F.abelian_heights_eq_lem_2914 g r).2.1 _ m.2 (polynomial_rings_eq_lem_2610 T' + submoduleMatrixMatrixDef_2 b) (matrixLinearDef_1370 T' + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (polynomial_rings_eq_lem_2610 T')))
      (polynomial_rings_eq_lem_4406.add (((hc.map _).add (((F.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)).map _))
    rw [e, ← congrArg (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c)) mvpoly_poly_eq_lem_1986]
    exact ⟨((congrArg tau_2 e2).trans matrix_linear_eq_lem_9940.2.1).symm, eq_sub_of_add_eq ((congrArg polynomial_rings_eq_lem_2610 e2).trans matrix_linear_eq_lem_9940.2.2.1).symm⟩
end MatrixLinearNs718
theorem matrix_linear_prop_of_abs_lem_10 {m n k : Type} [Fintype n] {U : Submodule ℚ (Matrix n k ℚ)} {ε : Matrix m n ℚ} {e : Matrix m n ℤ}
    {q N K N' : ℕ} (hq : 0 < q) (he : e.map (Int.cast : ℤ → ℚ) = (q : ℚ) • ε) (b : AbelianHeightsNs314 K e) (h : MatrixLinearNs1724 U N)
    (le : Fintype.card n * (K * N) ≤ N') : MatrixLinearNs1724 (U.map (matrixLinearDef_444 ε)) N' := by
  rintro _ ⟨A, hA, rfl⟩
  refine (Submodule.mem_comap (f := matrixLinearDef_444 ε)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, hB, rfl⟩
  refine Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hq.ne')).1 (Submodule.subset_span
    ⟨Submodule.smul_mem _ _ (Submodule.mem_map_of_mem a), e * B, val_abs_le_lem_4.1 (artin_galois_le_lem_50 (norm_le_lem_362 b (val_abs_le_lem_4.2 hB)) (by exact_mod_cast le)), ?_⟩))
  rw [show (e * B).map (Int.cast : ℤ → ℚ) = _ from Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact (congrArg (· * _) he).trans (Matrix.smul_mul _ _ _)

end OptimalSubvarieties.MatrixLinearNs1842.G
