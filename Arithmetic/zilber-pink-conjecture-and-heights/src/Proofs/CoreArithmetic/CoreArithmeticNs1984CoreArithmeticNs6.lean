import Proofs.CoreArithmetic.CoreArithmeticNs1984DetCoprimeEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs1984
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280 IsLocalRing
open Ideal (mem_span_singleton)
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {k : ℕ} {J J' : CoreArithmeticNs2996 e k} {z : J.U.S →+* e.W}
  {z' : J'.U.S →+* e.W} {α β : CoreArithmeticNs1920 D.n ℚ} {E E₀ : ArtinGaloisNs1316 e} {g g' s ε : ArtinGaloisNs1350 e} {𝔥 : PolynomialRingsNs2228}
def CoreArithmeticNs6 (J : CoreArithmeticNs2996 e k) (z : J.U.S →+* e.W) (ε : ArtinGaloisNs1350 e) : Prop := MatrixLinearNs34 e.H.L ε ∧ CoreArithmeticNs3732 e.H e.μ ε ∧ ∃ G,
  CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 J.a J.φ) e.artinGaloisDef_1360 (z.comp J.I.x) G ∧ ConvexMeasureCellNs6 e.artinGaloisDef_1360 G (coeffDef_30 p e.H e.μ e.W) ε ∧ ConvexMeasureCellNs6 e.artinGaloisDef_1360 G (J.I.c.G.map z) (J.I.e.map z)
theorem core_arithmetic_eq_lem_10286 {T} (h : CoreArithmeticNs3762.CoreArithmeticNs3258 D e.r 3 T α) : CoreArithmeticNs170 D p α := let ⟨j, h⟩ := h.1
  ⟨_, (((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.tac_step_26.2.2.1)).symm).pow_left j, h⟩

namespace WittSubspaceNs754
variable (κ : WittSubspaceNs754 e 𝔥)
include κ
theorem IsMatrixMatrixExistsPred12 (J : CoreArithmeticNs2996 e k) : ∃ (V : mvpolyPolySuppDef_14 e) (I : matrixLinearDef_1556 J.a V J.φ k), ∃ π, IsMatrixInjIffPred I π J.I.x ∧ CoreArithmeticNs1070 J.a V I.x := by
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨G, b, c⟩ := J.I.fr.2.2.2
  obtain ⟨V, I, π, t⟩ := ((n _ J.matrixDef_390 _ J.ha).2.2 _ _ J.nb).2.2 J.φ k J.mvpoly_poly_le_of_submodule_lem (polynomial_rings_eq_lem_2004 κ.convexMeasureDef_8.1 J.U.pad κ.core_arithmetic_eq_lem_192 (κ.IsAnalyticLtPred J) b
    (schemes_curves_eq_of_abs_lem_8 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) J.U.pad.1 ((κ.ex J.U.pad J.I.ok.1.pad.2 (κ.IsAnalyticLtPred J) _).2 G b)
      (schemes_curves_exists_lem_158 J.I.fr.1.1.1 J.I.fr.2.1 (polynomial_rings_eq_lem_2450 J.I.ok.2.2) c)))
  exact ⟨V, I, π, t, fun i => (I.coreArithmeticDef_1672 i).1, fun v j => by
    rw [t.hm.2.1]; exact J.nb.2 (v.comp π) ((t.hm.1.combinatoricsGraphDef_306 v).trans j)⟩
variable (r : ArtinGaloisNs2632 e E₀)
include r
theorem IsMvpolyPolyCoeffNeZeroPred (b : CoreArithmeticNs170 D p β) (on : J.ArtinGaloisNs2186 z (mvpoly_poly_eq_lem_4 β D.y₀) E) : ∃ ε, mvpolyPolyDef_574 e ε * E * coeff_deg_sum_mem_lem β = E₀ ∧ CoreArithmeticNs6 J z ε := by
  obtain ⟨x, ε, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := r.2 _ J.matrixDef_390 _ J.ha β _ E b on
  obtain rfl : z.comp J.I.x = x := RingHom.ext fun f => inj_eq_lem_368 e.toLoc (DFunLike.congr_fun e1 f)
  obtain ⟨G, f⟩ := (κ.ex κ.convexMeasureDef_8.2.1 κ.mvpoly_poly_le_of_submodule_lem (κ.IsAnalyticLtPred J) (z.comp J.I.x)).1
  have c := matrix_linear_eq_lem_8308 G ⟨_, J.mvpoly_poly_le_of_submodule_lem, f⟩
  exact ⟨ε, matrix_linear_eq_lem_662, e2, matrix_linear_eq_lem_9940, G, f, c, κ.polynomialRingsDef_124 κ.convexMeasureDef_8.2.1 κ.mvpoly_poly_le_of_submodule_lem f e2.1 matrix_linear_eq_lem_9940 polynomial_rings_eq_lem_4678 c⟩
theorem IsCoreArithmeticEqPred2 (b : CoreArithmeticNs170 D p β) (on : J.ArtinGaloisNs2186 z (mvpoly_poly_eq_lem_4 β D.y₀) E) (u : mvpolyPolyDef_574 e ε * E * coeff_deg_sum_mem_lem β = E₀) : CoreArithmeticNs6 J z ε := by
  obtain ⟨ε', v, t⟩ := κ.IsMvpolyPolyCoeffNeZeroPred r b on
  obtain ⟨d, -, b⟩ := b
  have := congrArg (fun x : ArtinGaloisNs1316 e => x * coeff_deg_sum_mem_lem β⁻¹) (v.trans u.symm)
  simp only [Matrix.mul_assoc, matrix_linear_eq_lem_3484 b, Matrix.mul_one] at this
  exact matrix_mem_lem_186 (matrix_linear_mem_lem_1272 on this) ▸ t
theorem mvpoly_poly_eq_lem_1896 (o : z ∈ IsAbsExistsPred258 J.I E₀ g) (o' : z' ∈ IsAbsExistsPred258 J'.I E₀ g') : ArtinGaloisNs1516 J.U (IsAbsExistsPred258 J.I E₀ (g * s)) z → ArtinGaloisNs1516 J'.U (IsAbsExistsPred258 J'.I E₀ (g' * s)) z' := by
  obtain ⟨s1, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨s2, β', E', ε', b', val_fld_6358, u', c'⟩ := o'
  have i := core_arithmetic_le_lem_1128 (κ.IsCoreArithmeticEqPred2 r b on u).1.1
  have i' := core_arithmetic_le_lem_1128 (κ.IsCoreArithmeticEqPred2 r b' val_fld_6358 u').1.1
  obtain ⟨d, -, hb⟩ := id b
  refine κ.trans (c := ε'⁻¹ * ε) (h := g' * ε * (J.I.e.map z)⁻¹) (E' := E') s1 s2 (core_arithmetic_mem_lem_1090 b' (core_arithmetic_eq_lem_3408 b)) on (by
    rwa [← core_arithmetic_eq_lem_9512, mul_assoc, core_arithmetic_eq_lem_21856 hb, mul_one]) ?_ (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_4968 _ c') (polynomial_rings_eq_lem_4762 ?_))
    (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_4762 ?_) (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_6806 (g' * ε * (J.I.e.map z)⁻¹) (polynomial_rings_eq_lem_4968 (ε⁻¹ * s) (polynomial_rings_eq_lem_6320 c))) (polynomial_rings_eq_lem_4762 ?_)))
  · rw [← Matrix.one_mul E', ← matrix_eq_lem_820, ← nonsing_inv_mul _ i', matrix_eq_lem_114, matrix_eq_lem_114, matrix_eq_lem_2252, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ * E'), u', ← u]
    simp only [Matrix.mul_assoc, matrix_linear_eq_lem_3484 hb, Matrix.mul_one]
  · rw [mul_assoc g', mul_nonsing_inv_cancel_left _ _ i', nonsing_inv_mul_cancel_right _ _ (J.subsetEqualIndicator z)]
  · rw [mul_assoc g, mul_nonsing_inv_cancel_left _ _ i]
  rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (J.subsetEqualIndicator z), mul_assoc, mul_nonsing_inv_cancel_left _ _ i]
theorem abelian_heights_le_lem_94 (J : CoreArithmeticNs2996 e k) : J.U.CoreArithmeticNs3878 {z | ∃ α E, CoreArithmeticNs3762.CoreArithmeticNs3258 D e.r 3 ⊤ α ∧ J.ArtinGaloisNs2186 z (mvpoly_poly_eq_lem_4 α D.y₀) E} := fun f v =>
  (𝔥.sum_eq_lem_1098 p _ _ J.U κ.convexMeasureDef_8).2.2.2.1 f fun z s _ => by_contra fun a => by
    obtain ⟨_, n⟩ := κ.nb
    obtain ⟨-, -, P, -, -, -, sj, -⟩ := 𝔥.coeff_nat_deg_sum_iff_lem.2 p e.toLoc
    obtain ⟨y, E, on⟩ := J.nb.2 (e.ι.comp z) (congrArg e.ι.comp s)
    obtain ⟨α, E', w, al, j, val_fld_6358, u⟩ := ((n _ J.matrixDef_390 _ J.ha).2.2 _ _ J.nb).2.1 ⊤ (.inl rfl) z s y ⟨matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 on), L.matrix_linear_mem_lem_2534⟩ E f on
      (schemes_curves_eq_lem_502 κ.convexMeasureDef_8.2.1 κ.convexMeasureDef_8.2.2.1 a)
    obtain ⟨x, -, h, -⟩ := r.2 _ J.matrixDef_390 _ J.ha α _ E' (core_arithmetic_eq_lem_10286 al) val_fld_6358
    obtain ⟨z₁, s₁, rfl⟩ := polynomial_rings_exists_of_ideal_lem_2 𝔥.el 𝔥.eps P κ.convexMeasureDef_8 𝔥.sum_eq_lem_1098 (fun x => (sj x).imp fun a h u => by
      obtain ⟨t, q⟩ := IsUnit.exists_right_inv u
      refine (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.matrixDetDef_36 _).1 t.2)).ne ?_
      rw [← map_mul, ← map_one e.v.ν]
      exact congrArg (fun t : e.w.V => e.v.ν t.1) q) j fun i => (congrArg w (J.nb.1 i)).symm.trans (DFunLike.congr_fun h _)
    exact pm P (mem_span_singleton.2 (schemes_curves_dvd_lem_12 e.ι (v z₁ s₁ ⟨α, E', al, val_fld_6358⟩))) u
theorem self (o : z ∈ IsAbsExistsPred258 J.I E₀ g) : ArtinGaloisNs1516 J.U (IsAbsExistsPred258 J.I E₀ g) z := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ κ.convexMeasureDef_8.1.ne_zero⟩
  obtain ⟨x, L⟩ := fin κ.convexMeasureDef_8 𝔥.sum_eq_lem_1098 (𝒪 := fun x : CoreArithmeticNs1920 _ (ZMod (p ^ k)) => IsAbsExistsPred258 J.I E₀ (matrixMatrixDef_208 _ x)) ((κ.abelian_heights_le_lem_94 r J).mono fun z s ⟨α, E, al, on⟩ =>
    let ⟨ε, u, a, f, _, b, c, _⟩ := κ.IsMvpolyPolyCoeffNeZeroPred r (core_arithmetic_eq_lem_10286 al) on
    (κ.polynomial_rings_eq_lem_3886 κ.convexMeasureDef_8.2.1 κ.mvpoly_poly_le_of_submodule_lem b a.1 f polynomial_rings_eq_lem_4678 c κ.convexMeasureDef_8.2.2.1.isPrime).imp fun _ h => ⟨s, α, E, ε, core_arithmetic_eq_lem_10286 al, on, u, h⟩) z
  obtain ⟨y, -, o', L'⟩ := (L.core_arithmetic_eq_lem_154 κ.convexMeasureDef_8).exp_le_of_measurable_lem L
  simpa only [mul_one] using κ.mvpoly_poly_eq_lem_1896 r (s := 1) o' o (by rwa [mul_one])
theorem IsSumLtPred (c : ConvexMeasureGenNs J.U (IsAbsExistsPred258 J.I E₀ g) z) : ArtinGaloisNs1516 J.U (IsAbsExistsPred258 J.I E₀ g) z := c.IsSumLtPred κ.convexMeasureDef_8 𝔥.sum_eq_lem_1098 fun _ _ => κ.self r
theorem absDef_436 (m : g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360) (o : z ∈ IsAbsExistsPred258 J.I E₀ g') : ∃ (J₁ : CoreArithmeticNs2996 e k) (y : _), y ∈ IsAbsExistsPred258 J₁.I E₀ (g * g') := by
  obtain ⟨s, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨-, -, G, f, -, d⟩ := κ.IsCoreArithmeticEqPred2 r b on u
  obtain ⟨V, I, π, t, n⟩ := κ.IsMatrixMatrixExistsPred12 J
  have a := core_arithmetic_mem_lem_352 κ.tac_step_4 m
  obtain ⟨y, ⟨rfl, h⟩, -⟩ := t.un _ _ z G _ _ κ.convexMeasureDef_8.2.1 κ.mvpoly_poly_le_of_submodule_lem f (matrix_linear_mem_lem_180 (prime_eq_lem_78 κ.tac_step_4 m) (matrix_linear_le_lem_780 J.I.fr.1 z)) (matrix_linear_le_lem_816 (polynomial_rings_eq_lem_2178 a) (IsCoreArithmeticEqPred1214 J.I.fr.2.1 z))
    (abs_le_lem_998 a (matrix_eq_lem_1314 z J.I.ok.2.2)) (matrix_eq_lem_252 d (by rw [ConvexMeasureCellNs6, m.2, nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 a)]))
  exact ⟨⟨_, J.matrixDef_390, _, J.ha, V, _, I, J.mvpoly_poly_le_of_submodule_lem, n⟩, y, (t.hm.1.combinatoricsGraphDef_306 y).symm.trans s, β, E, ε, b, by rw [t.hm.2.1]; exact on, u,
    polynomial_rings_eq_lem_6474 h (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_6806 g c) (polynomial_rings_eq_lem_4762 (mul_assoc _ _ _).symm))⟩
theorem sum_eq_lem_20 (m : g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360) (m' : g' ∈ CoreArithmeticNs1650 e k E₀) (o : z ∈ IsAbsExistsPred258 J.I E₀ (g * g')) : ConvexMeasureGenNs J.U (IsAbsExistsPred258 J.I E₀ g) z := by
  obtain ⟨J₁, y, q⟩ := κ.absDef_436 r (core_arithmetic_mem_lem_1032 κ.tac_step_4 m) o
  have i := det_eq_of_matrix_lem_126 (core_arithmetic_mem_lem_352 κ.tac_step_4 m'.1)
  rw [nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 (core_arithmetic_mem_lem_352 κ.tac_step_4 m))] at q
  have := κ.mvpoly_poly_eq_lem_1896 r (s := g'⁻¹) q o (by rw [mul_nonsing_inv _ i]; exact κ.IsSumLtPred r ((polynomial_rings_iff_of_det_abs_lem.1 m').2 J₁ y q))
  rw [mul_nonsing_inv_cancel_right _ _ i] at this
  exact this.core_arithmetic_eq_lem_154 κ.convexMeasureDef_8
end WittSubspaceNs754

theorem combinatorics_graph_eq_lem_2818 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (sum_eq_lem_1098 : IsAbsSumLePred38) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (el : IsIdealExistsPred70) (eps : SumStruct6) (witt_subspace_eq_lem_800 : IsCoreArithmeticExistsPred112) (polynomial_rings_eq_lem_3320 : IsSchemesCurvesIffPred44) (nb : ConvexMeasureNs918) (span : IsSubmoduleAbsProdEventuallyPred) (matrix_linear_eq_lem_2494 : IsMatrixLinearExistsPred372) : IsMatrixLinearMemPred76 :=
  schemes_curves_eq_lem_2998 matrix_linear_eq_lem_2494 <| schemes_curves_eq_lem_2998 (mvpolyPolyDef_32 ⟨coeff_nat_deg_sum_iff_lem, sum_eq_lem_1098, sumZmodDef_10, el, eps, witt_subspace_eq_lem_800, polynomial_rings_eq_lem_3320, nb, span⟩) <| abelianHeightsDef_230 fun D _ p _ e _ _ _ κ _ matrix_linear_eq_lem_2494 k E₀ r => by
  refine ⟨fun g m g' m' => polynomial_rings_iff_of_det_abs_lem.2 ⟨matrix_mem_lem_22 m.1 m'.1, fun J z o f v => κ.sum_eq_lem_20 r m.1 m' o f fun y _ u => (polynomial_rings_iff_of_det_abs_lem.1 m).2 J y u f v⟩,
    fun g m h => polynomial_rings_iff_of_det_abs_lem.2 ⟨m, fun J z ⟨s, β, E, ε, b, on, u, c⟩ f v => v z s ⟨s, ?_⟩⟩, fun M matrixDef_390 a ha U φ I mvpoly_poly_le_of_submodule_lem n z o θ y E c g m b t on u h => ?_⟩
  · obtain h | h := h
    · exact ⟨β, E, ε, b, on, u, polynomial_rings_eq_lem_6474 c (polynomial_rings_eq_lem_4968 ε h)⟩
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨θ, t', ht', b', q, w, h⟩ := (matrix_linear_eq_lem_2494 F f).1 k g ⟨h, m.2⟩
    obtain ⟨d, -, hb⟩ := id b'
    refine ⟨β * θ⁻¹, E, t' * ε, core_arithmetic_mem_lem_1090 b (core_arithmetic_eq_lem_3408 b'), by rwa [← q, ← core_arithmetic_eq_lem_9512, mul_assoc, core_arithmetic_eq_lem_21856 hb, mul_one], ?_,
      polynomial_rings_eq_lem_6474 c (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_4968 ε (polynomial_rings_eq_lem_6320 h)) (polynomial_rings_eq_lem_4762 (one_mul _).symm))⟩
    obtain ⟨t, rfl⟩ := abs_exists_lem_176 ht
    obtain ⟨t', rfl⟩ := abs_exists_lem_176 ht'.1
    have cm : mvpolyPolyDef_574 e (diagonal t') * diagonal t = diagonal t * mvpolyPolyDef_574 e (diagonal t') := by
      rw [show mvpolyPolyDef_574 e (diagonal t') = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
      exact commute_diagonal _ _
    rw [matrix_eq_lem_114, matrix_eq_lem_2252, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ E, Matrix.mul_assoc _ _ (coeff_deg_sum_mem_lem β), u, ← Matrix.mul_assoc, cm,
      Matrix.mul_assoc _ _ (mvpolyPolyDef_574 e F), ← matrix_eq_lem_114, ← w]
    simp only [Matrix.mul_assoc, matrix_linear_eq_lem_3484 hb, Matrix.mul_one]
  let J : CoreArithmeticNs2996 e k := ⟨M, matrixDef_390, a, ha, U, φ, I, mvpoly_poly_le_of_submodule_lem, n⟩
  obtain ⟨s, o⟩ := (core_arithmetic_iff_lem_72 (J := J)).1 o
  have i := det_eq_of_matrix_lem_126 (core_arithmetic_mem_lem_352 κ.tac_step_4 m)
  obtain ⟨x, -, q, L⟩ := o.exp_le_of_measurable_lem (κ.trans (J := J) (J' := J) (h := g⁻¹) (g' := 1 * g⁻¹) s s b on (t.symm ▸ on) u
    (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_4762 (by rw [mul_assoc g, nonsing_inv_mul_cancel_left _ _ i])) (polynomial_rings_eq_lem_6806 g⁻¹ h)) (polynomial_rings_eq_lem_4762 (by rw [mul_one, one_mul])) (κ.IsSumLtPred r o))
  exact polynomial_rings_iff_of_det_abs_lem.2 ⟨m, fun J' z' o' => mul_nonsing_inv _ i ▸ (κ.mvpoly_poly_eq_lem_1896 r q o' L).core_arithmetic_eq_lem_154 κ.convexMeasureDef_8⟩

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs1984
