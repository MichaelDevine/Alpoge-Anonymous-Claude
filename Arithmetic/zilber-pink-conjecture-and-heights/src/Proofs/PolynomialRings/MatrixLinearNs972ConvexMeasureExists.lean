import Proofs.CombinatoricsGraph.MatrixLinearNs1568MatrixEq2602
import Proofs.ArtinGalois.FArtinGaloisLePart2
import Proofs.ArtinGalois.MArtinGaloisEqPart2
import Proofs.ComplexAnalytic.MatrixLinearNs1644ArtinGaloisIff
import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.MatrixLinearNs1568.MatrixLinearNs972
open Set Pointwise
theorem IsConvexMeasureExistsPred2 {G A : Type} [Group G] [MulAction G A] {Λ : Subgroup G} {T B : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop}
    {K K' : ℕ → Set A → Prop} {V Z : Set A} (q : MatrixLinearNs972 Λ T j C C' S S' K K') (k : K δ V) {p : A} (l : p ∈ V)
    (h : ∀ t, t ∈ B ↔ t ∈ T ∧ p ∈ t • V) (z : Z = IsNormAbsLtPred Λ (⋂₀ ((· • V) '' (B : Set G)))) :
    K' (j * δ) Z ∧ p ∈ Z ∧ ∀ Y, MatrixLinearNs1520 C Y → p ∈ Y → Y ⊆ Z → Y ⊆ V := by
  subst z
  have a : ∀ γ ∈ Λ, p ∈ γ • V → γ • V ∈ (· • V) '' (B : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, (h t).2 ⟨m.1, m.2 V (q.c.IsNormNormLePred k) ▸ l⟩, (m.2 V (q.c.IsNormNormLePred k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have c := q.coreArithmeticDef_352 (B := B) k (fun t u => ((h t).1 u).1) (o.imp fun _ => And.left)
  refine ⟨(q.matrixLinearDef_800 c).2, complex_analytic_subset_lem_8 (by rintro _ ⟨t, m, rfl⟩; exact ((h t).1 m).2), fun Y s b d => ?_⟩
  obtain ⟨μ, m', e'⟩ := q.IsCoreArithmeticExistsPred526 s (q.c.IsNormNormLePred c) d
  refine e'.trans ((q.convex_measure_eq_lem_4656 (q.t μ m') (q.c.IsNormNormLePred c) (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _)))
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u ((h u).1 z).1))
    (((e'.trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm) b))
end PureShimuraBounds.B.MatrixLinearNs1568.MatrixLinearNs972

namespace PureShimuraBounds.F
open PureShimura PureShimura.AbelianHeightsNs16 Matrix MvPolynomial PureShimuraBounds.B.MatrixLinearNs1568 Pointwise
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)
def IsValExistsPred26 : Prop := IsZetaLseriesLtPred2 fun D M κ' _ θ' => ∀ (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯 k 𝔉 c, D.Base 3 θ 𝒯 → (∀ i, D.ArtinGaloisNs1316 M k (θ' · i)) →
  IsCardAbsExistsPred4 D θ 𝔉 c → IsCardAbsExistsPred4 D θ' 𝔉 fun δ e => 2 ^ M ^ D.n ^ 2 * c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e
variable (lv : PureShimura.F.CanonicalHeights) {D : PolynomialRingsNs280} {M δ : ℕ} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {V : Set (IsPolynomialRingsEqPred490 D.n ℝ)}
include lv
theorem index (M0 : 0 < M) : WittSubspaceNs16 D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) (M ^ D.n ^ 2) := by
  classical
  have : NeZero M := ⟨M0.ne'⟩
  choose! t t1 t2 using fun (a : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1 ∧ ∀ i j, (γ.1 i j : ZMod M) = a i j) => h
  refine ⟨fun _ u => polynomial_rings_eq_lem_90 lv u, Finset.univ.image t, Finset.card_image_le.trans (by simp [sq, pow_mul]), fun γ u => ?_⟩
  obtain ⟨a, e⟩ : ∃ a : Fin D.n → Fin D.n → ZMod M, ∀ i j, (γ.1 i j : ZMod M) = a i j := ⟨_, fun _ _ => rfl⟩
  refine ⟨t a, Finset.mem_image_of_mem t (Finset.mem_univ _), ((lv D M).1 _).2
    ⟨polynomial_rings_eq_lem_90 lv (mul_mem (inv_mem (t1 a ⟨γ, matrix_linear_iff_lem_886 lv u, e⟩)) (matrix_linear_iff_lem_886 lv u)), fun i j => ?_⟩⟩
  rw [show ((t a)⁻¹ * γ).1 - 1 = (t a)⁻¹.1 * (γ.1 - (t a).1) by rw [mul_sub, Units.inv_mul]; rfl, mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    ((t2 a ⟨γ, matrix_linear_iff_lem_886 lv u, e⟩ l j).trans (e l j).symm)) _
variable (fr : IsMatrixLinearExistsPred404) (ho : IsAnalyticContNormExistsPred)
include fr ho
theorem polynomial_rings_le_lem_1864 (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (B : D.Base M θ 𝒯) (h : CutOutInWeight D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) δ V) : PolynomialRingsNs2300 D.X θ Set.univ δ V := by
  have le : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun _ u => matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv u)
  obtain ⟨d, d0, derivDef_58, up, -⟩ := MatrixLinearNs1644.artin_galois_iff_lem_538 lv fr ho le
  obtain ⟨k, linear_recurrence_eq_lem_476, matrixLinearDef_580⟩ := B.full
  obtain ⟨T, t, rfl⟩ := h
  have : ∀ f ∈ T, ∃ P, PolynomialRingsNs232 Set.univ δ P ∧ ∀ y F, IsFrame D.L D.y₀ y F → (f F = 0 ↔ eval (θ y) P = 0) := fun f u => by
    obtain ⟨j, l, a⟩ := t f u
    obtain ⟨φ, b, e⟩ := up f j a
    obtain ⟨P, p, c⟩ := (matrixLinearDef_580 j (φ ^ k)).1 ⟨(finrankDef_12 D).pow_mem ((mvpolyPolyIdealDef_138 D _ le).1 ⟨j, b⟩) k, matrix_linear_eq_lem_7852 b.2.1 k⟩
    refine ⟨P, ⟨⟨j, l, p⟩, fun _ => trivial⟩, fun y F w => ?_⟩
    rw [← c y w.1, Pi.pow_apply, pow_eq_zero_iff linear_recurrence_eq_lem_476.ne', ← e y F w, mul_eq_zero, or_iff_left (pow_ne_zero _ (d0 y F w))]
  choose! P p1 p2 using this
  refine ⟨P '' T, Set.forall_mem_image.2 p1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_image]
  exact ⟨fun h f v => (derivDef_58 y u).elim fun F w => (p2 f v y F w).1 (h f v F w), fun h f v F w => (p2 f v y F w).2 (h v)⟩
theorem abs_le_of_sum_lem (ch : IsDiffExistsPred10) (nu : CoreArithmeticNs938) (M0 : 0 < M) (B : D.Base M θ 𝒯) {k : ℕ} (w : ∀ i, D.ArtinGaloisNs1316 M k (θ · i))
    (h : PolynomialRingsNs2300 D.X θ Set.univ δ V) : CutOutInWeight D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) (k * (δ + Fintype.card κ)) V := by
  obtain ⟨d, d0, derivDef_58, -, deriv_norm_integral_le_lem_2⟩ := MatrixLinearNs1644.artin_galois_iff_lem_538 lv fr ho (Γ := D.core_arithmetic_eq_of_matrix_lem_476 M) fun _ u => matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv u)
  obtain ⟨𝒢, g, rfl⟩ := h
  have : ∀ p : 𝒢 × 𝒯, ∃ f, (∃ j ≤ k * (δ + Fintype.card κ), IsForm D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) j f) ∧ ∀ y F, IsFrame D.L D.y₀ y F →
      (f F = 0 ↔ (∏ i ∈ p.2.1, θ y i) * eval (θ y) p.1.1 = 0) := fun ⟨⟨P, u⟩, T, v⟩ => by
    obtain ⟨⟨j, l, p⟩, -⟩ := g P u
    have la : CoreArithmeticNs1810 D (D.core_arithmetic_eq_of_matrix_lem_476 M) (k * (j + T.card)) fun y => (∏ i ∈ T, θ y i) * eval (θ y) P := fun γ a y b => by
      have : θ (arithmeticAction γ y) = D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) y ^ k • θ y := funext fun i => (w i).2 γ a y b
      simp only [this, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 p, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]; ring
    obtain ⟨f, a, b⟩ := deriv_norm_integral_le_lem_2 _ _ ((finrankDef_12 D).mul_mem (card_prod_ne_zero_lem_2 fun i _ => B.artin_galois_prop_lem_1672 i) (mvpoly_poly_mem_lem_102 B.artin_galois_prop_lem_1672 P)).1 la
      (MatrixLinearNs1644.matrix_linear_le_of_mvpoly_poly_lem_2 lv ch nu M0 B v (mvpoly_poly_mem_lem_102 B.artin_galois_prop_lem_1672 P).2 la fun _ => rfl)
    exact ⟨f, ⟨_, Nat.mul_le_mul_left k (Nat.add_le_add l T.card_le_univ), a⟩, fun y F x => by
      rw [b y F x, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (d0 y F x))]; rfl⟩
  choose f f1 f2 using this
  refine ⟨Set.range f, Set.forall_mem_range.2 f1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_range]
  obtain ⟨T, t, n⟩ := B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y u
  obtain ⟨F, x⟩ := derivDef_58 y u
  exact ⟨fun h p F x => (f2 p y F x).2 (mul_eq_zero_of_right _ (h _ p.1.2)),
    fun h P v => (mul_eq_zero.1 ((f2 (⟨P, v⟩, ⟨T, t⟩) y F x).1 (h _ F x))).resolve_left n⟩
theorem polynomial_rings_le_lem_124 (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234) (matrixDef_896 : MvpolyPolyCoeffStruct26) (ch : IsDiffExistsPred10) (nu : CoreArithmeticNs938) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (polynomial_rings_iff_lem_218 : MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem : PureShimuraBounds.B.CombinatoricsGraphNs734) (norm_sum_eq_lem_28 : PureShimuraBounds.B.IsMatrixLinearLePred98) : IsValExistsPred26 := by
  intro D M κ' _ θ' h_step_hyp_59978 M0 LinearRecurrenceNs110 B' κ _ θ 𝒯 k 𝔉 c B w h δ e V e0 v X S u PolynomialRingsNs1846 hS lt
  classical
  have le : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun _ u => matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv u)
  obtain ⟨T, t, q⟩ := core_arithmetic_eq_lem_856 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem norm_sum_eq_lem_28 (index lv M0) (index lv three_pos) (fun γ g => ((lv D 3).1 γ).2 ⟨polynomial_rings_eq_lem_90 lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 LinearRecurrenceNs110).trans ((((lv D M).1 γ).1 g).2 i j)⟩) (norm_integral_eq_of_measurable_lem lv)
  rw [show Closed2 D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) = MatrixLinearNs2372.F.Closed2 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ') from funext fun W => propext
    ((polynomial_rings_iff_lem_218 D _ le W).trans (((mvpolyPolyIdealDef_138 D _ le).2.1 W).trans (matrixDef_896 D M _ _ _ M0 LinearRecurrenceNs110 B' W).symm))] at q
  let := matrix_eq_lem_2602 D.n
  have convexMeasureDef_372 := abs_le_of_sum_lem lv fr ho ch nu M0 B' w v
  obtain ⟨A, -, a⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := T.powerset)
    (f := fun p => T.filter (p ∈ · • V)) (b := c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e * X ^ (1 / (e : ℝ)))
    (fun _ _ => Finset.mem_powerset.2 (Finset.filter_subset _ _)) (lt_of_le_of_lt (by
      rw [Finset.card_powerset, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right two_pos t)) (by positivity)) lt)
  have pt := fun p (m : p ∈ S.filter fun p => T.filter (p ∈ · • V) = A) => q.IsConvexMeasureExistsPred2 (B := A) convexMeasureDef_372 (hS p (Finset.mem_filter.1 m).1).1
    (fun t => (Finset.mem_filter.1 m).2 ▸ Finset.mem_filter) rfl
  obtain ⟨p₀, m₀⟩ := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) a))
  obtain ⟨p, m, p', m', y, z, core_arithmetic_le_lem_1694, y2, rfl, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := h _ e _ e0 (polynomial_rings_le_lem_1864 lv fr ho mvpolyPolyIdealDef_138 B (pt p₀ m₀).1) X _ u PolynomialRingsNs1846
    (fun p m => ⟨(pt p m).2.1, (hS p (Finset.mem_filter.1 m).1).2⟩) a
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := PureShimura.ArtinGaloisNs2422.M.IsAbsExistsPred14 linear_recurrence_eq_lem_500 B' core_arithmetic_le_lem_1694
  exact ⟨_, (Finset.mem_filter.1 m).1, p', (Finset.mem_filter.1 m').1, y, z, core_arithmetic_le_lem_1694, y2, rfl, h_val_hyp_172, IsWittSubspaceLtPred50, fun s o =>
    ⟨(pt _ m).2.2 W abelianHeightsDef_260 (complexAnalyticDef_38 0 (Metric.mem_ball_self one_pos)) (complexAnalyticDef_128 _ (q.mvpoly_poly_eq_lem_10 (q.c'.IsNormNormLePred (pt _ m).1)) fun s o => (h_eventually_hyp_96 s o).1) (complexAnalyticDef_38 s o), (h_eventually_hyp_96 s o).2⟩⟩

end PureShimuraBounds.F
