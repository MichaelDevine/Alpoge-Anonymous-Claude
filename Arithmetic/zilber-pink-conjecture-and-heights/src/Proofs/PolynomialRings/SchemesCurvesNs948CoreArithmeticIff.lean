import Proofs.SchemesCurves.SchemesCurvesNs948ArtinGaloisNs2824
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.SchemesCurvesNs948
open NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open MvPolynomial hiding constantCoeff
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {l N p : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {v : CoreArithmeticNs226 p} {y : IsPolynomialRingsEqPred490 D.n ℝ}
  {i : Fin (C.r 3)} {j : Fin W.n} {κ : 𝓞 K →+* v.V}

theorem core_arithmetic_iff_lem_988 {h} : CoreArithmeticNs1252 v C h y ↔ ∃ i, ∃ c : CoreArithmeticNs812 v C i y, IsUnit (eval (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h) := exists_congr fun i =>
  exists_prop.symm.trans (exists_congr fun c => by
    rw [v.V.valuation_eq_one_iff, ← aeval_eq_eval]
    exact (congrArg (v.V.valuation · = 1) (aeval_algebraMap_apply ℂ (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h)).to_iff)
theorem polynomial_rings_eq_lem_5734 (c : CoreArithmeticNs812 v C i y) : (⟨_, c.2.2.1 i⟩ : v.V) = 1 := Subtype.ext (div_self c.2.1)
variable (A : W.SchemesCurvesNs726 H N)
include A
theorem witt_subspace_eq_of_mvpoly_poly_lem_442 (k : ∀ a, (κ a : ℂ) = (a : K)) (c : CoreArithmeticNs812 v C i y) (G) :
    W.PolynomialRingsNs1928 y (eval₂ W.κ (W.f i) G) (eval₂ κ (fun l => ⟨_, c.2.2.1 l⟩) G : v.V) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, k]; exact A.convex_measure_eventually_lem_58 c.1 a
  | add _ _ a b => rw [eval₂_add, eval₂_add]; exact a.add b
  | mul_X _ l a => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; exact a.mul (A.schemes_curves_le_lem_308 c.1 c.2.1 l)
theorem matrixLinearDef_1116 (b : W.S j) : ∃ (d : ℕ) (G : MvPolynomial _ (𝓞 K)) (u : W.S j), IsUnit u ∧ (G * W.U j).IsHomogeneous d ∧
    (u * b).1 = eval₂ W.κ (W.f (W.i j)) (G * W.U j) := by
  have n : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have n' := (A.gen j).2.1
  have m : W.h (W.i j) j 1 ∈ (eval₂Hom W.κ (W.f (W.i j))).range := ⟨W.U j, rfl⟩
  obtain ⟨k, G, e⟩ := (A.convex_measure_le_lem_3748 (S := matrix_linear_iff_lem_906 _ _ (mul_mem (natCast_mem _ N) m))).2 ⟨⟨fun a => schemes_curves_le_lem_84 _ ⟨.C a, eval₂_C _ _ _⟩,
    fun l => schemes_curves_le_lem_84 _ ⟨X l, eval₂_X _ _ _⟩⟩, ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ n]⟩,
    1, by rw [pow_one, mul_inv_cancel_right₀ n']; exact natCast_mem _ N⟩ b.2
  obtain ⟨d, G', g, e'⟩ := IsMvpolyPolySuppLePred16 W.κ (W.f (W.i j)) (i := W.i j) (div_self (A.prod_ne_zero_lem_6 j)) G
  obtain ⟨d', g'⟩ := (A.gen j).2.2.1
  obtain ⟨-, u, u'⟩ := (A.convex_measure_le_lem_3748 (j := j)).1 le_rfl
  have w := IsUnit.of_mul_eq_one (a := (⟨_, A.schemes_curves_mem_lem_284 j⟩ : W.S j)) ⟨_, u'⟩ (Subtype.ext (mul_inv_cancel₀ n'))
  refine ⟨_, G', _, w.mul (((IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, u⟩ (Subtype.ext (mul_inv_cancel₀ n))).mul w).pow k), g.mul g', ?_⟩
  rw [eval₂_mul, mul_comm (eval₂ _ _ G'), show eval₂ _ _ G' = _ from e'.trans e, mul_assoc]
  rfl
variable [Fact p.Prime] (P : W.PolynomialRingsNs172 N v)
include P
theorem IsAbsExistsPred156 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) (absDef_436 : IsMatrixLinearIffPred150) (sat : IsMatrixLinearEventuallyPred20) {r m₀ c} (de : ConvexMeasureNs58 v C r m₀ c ⊤) : ∀ a ∈ W.IsAbsExistsPred2 v 3, ∀ i f, SchemesCurvesNs6 a i f →
    ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k → (∃ y, CoreArithmeticNs1252 v C (h.map (Int.castRingHom _)) y) →
      ¬ (p : a.R) ∣ aeval f h := by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf k Q hQ ⟨y₀, u₀⟩ val_iff_lem_160
  have ev : ∀ {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) x c x', (∀ l, g (x l) = c * x' l) → g (aeval x Q) = c ^ k * aeval x' Q :=
    fun g x c x' e => (DFunLike.congr_fun (comp_aeval x g.toIntAlgHom) Q).trans ((congrArg (aeval · Q) (funext e)).trans (mvpoly_poly_supp_mem_lem_114 hQ _ c x'))
  obtain ⟨q, hq⟩ := h.cp.2.2.2 _ ((ev (ι.comp δ.φ) _ _ _ (co A P sat h cf)).symm ▸ val_iff_lem_160.mul_left _ : _ ∣ (ι.comp δ.φ) _)
  have pr := (Ideal.Quotient.isDomain_iff_prime _).1 δ.matrixLinearDef_1292.2.2
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (polynomial_rings_iff_lem_290 _ Unit (fun _ => R) (fun _ => δ.φ) fun _ => measurableDef_2 A schemes_curves_eq_lem_1186 δ).1 () 1 _ pr pr.one_notMem
  obtain ⟨x, y₁, t, u⟩ := (absDef_436 _ _ _ _ W _ H N A p v P _ R δ).2.2.2 R (.id R) δ.matrixLinearDef_1292 _ (mt mem_span_singleton.2 mvpoly_poly_eq_lem_1986)
  replace t : W.ArtinGaloisNs1088 y₁ (polynomialRingsDef_562 v (x.comp δ.φ)) := t.tensor_liouville_le_lem_2 δ.primeDef_224.le
  obtain ⟨d, G, w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := matrixLinearDef_1116 A b
  have convexMeasureDef_372 : ∀ a, (((x.comp δ.φ).comp (linear_recurrence_eq_lem_476 A _) a : v.V) : ℂ) = (a : K) := fun a => (t _).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.convex_measure_eventually_lem_58 t.convex_measure_mem_lem_12 a)
  generalize (x.comp δ.φ).comp (linear_recurrence_eq_lem_476 A _) = κ at convexMeasureDef_372
  have polynomial_rings_eq_lem_1228 : ∀ y (ε : W.S δ.j →+* v.V) (t : W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε)), ε (w * b) = eval₂ κ (fun l => ⟨_, (A.complex_analytic_eq_lem_4 t).2.2.1 l⟩) (G * W.U δ.j) :=
    fun y ε t => Subtype.ext ((t _).matrix_linear_eq_of_mvpoly_poly_lem_8 (complexAnalyticDef_128 ▸ witt_subspace_eq_of_mvpoly_poly_lem_442 A convexMeasureDef_372 (A.complex_analytic_eq_lem_4 t) _))
  obtain ⟨i₀, c₀, u₀⟩ := core_arithmetic_iff_lem_988.1 u₀
  obtain ⟨_, α, -, -, -, -, u'⟩ := de (k + d) _ _ ((hQ.map _).mul (isHomogeneous_X_pow i₀ d)) ((isHomogeneous_X_pow (W.i δ.j) k).mul (complexAnalyticDef_38.map κ))
    ⟨y₀, ⟨c₀.1, L.matrix_linear_mem_lem_2534⟩, core_arithmetic_iff_lem_988.2 ⟨i₀, c₀, by rwa [map_mul, map_pow, eval_X, polynomial_rings_eq_lem_5734 c₀, one_pow, mul_one]⟩⟩
    ⟨y₁, ⟨t.convex_measure_mem_lem_12, L.matrix_linear_mem_lem_2534⟩, core_arithmetic_iff_lem_988.2 ⟨_, A.complex_analytic_eq_lem_4 t, by
      rw [map_mul, map_pow, eval_X, polynomial_rings_eq_lem_5734 (A.complex_analytic_eq_lem_4 t), one_pow, one_mul, eval_map, ← polynomial_rings_eq_lem_1228 _ _ t, map_mul]
      exact (abelianHeightsDef_260.map _).mul u⟩⟩
  obtain ⟨i₂, c₂, u'⟩ := core_arithmetic_iff_lem_988.1 u'
  rw [map_mul, map_mul, map_mul, eval_map, eval_map, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at u'
  obtain ⟨⟨u1, -⟩, -, core_arithmetic_eq_lem_20322⟩ := u'
  have core_arithmetic_iff_lem_206 : ∀ a (z : v.V), IsUnit z → W.PolynomialRingsNs1928 (mvpoly_poly_eq_lem_4 α c) a z → a⁻¹ ∈ W.MatrixLinearNs1510 (mvpoly_poly_eq_lem_4 α c) v.V.toSubring := fun a z u e => (schemes_curves_iff_lem_132 c₂.1).2
    ⟨_, map_units_inv v.V.subtype u.unit ▸ u.unit⁻¹.1.2, A.core_arithmetic_eq_lem_90 e (u.map v.V.subtype).ne_zero⟩
  obtain ⟨ε, t'⟩ := schemes_curves_le_lem_30 v fun _ m => (schemes_curves_iff_lem_132 c₂.1).1 (A.schemes_curves_le_lem_126 complex_analytic_ne_zero_lem_18 ((A.reg _ c₂.1 _).1 c₂.2.1).1
    (fun a => (schemes_curves_iff_lem_132 c₂.1).2 ⟨_, (κ a).2, (convexMeasureDef_372 a).symm ▸ A.convex_measure_eventually_lem_58 c₂.1 a⟩) (core_arithmetic_iff_lem_206 _ N (map_natCast (x.comp δ.φ) N ▸ (IsUnit.of_mul_eq_one
      ⟨_, (A.convex_measure_le_lem_3748.1 le_rfl).2.1⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map _) (schemes_curves_eq_lem_3454 c₂.1 N))
    (fun l => (schemes_curves_iff_lem_132 c₂.1).2 ⟨_, c₂.2.2.1 l, A.schemes_curves_le_lem_308 c₂.1 c₂.2.1 l⟩)
    (core_arithmetic_iff_lem_206 _ _ (isUnit_of_mul_isUnit_right (eval₂_mul κ _ ▸ core_arithmetic_eq_lem_20322)) (witt_subspace_eq_of_mvpoly_poly_lem_442 A convexMeasureDef_372 c₂ _)) (A.schemes_curves_le_lem_312.ge m))
  have c₃ := A.complex_analytic_eq_lem_4 t'
  have sc : ∀ l, (⟨_, c₃.2.2.1 l⟩ : v.V) = ⟨_, c₃.2.2.1 i₂⟩ * ⟨_, c₂.2.2.1 l⟩ := fun l =>
    Subtype.ext ((mul_comm _ _).trans (div_mul_div_cancel₀ c₂.2.1)).symm
  have matrix_linear_eq_lem_2250 := IsUnit.of_mul_eq_one _ ((sc _).symm.trans (polynomial_rings_eq_lem_5734 c₃))
  let ρ := (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField v.V))).comp (IsLocalRing.residue v.V)
  have ub : IsUnit (ε (w * b)) := by rw [polynomial_rings_eq_lem_1228 _ ε t', funext sc, mvpoly_poly_supp_mem_lem_114 complexAnalyticDef_38]; exact (matrix_linear_eq_lem_2250.pow d).mul core_arithmetic_eq_lem_20322
  obtain ⟨z, e, -⟩ := polynomial_rings_eq_lem_4406 _ (ρ.comp ε) ((isUnit_of_mul_isUnit_right (map_mul ε w b ▸ ub)).map ρ).ne_zero
  refine (((matrix_linear_eq_lem_2250.pow k).mul u1).map ρ).ne_zero ((congrArg ρ (ev ε (linear_recurrence_eq_lem_96 A _) _ _ fun l => (Subtype.ext ((t' _).matrix_linear_eq_of_mvpoly_poly_lem_8
    (A.schemes_curves_le_lem_308 c₃.1 c₃.2.1 l))).trans (sc l))).symm.trans ((DFunLike.congr_fun e _).symm.trans ((congrArg z hq).trans ?_)))
  rw [map_mul, map_natCast, ← map_natCast ρ, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2
    (by simpa using v.lt)), map_zero, zero_mul]
omit A P

open MvPowerSeries (constantCoeff) in
theorem matrix_linear_eq_lem_12148 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) (absDef_436 : IsMatrixLinearIffPred150) (sat : IsMatrixLinearEventuallyPred20) : CoreArithmeticNs2540 := fun D C s K W _ H N A p _ v P T o m e r m₀ c abs_exists_lem_148 mvpoly_poly_ideal_mem_lem_34 de polynomial_rings_eq_lem_4404 =>
  ⟨IsAbsExistsPred156 A P schemes_curves_eq_lem_1186 polynomial_rings_iff_lem_290 absDef_436 sat de, by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf x y E I τ on matrix_linear_le_lem_368
  obtain ⟨τ', t1, t2⟩ := abs_exists_lem_148 y τ matrix_linear_le_lem_368.2.2.1
  have t : W.ArtinGaloisNs1088 (o.pr y) (polynomialRingsDef_562 v ((x.comp ι).comp δ.φ)) := ((h.on _ _ _).1 on).1.tensor_liouville_le_lem_2 δ.primeDef_224.le
  let μ := MvPowerSeries.map (σ := Fin (T.n + 1)) v.V.subtype
  let θ := τ'.comp (inclusion t.le)
  have cc : ∀ a, constantCoeff (θ a) = x (ι (δ.φ a)) := fun a => (t1 _).trans (t a).2.2
  have abelianHeightsDef_16 : ∀ l, θ (linear_recurrence_eq_lem_96 A _ l) * τ (m.z (e (W.i δ.j))) = τ (m.z (e l)) := fun l =>
    ((t2 _ (A.complex_analytic_eq_lem_4 t).2.1).2 1 l (inclusion t.le (linear_recurrence_eq_lem_96 A _ l)) (by rw [map_one]; rfl)).trans (by simp)
  have polynomial_rings_eq_lem_3886 : ∀ l, τ (m.z l) ∈ μ.range := fun l => ⟨fun d => ⟨_, polynomial_rings_eq_lem_4404 y I τ matrix_linear_le_lem_368 l d⟩, rfl⟩
  obtain ⟨⟨artinGaloisDef_98, χ, m1, log_sum_prod_exists_lem⟩, -, prod_eq_of_matrix_sum_lem, -⟩ := matrix_linear_le_lem_368
  obtain ⟨l₀, abelian_heights_eq_lem_2914⟩ := Finsupp.support_nonempty_iff.2 fun z : χ = 0 => m.deg_lt_fld_2.1.ne' ((m.deg_lt_fld_2.2 χ m1).symm.trans (z ▸ map_zero _))
  obtain ⟨l₀, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 l₀
  have u : IsUnit (∏ i ∈ χ.support, (⟨_, artinGaloisDef_98 i⟩ : v.V) ^ χ i) := (v.V.valuation_eq_one_iff _).2 (by simpa [ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod] using log_sum_prod_exists_lem)
  replace u := (isUnit_pow_iff (Finsupp.mem_support_iff.1 abelian_heights_eq_lem_2914)).1 (IsUnit.prod_iff.1 u _ abelian_heights_eq_lem_2914)
  rw [show (⟨_, artinGaloisDef_98 (e l₀)⟩ : v.V) = x (ι (δ.φ (linear_recurrence_eq_lem_96 A _ l₀))) * ⟨_, artinGaloisDef_98 _⟩ from Subtype.ext ((prod_eq_of_matrix_sum_lem _).symm.trans
    ((congrArg constantCoeff (abelianHeightsDef_16 l₀)).symm.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (cc _) (prod_eq_of_matrix_sum_lem _)))))] at u
  obtain ⟨w, hw⟩ := (isUnit_of_mul_isUnit_right u).exists_left_inv
  let Y := (μ.range.comap θ).map (W.S δ.j).subtype
  have linear_recurrence_eq_lem_486 : ∀ a, W.κ a ∈ Y := fun a => ⟨linear_recurrence_eq_lem_476 A _ a, ⟨.C _, (MvPowerSeries.map_C _ _).trans ((congrArg _ (cc _).symm).trans
    (core_arithmetic_prop_of_val_lem (schemes_curves_eq_lem_2576 (θ.comp (linear_recurrence_eq_lem_476 A _)) (RingOfIntegers.isIntegral a))))⟩, rfl⟩
  have linear_recurrence_eq_lem_500 : ∀ l, W.f (W.i δ.j) l ∈ Y := fun l => ⟨linear_recurrence_eq_lem_96 A _ l, schemes_curves_mem_of_inj_lem_2 Subtype.val_injective (polynomial_rings_eq_lem_3886 _) w
    ((prod_eq_of_matrix_sum_lem _).symm ▸ congrArg Subtype.val hw) ((abelianHeightsDef_16 l).symm ▸ polynomial_rings_eq_lem_3886 _), rfl⟩
  have linear_recurrence_eq_lem_320 : ∀ a ∈ Y, a ≠ 0 → a⁻¹ ∈ W.S δ.j → a⁻¹ ∈ Y := by
    rintro _ ⟨a, u, rfl⟩ n k
    have q : θ ⟨_, k⟩ * θ a = 1 := (map_mul _ _ _).symm.trans ((congrArg θ (Subtype.ext (inv_mul_cancel₀ n))).trans (map_one θ))
    exact ⟨⟨_, k⟩, schemes_curves_mem_of_inj_lem_2 Subtype.val_injective u _ (cc _ ▸ (map_mul _ _ _).symm.trans ((congrArg constantCoeff q).trans (map_one _)))
      (q.symm ▸ one_mem _), rfl⟩
  obtain ⟨-, u1, core_arithmetic_eq_lem_20322⟩ := (A.convex_measure_le_lem_3748 (j := δ.j)).1 le_rfl
  obtain ⟨ε, q⟩ := core_arithmetic_eq_lem_1748 μ (fun _ _ e => MvPowerSeries.ext fun d => Subtype.ext (congrFun e d)) θ fun a => by
    obtain ⟨b, u, e⟩ := A.convex_measure_le_lem_3748.2 ⟨⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, linear_recurrence_eq_lem_320 _ (natCast_mem _ N) (Nat.cast_ne_zero.2 A.fin.2.2.1.ne') u1,
      linear_recurrence_eq_lem_320 _ (core_arithmetic_le_lem_10 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 _) (A.gen _).2.1 core_arithmetic_eq_lem_20322⟩ a.2
    exact (Subtype.ext e : b = a) ▸ u
  obtain ⟨Θ, rfl, e2⟩ := schemes_curves_eq_lem_438 (measurableDef_2 A schemes_curves_eq_lem_1186 δ) ε (x.comp ι) fun a => Subtype.ext ((congrArg constantCoeff (q a)).trans (cc a))
  obtain ⟨Θ, rfl, -⟩ := up tendsto_eq_lem_400 h Θ (by rw [CoreArithmeticNs782, ← map_natCast MvPowerSeries.C]; exact CoreArithmeticNs1734.MatrixLinearNs1352.ideal_prop_lem_102 P.pr.2.2.1)
  obtain rfl : constantCoeff.comp Θ = x := (up tendsto_eq_lem_400 h _ P.pr.2.2.1).unique e2 rfl
  have q' : ∀ l, θ (linear_recurrence_eq_lem_96 A _ l) = θ (linear_recurrence_eq_lem_96 A _ i) * (μ.comp Θ) (f l) := fun l => by
    rw [← q, ← q]; exact (congrArg (μ.comp Θ) (co A P sat h cf l)).trans (map_mul _ _ _)
  exact ⟨μ.comp Θ, fun r => ⟨fun d => (Θ r d).2, rfl⟩, fun j l => by rw [← abelianHeightsDef_16 l, ← abelianHeightsDef_16 j, q' l, q' j]; ring⟩⟩

end PureShimura.PolynomialRingsNs526.SchemesCurvesNs948
