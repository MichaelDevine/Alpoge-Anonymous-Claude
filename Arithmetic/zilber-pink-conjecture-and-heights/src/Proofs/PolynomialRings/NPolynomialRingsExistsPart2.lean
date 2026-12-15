import Proofs.CoreArithmetic.NCoeffExistsPred14
import Proofs.PolynomialRings.CoreArithmeticNs2402ZetaLseriesLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1010.N
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.CoreArithmeticNs1734.A PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984 PureShimura.ArtinGaloisNs1350
open CoreArithmeticNs3762 (CoreArithmeticNs226 ComplexAnalyticNs64 ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem matrixMatrixDef_106 SchemesCurvesNs6)
open SchemesCurvesNs (PolynomialRingsNs1006 CoreArithmeticNs3798 IsMvpolyPolyPropPred34)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : AbelianHeightsNs16 C p} {d : ℕ} {a : ComplexAnalyticNs64 e.v C e.s 3} {α : CoreArithmeticNs1920 D.n ℚ}
  {x : a.R →+* e.v.V} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}

theorem polynomial_rings_exists_lem_94 (m : a ∈ e.𝒜 3) (o : a.ArtinGaloisNs2186 x y E) (h : C.SchemesCurvesNs244 e.σ y y' u) : ∃ E', a.ArtinGaloisNs2186 (e.σ'.comp x) y' E' := by
  obtain ⟨-, X, s, -, q⟩ := (C.ex 3 _ three_pos dvd_rfl (e.prod_mem_of_submodule_lem_12.fix _ (.inl e.core_arithmetic_eq_lem_482.1)).1).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨i, f, co, -⟩ := e.F.fn 3 a m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  exact core_arithmetic_exists_lem_1380 co m X (s := s * e.σ (C.θ 3 y i)) fun l => by
    rw [q, RingHom.comp_apply, e.core_arithmetic_eq_lem_482.2, t, mul_assoc, ← map_mul, mul_div_cancel₀ _ n]; rfl
theorem det_exists_of_coprime_lem {δ₀} (c : d.Coprime p) (h : ArtinGaloisNs3002 D D d δ₀) (fx : mvpoly_poly_eq_lem_4 δ₀ e.c = e.c) (hd : ArtinGaloisNs3002 D D p e.δ) (polynomial_rings_ne_zero_of_matrix_abs_lem : ∀ k, e.E₀ * coeff_deg_sum_mem_lem δ₀ = IsNormLePred22 e k * e.E₀ →
    ∃ g, (p : ℂ) • (e.E₀ * coeff_deg_sum_mem_lem e.δ) = IsNormLePred22 e (coeffDef_30 p e.H e.μ _ * g) * e.E₀) : ∃ E' G, e.a₀.ArtinGaloisNs2186 (e.σ'.comp e.x₀) e.c E' ∧
      (p : ℂ) • (E' * coeff_deg_sum_mem_lem e.δ) = IsNormLePred22 e G * e.E₀ ∧ IsRegular G.det ∧ ∃ g, G = coeffDef_30 p e.H e.μ _ * g := by
  obtain ⟨m, o⟩ := e.val_fld_400
  obtain ⟨u, mk⟩ := (e.prod_mem_of_submodule_lem_12.fix _ (.inl e.core_arithmetic_eq_lem_482.1)).2
  obtain ⟨E', o'⟩ := polynomial_rings_exists_lem_94 m o mk
  obtain ⟨k, E₁, o₁, q₁⟩ := polynomial_rings_exists_lem_676 m c h (fx.symm ▸ o)
  obtain ⟨g, q⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem k (matrix_linear_eq_of_mvpoly_poly_lem_8 m (fx ▸ o₁) o ▸ q₁)
  obtain ⟨k', t⟩ := polynomial_rings_exists_lem_676 m c (matrix_iff_lem_14 h.1) ((matrix_linear_ne_zero_lem_240 e.c).symm ▸ o')
  have f := (CoreArithmeticNs112.polynomial_rings_eq_lem_90 ⟨d, 1, c, matrix_iff_lem_14 h.1, t⟩ m).2
  obtain ⟨E₂, o₂, q₂⟩ := t
  rw [matrix_linear_ne_zero_lem_240] at o₂
  rw [matrix_mem_lem_142, Matrix.mul_one] at q₂
  have z : (p : ℂ) • (E₂ * coeff_deg_sum_mem_lem e.δ) = IsNormLePred22 e (k' * (coeffDef_30 p e.H e.μ _ * g)) * e.E₀ := by
    rw [q₂, Matrix.mul_assoc, ← Matrix.mul_smul, q, ← Matrix.mul_assoc, ← map_mul]
  refine ⟨E₂, _, o₂, z, .of_ne_zero fun n => ?_, _, by
    rw [← mul_assoc, (e.K.tac_step_4 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).witt_subspace_eq_lem_622 f, mul_assoc]⟩
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260⟩ := exists_vecMul_eq_zero_iff.2 ((e.v.V.subtype.map_det _).symm.trans ((congrArg _ n).trans (map_zero _)))
  have := congrArg (of (fun _ : Fin e.s.N => w) * · * coeff_deg_sum_mem_lem e.δ⁻¹) z
  simp only [← Matrix.mul_assoc _ _ e.E₀, show of (fun _ => w) * IsNormLePred22 e _ = 0 from Matrix.ext fun _ => congrFun abelianHeightsDef_260, Matrix.zero_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, matrix_linear_eq_lem_3484 hd, Matrix.mul_one, smul_eq_zero, Nat.cast_eq_zero, hd.1.ne', false_or] at this
  exact polynomial_rings_lt_lem_158 (funext fun i => congrFun₂ (matrix_linear_mem_lem_1272 o₂ (this.trans (Matrix.zero_mul _).symm)) i i)
theorem coprime_exists_lem_4 (abelian_heights_le_lem_94 : IsAbsExistsPred366) (hd : ArtinGaloisNs3002 D D p e.δ) (fx : mvpoly_poly_eq_lem_4 e.δ e.c = e.c) (h_eq_hyp_7248 : e.a₀.ArtinGaloisNs2186 (e.σ'.comp e.x₀) e.c E')
    (q₀ : (p : ℂ) • (E' * coeff_deg_sum_mem_lem e.δ) = IsNormLePred22 e e.G₀ * e.E₀) : zmodDef_386 D e.δ ∧ ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → ArtinGaloisNs3002 D D d α → IsArtinGaloisExistsPred544 a x α k →
      ∃ α' β, ArtinGaloisNs3002 D D d α' ∧ β * α = α' * e.δ ∧ zmodDef_386 D β ∧ ArtinGaloisNs2926 a β x k (mvpoly_poly_eq_lem_4 α e.c) := by
  obtain ⟨u, mk⟩ := (e.prod_mem_of_submodule_lem_12.fix _ (.inl e.core_arithmetic_eq_lem_482.1)).2
  refine (abelian_heights_le_lem_94 D C p _ _ _ _ _ _ _ u Fact.out e.K.hp.2 e.prod_mem_of_submodule_lem_12 hd e.core_arithmetic_eq_lem_482.1 fx mk).imp_right fun t a m x d α k c h w => ?_
  obtain ⟨α', β, u', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := t d α c h
  have r := det_eq_of_matrix_lem_126 (CoreArithmeticNs112.polynomial_rings_eq_lem_90 ⟨d, α, c, h, w⟩ m).1
  obtain ⟨E, o, q⟩ := w
  obtain ⟨F, o'⟩ := polynomial_rings_exists_lem_94 m o a2
  have s := e.F.sg _ _ (.inl e.core_arithmetic_eq_lem_482.1) e.core_arithmetic_eq_lem_482.2 _ e.val_fld_400.1 a m d α α' _ _ _ _ _ _ _ _ _ _ _ h e.val_fld_400.2 o mk a2 a3 h_eq_hyp_7248 o' q
  refine ⟨α', β, a1, polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_148, polynomial_rings_le_lem_1056, E, F, o, by rwa [← core_arithmetic_eq_lem_9512, polynomial_rings_le_lem_1128, core_arithmetic_eq_lem_9512, fx], ?_⟩
  rw [← Matrix.mul_one E, ← mul_one (coeff_deg_sum_mem_lem β), ← matrix_linear_eq_lem_3484 h, ← Matrix.mul_assoc E, q, ← Matrix.mul_assoc (IsNormLePred22 e _), ← Matrix.mul_assoc (IsNormLePred22 e _),
    ← map_mul, nonsing_inv_mul_cancel_right _ _ r, map_mul, Matrix.mul_assoc _ _ e.E₀, ← q₀, ← mul_assoc, ← matrix_eq_lem_2252, polynomial_rings_le_lem_1128, matrix_eq_lem_2252,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc _ E',
    show IsNormLePred22 e (k.map e.σ') = (IsNormLePred22 e k).map e.σ from Matrix.ext fun _ _ => e.core_arithmetic_eq_lem_482.2 _]
theorem core_arithmetic_exists_lem_1170 {i f} (co : SchemesCurvesNs6 a i f) (o : a.ArtinGaloisNs2186 x y E) {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : IsUnit (x (MvPolynomial.aeval f h))) :
    CoreArithmeticNs3762.CoreArithmeticNs1252 e.v C (h.map (Int.castRingHom _)) y := ⟨i, (co _ _ _ o).1, by
  have : (e.v.V.subtype.comp x).comp (MvPolynomial.aeval f).toRingHom = (MvPolynomial.aeval (R := e.v.V)
      fun j => C.θ 3 y j / C.θ 3 y i).toRingHom.comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun j => by simp [(co _ _ _ o).2]
  exact (congrArg _ (DFunLike.congr_fun this h)).symm.trans ((e.v.V.valuation_eq_one_iff _).1 n)⟩
theorem polynomial_rings_eq_lem_476 {V : ValuationSubring ℂ} {κ : Type} {F G : MvPowerSeries κ ℂ} (h : PolynomialRingsNs1006 V F) (h' : PolynomialRingsNs1006 V G) : PolynomialRingsNs1006 V (F * G) := fun a => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact sum_mem fun _ _ => mul_mem (h _) (h' _)
theorem matrixMatrixDef_222 (core_arithmetic_mem_lem_86 : IsSchemesCurvesMemPred14) {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {ε : m.κ ≃ Fin (C.r 3)} {δ : T.G} (hδ : e.δ = o.mat δ) (is : Is o 1 C 3 m)
    (inj : ∀ x, (m.ArtinGaloisNs1088 e.v.V x → ∃ I τ, IsMvpolyPolyPropPred34 m e.v.V x I τ) ∧ ∀ I τ, IsMvpolyPolyPropPred34 m e.v.V x I τ → ∀ a : m.A e.v.V ⊤, PolynomialRingsNs1006 e.v.V (τ a.1))
    (polynomial_rings_prop_lem_342 : ∀ x, CoreArithmeticNs3762.IsArtinGaloisExistsPred334 e.v C (o.pr x) → ∃ t : ℂˣ, m.ArtinGaloisNs1088 e.v.V (t • x)) (cont_eq_zero_lem : PolynomialRingsNs1434.IsPolynomialRingsNeZeroPred18 e.v C o m δ)
    (IsMvpolyPolyCardExistsPred10 : ∀ y, m.ArtinGaloisNs1088 e.v.V y → ∃ s : ℂˣ, m.ArtinGaloisNs1088 e.v.V (s • δ • y)) (matrix_eq_lem_2602 : a ∈ e.𝒜 3) {i f} (co : SchemesCurvesNs6 a i f)
    (exp : ∀ x y E I τ, a.ArtinGaloisNs2186 x (o.pr y) E → IsMvpolyPolyPropPred34 m e.v.V y I τ → ∃ Θ : a.R →+* SchemesCurvesNs.PolynomialRingsNs8 T ℂ, (∀ r, PolynomialRingsNs1006 e.v.V (Θ r) ∧
      MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (ε.symm l)) = Θ (f l) * τ (m.z (ε.symm j)))
    {B : Type} [CommRing B] {ι : a.R →+* B} {ArtinGaloisNs2186 g} (matrix_linear_le_lem_368 : CoreArithmeticNs3762.IsArtinGaloisEqPred730 a ι ArtinGaloisNs2186 g o m ε.symm f) : IsCoeffExistsPred14 a ι ArtinGaloisNs2186 g i f :=
    fun s φ x y E γ c s1 l n s2 h q => by
  have X := (matrix_linear_eq_lem_3546 h).choose_spec.1
  obtain ⟨y, rfl, pt⟩ : ∃ z, o.pr z = y ∧ m.ArtinGaloisNs1088 e.v.V z := by
    obtain ⟨z, rfl⟩ := o.im.1.ge X
    exact (polynomial_rings_prop_lem_342 z (matrix_linear_eq_lem_3546 h)).elim fun t u => ⟨_, ((o.im.2 _ _).2 ⟨t, rfl⟩).symm, u⟩
  obtain ⟨I, τ, matrix_linear_eq_lem_3254⟩ := (inj y).1 pt
  obtain ⟨Θ, t1, t2⟩ := exp x y E I τ h matrix_linear_eq_lem_3254
  obtain ⟨g', hg⟩ := (o.inj.2 _).2 ⟨1, matrix_linear_mem_lem_924 c⟩
  have coreArithmeticDef_2634 : g'⁻¹ ∈ m.Γ := inv_mem ((is.core_arithmetic_eq_of_matrix_lem_476 g').2 ⟨γ, c, (one_mul _).trans (hg.trans (mul_one _).symm)⟩)
  have schemesCurvesDef_654 : ∀ j, T.ρ g'⁻¹ (m.z j) = m.z j := fun j => (m.full _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ coreArithmeticDef_2634
  have ev : ∀ (g : T.G) y f, T.ev (g • y) f = T.ev y (T.ρ g⁻¹ f) := fun g y f => by
    rw [← T.matrix_linear_eq_lem_3452 g (T.ρ g⁻¹ f), ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have supp_coeff_eq_lem_2 : ∀ c, T.ρ g'⁻¹ (m.prod_eq_lem_2 c) = m.prod_eq_lem_2 c := fun c => by simp only [CombinatoricsGraphNs618.MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod, map_prod, map_pow, schemesCurvesDef_654]
  have mvpoly_poly_eq_zero_lem_82 : m.ArtinGaloisNs1088 e.v.V (g' • y) := by simpa only [CombinatoricsGraphNs618.MatrixLinearNs1644.ArtinGaloisNs1088, ev, schemesCurvesDef_654, supp_coeff_eq_lem_2] using pt
  have f1 : f i = 1 := (den matrix_eq_lem_2602).eq e.pad.1 polynomial_rings_exists_of_coeff_lem_6 core_arithmetic_eq_lem_60 fun x ⟨_, _, _, _, _, _, u, _⟩ => Subtype.ext (((co _ _ _ u).2 i).trans
    ((div_self (co _ _ _ u).1.2.1).trans (by simp)))
  have s1' : ∀ r, s (ι r) = r := DFunLike.congr_fun s1
  have k := matrix_linear_le_lem_368 _ y (δ * g') I τ (Θ.comp s) (by rwa [map_mul, hg, ← hδ]) matrix_linear_eq_lem_3254 (fun r => (t1 _).2) (by
    simpa only [RingHom.comp_apply, s1'] using t2) i
  have linear_recurrence_eq_lem_486 : ∀ j, τ (T.ρ (δ * g')⁻¹ (m.z j)) = Θ (φ (f (ε j))) * τ (T.ρ (δ * g')⁻¹ (m.z (ε.symm i))) := fun j =>
    mul_left_cancel₀ (a := Θ (s (g i))) (fun z => n (Subtype.ext ((t1 _).2.symm.trans (z ▸ map_zero _)))) (by
      simpa only [RingHom.comp_apply, ε.symm_apply_apply, ← mul_assoc, ← map_mul, ← s2] using k (ε j))
  have linear_recurrence_eq_lem_500 : ∀ j, τ (m.z j) = Θ (f (ε j)) * τ (m.z (ε.symm i)) := fun j => by simpa [f1] using t2 i (ε j)
  have un : ∀ (g : T.G) {F : m.κ → _} {w}, (∀ j, τ (T.ρ g⁻¹ (m.z j)) = F j * w) → IsUnit w := fun g F w r => by
    obtain ⟨J, u, -⟩ := m.core_arithmetic_eq_lem_19028 (g • y)
    rw [map_mul, ev, ← matrix_linear_eq_lem_3254.2.2.1, r, map_mul] at u
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (right_ne_zero_of_mul (left_ne_zero_of_mul u)).isUnit
  obtain ⟨w, hw⟩ := un _ linear_recurrence_eq_lem_486
  obtain ⟨t, ht⟩ := IsMvpolyPolyCardExistsPred10 _ mvpoly_poly_eq_zero_lem_82
  rw [hδ]
  refine core_arithmetic_mem_lem_86 D C p _ _ _ X γ c ?_
  rw [← core_arithmetic_eq_lem_4192, ← hg, ← o.eqv]
  refine cont_eq_zero_lem.core_arithmetic_eq_lem_25010 1 (T.ρ δ⁻¹) _ I (τ.comp (T.ρ g'⁻¹)) (fun x f => by rw [one_smul, ev]) ⟨mvpoly_poly_eq_zero_lem_82, ?_, fun f => (matrix_linear_eq_lem_3254.2.2.1 _).trans (ev _ _ _).symm,
    fun b => by rw [ev, schemesCurvesDef_654]; exact (congrArg τ (schemesCurvesDef_654 _)).trans (matrix_linear_eq_lem_3254.2.2.2 b)⟩ ⟨τ (m.z (ε.symm i)) ^ p * w⁻¹.1, t,
    ((un 1 (by simpa using linear_recurrence_eq_lem_500)).pow p).mul w⁻¹.isUnit, ht, fun j a => ?_⟩
  · simpa only [SchemesCurvesNs.complexAnalyticDef_2, ev, map_mul, schemesCurvesDef_654, supp_coeff_eq_lem_2, m.matrixLinearDef_602 I _ coreArithmeticDef_2634] using matrix_linear_eq_lem_3254.2.1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (l (f (ε j)))
  have : τ (m.z (ε.symm i)) ^ p * w⁻¹.1 * τ (T.ρ g'⁻¹ (T.ρ δ⁻¹ (m.z j))) - τ (T.ρ g'⁻¹ (m.z j)) ^ p =
      MvPowerSeries.C (p : ℂ) * (τ (m.z (ε.symm i) ^ p) * Θ r) := by
    rw [← AlgEquiv.mul_apply, ← map_mul T.ρ, ← _root_.mul_inv_rev, linear_recurrence_eq_lem_486, ← hw, schemesCurvesDef_654, linear_recurrence_eq_lem_500 j, eq_add_of_sub_eq hr, map_add, map_mul, map_pow, map_pow,
      map_natCast, map_natCast]
    linear_combination τ (m.z (ε.symm i)) ^ p * (p * Θ r + Θ (f (ε j)) ^ p) * w.inv_mul
  refine (congrArg (fun F => e.v.V.valuation (MvPowerSeries.coeff a F)) this).trans_lt ?_
  rw [MvPowerSeries.coeff_C_mul, map_mul]
  exact (mul_le_of_le_one_right' ((e.v.V.valuation_le_one_iff _).2 (polynomial_rings_eq_lem_476 ((inj y).2 I τ matrix_linear_eq_lem_3254
    ⟨_, pow_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) p⟩) (t1 r).1 a))).trans_lt e.v.lt

theorem polynomial_rings_prop_lem_700 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (norm_integral_eq_of_measurable_lem : SchemesCurvesNs588.IsIdealPrimeInjExistsPred2) (sec : SchemesCurvesNs588.IsMatrixEventuallyPred2) (inj : SchemesCurvesNs.AbsStruct34) (schemes_curves_eq_lem_2158 : IsIdealDetEqPred) (schemes_curves_eq_lem_4022 : IsIdealDetExistsPred) (core_arithmetic_eq_lem_13380 : IsSchemesCurvesMemPred24)
    (core_arithmetic_mem_lem_86 : IsSchemesCurvesMemPred14) (abelian_heights_le_lem_94 : IsAbsExistsPred366) (det_exists_lem_50 : IsMvpolyPolyExistsPred230) (ind : ComplexAnalyticStruct) (polynomial_rings_prop_lem_342 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) (polynomial_rings_ne_zero_of_matrix_abs_lem : PureShimuraBounds.M.IsArtinGaloisExistsPred476 ℱ) : PureShimuraBounds.M.IsMvpolyPolyIffPred12 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  intro D 𝔱 T o m x R combinatoricsGraphDef_40 z₀ _ ε _ s l H μ N K 𝒢 sh matrix_linear_le_lem_2338 p hp n₀ v r m₀ δ g 𝒜 F
  have b := combinatoricsGraphDef_40.2.1
  have is := z₀.is
  let h_step_hyp_42346 : PolynomialRingsNs1658 := ⟨s, l, H, μ, sh.2.1, sh.1.symm, sh.2.2⟩
  obtain ⟨d, δ₀, dl, h₀, f₀, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem D _ 𝔱 R combinatoricsGraphDef_40
  replace polynomial_rings_prop_lem_342 := (polynomial_rings_prop_lem_342 D _ 3 T o m R z₀).2
  rw [sh.1] at matrix_linear_le_lem_2338
  obtain ⟨c, cl, -, inc⟩ := polynomial_rings_eq_lem_5956 diffOnDiffProdDef _ _ H sh.2.1 R combinatoricsGraphDef_40.1.1 matrix_linear_le_lem_2338
  have k := mvpolyPolyDef_32 SchemesCurvesNs588.polynomial_rings_eq_lem_72 SchemesCurvesNs588.polynomial_rings_eq_of_mvpoly_poly_lem_4 SchemesCurvesNs588.artinGaloisDef_1108
  have mor := SchemesCurvesNs588.schemes_curves_eq_lem_3020
  have can := SchemesCurvesNs588.matrix_linear_eq_of_ideal_lem
  have ext := SchemesCurvesNs588.schemes_curves_eq_lem_1782
  have n : (¬ p ∣ d ∧ ℱ R < p) ∧ c + IsMvpolyPolyCardExistsPred10 k h_step_hyp_42346 + IsMvpolyPolyCardExistsPred10 SchemesCurvesNs588.matrix_norm_sum_eq_lem h_step_hyp_42346 + IsMvpolyPolyCardExistsPred10 mor h_step_hyp_42346 + IsMvpolyPolyCardExistsPred10 can h_step_hyp_42346 + IsMvpolyPolyCardExistsPred10 ext h_step_hyp_42346 < p := by
    have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
    have := diffOnDiffProdDef.mul (ℱ R) (a := 99) (c := ℱ R)
    have := (PureShimuraBounds.MatrixLinearNs1452.det_card_le_of_matrix_lem sh.2.1 matrix_linear_le_lem_2338 (PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_le_lem_5504 combinatoricsGraphDef_40.1.1)).trans (PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_le_lem_2242 diffOnDiffProdDef combinatoricsGraphDef_40.1.1)
    have : IsMvpolyPolyCardExistsPred10 k h_step_hyp_42346 ≤ _ := artin_galois_mem_lem_1034 _ (polynomial_rings_eq_lem_3654 _ _ H sh.2.1)
    have : IsMvpolyPolyCardExistsPred10 SchemesCurvesNs588.matrix_norm_sum_eq_lem h_step_hyp_42346 ≤ _ := artin_galois_mem_lem_1034 _ (SchemesCurvesNs588.polynomial_rings_eq_lem_906 _ _ H sh.2.1)
    have : IsMvpolyPolyCardExistsPred10 mor h_step_hyp_42346 ≤ _ := artin_galois_mem_lem_1034 _ (SchemesCurvesNs588.polynomial_rings_eq_lem_3680 _ _ H sh.2.1)
    have : IsMvpolyPolyCardExistsPred10 can h_step_hyp_42346 ≤ _ := artin_galois_mem_lem_1034 _ (SchemesCurvesNs588.polynomial_rings_eq_lem_7284 _ _ H sh.2.1)
    have : IsMvpolyPolyCardExistsPred10 ext h_step_hyp_42346 ≤ _ := artin_galois_mem_lem_1034 _ (SchemesCurvesNs588.polynomial_rings_eq_lem_4610 _ _ H sh.2.1)
    beta_reduce at cl
    exact ⟨⟨Nat.not_dvd_of_pos_of_lt h₀.1 (by omega), by omega⟩, by omega⟩
  obtain ⟨u, -, matrixDetDef_36⟩ := g.matrix_linear_prop_of_prime_lem_26.2
  have core_arithmetic_eq_lem_482 : v.IsValLtPred4 u.σ := fun a h => by
    have := (u.fr a).2 ((matrixDetDef_36 a).1 h)
    by_cases z : u.σ a - a ^ p = 0
    · simp [z]
    rwa [← not_le, ← inv_le_one₀ (u.ν.pos z), ← map_inv₀, ← matrixDetDef_36, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).2 z), not_le] at this
  obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := g.prod_mem_of_submodule_lem_12.polynomial_rings_prop_of_mvpoly_poly_lem_702.2
  obtain ⟨a₀, m₀', x₀, E₀, h_eq_hyp_7248⟩ := F.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
  let e : _ → AbelianHeightsNs16 (S.C D) p := fun G => ⟨h_step_hyp_42346, v, _, 𝔱, _, r, _, N, K, 𝒢, 𝒜, F.toPolynomialRingsNs176, g.core_arithmetic_eq_of_prime_lem_4.1, g.prod_mem_of_submodule_lem_12.toMatrixLinearNs30,
    ⟨.of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero), g.matrix_linear_prop_of_prime_lem_26.1⟩, u.σ, (u.σ.toRingHom.comp v.V.subtype).codRestrict v.V fun a =>
      (matrixDetDef_36 _).2 ((u.fr _).1.trans_le ((matrixDetDef_36 _).1 a.2)), ⟨core_arithmetic_eq_lem_482, fun _ => rfl⟩, a₀, x₀, E₀, ⟨m₀', h_eq_hyp_7248⟩, G, use k (by omega), norm_integral_eq_of_measurable_lem, mor, can,
    by omega, by omega, by omega⟩
  have st := fun β h => (g.cont_eq_zero_lem.artin_galois_exists_of_submodule_lem β h).imp_left (pow_one p ▸ · : _ → ArtinGaloisNs3002 D D p β)
  have hd := (st _ ⟨1, one_mem _, 1, one_mem _, by rw [show matrixMatrixDef_106 _ = _ from coprime_exists_lem_22, one_mul, mul_one]⟩).1
  obtain ⟨fx, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem p v _ _ hp.out n.1.1 g.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274
  obtain ⟨E', G, o', q, h_eq_hyp_3632⟩ := det_exists_of_coprime_lem (e := e 0) (hp.out.coprime_iff_not_dvd.2 n.1.1).symm h₀ f₀ hd fun k w =>
    core_arithmetic_eq_lem_10070 (e := e 0) v.V ▸ polynomial_rings_ne_zero_of_matrix_abs_lem s E₀ k (a₀.fr _ _ _ h_eq_hyp_7248).2.1 w
  obtain ⟨absMeasurableDef, IsNormAbsLtPred⟩ := coprime_exists_lem_4 (e := e G) abelian_heights_le_lem_94 hd fx o' q
  obtain ⟨j, h, h1, h2, h3⟩ := g.cont_eq_zero_lem.one
  obtain ⟨j', h', h4, h5, core_arithmetic_eq_lem_23628⟩ := det_exists_lem_50 D _ p v r _ _ _ g.matrix_linear_prop_of_prime_lem_26.2 core_arithmetic_eq_lem_482 (g.prod_mem_of_submodule_lem_12.fix _ (.inl core_arithmetic_eq_lem_482)).1 g.prod_mem_of_submodule_lem_12.dense.1 j h h1 h2
  obtain ⟨κ, cr⟩ := F.prop_fld_1916
  refine ⟨_, convexMeasureDef_12 (e := e G) ⟨⟨ext, (by omega : IsMvpolyPolyCardExistsPred10 ext h_step_hyp_42346 < p)⟩, sec, schemes_curves_eq_lem_2158, schemes_curves_eq_lem_4022, IsNormAbsLtPred, h_eq_hyp_3632, fun a matrix_eq_lem_2602 i f co => ⟨_, F.IsAbsExistsPred156 a matrix_eq_lem_2602 i f co j' h' h4 h5, fun x y E w z =>
    (h3 y (core_arithmetic_eq_lem_23628 y (core_arithmetic_exists_lem_1170 (e := e G) co w z))).imp fun _ t => ⟨t.1, t.2.2⟩⟩, fun β w => ⟨(st β w).1, (st β w).2.1, ?_⟩⟩ (fun a matrix_eq_lem_2602 => ?_)
    core_arithmetic_eq_lem_13380 absMeasurableDef ind fun R k k' _ _ _ _ x x' g t => inc ⊤ R k k' x x' g ?_⟩
  · obtain ⟨γ, g1, γ', g2, rfl⟩ := w
    exact ⟨1, _, _, Nat.coprime_one_left p, core_arithmetic_eq_lem_25606 (matrix_linear_mem_lem_924 g1), matrix_linear_mem_lem_924 g2, by
      rw [mul_assoc, mul_assoc, show matrixMatrixDef_106 γ.1 * (submoduleDef_162 γ)⁻¹ = 1 from core_arithmetic_eq_lem_13728 (matrix_linear_mem_lem_924 g1), mul_one]; rfl⟩
  · obtain ⟨i, f, co, -⟩ := F.fn 3 a matrix_eq_lem_2602
    obtain ⟨B, _, ι, ArtinGaloisNs2186, ε', g', c1, c2, matrix_linear_eq_lem_12938⟩ := cr 3 1 _ g.cont_eq_zero_lem.artin_galois_exists_of_submodule_lem a matrix_eq_lem_2602 i f co
    exact ⟨i, f, B, _, ι, ArtinGaloisNs2186, g', κ, ε', co, c1, matrix_linear_eq_lem_12938 a matrix_eq_lem_2602 i f co, matrixMatrixDef_222 (e := e G) core_arithmetic_mem_lem_86 rfl is (fun x => (inj T m _ p g.matrix_linear_le_lem_224.tac_step_4 x).imp_right
      fun t I τ c a => (t I τ c a).1) (fun x => ((polynomial_rings_prop_lem_342 p hp.out n.1.2 v.V v.lt v.lt).2.1 x).1) g.cont_eq_zero_lem (g.matrix_linear_le_lem_224.IsMvpolyPolyCardExistsPred10 δ) matrix_eq_lem_2602 co (F.exp a matrix_eq_lem_2602 i f co) c2⟩
  · have := t.2
    exact SchemesCurvesNs588.val_eq_lem_256 (Ideal.mem_span_singleton_self _) (hp.out.coprime_factorial_of_lt (by omega)).symm

end PureShimura.MatrixLinearNs1010.N

