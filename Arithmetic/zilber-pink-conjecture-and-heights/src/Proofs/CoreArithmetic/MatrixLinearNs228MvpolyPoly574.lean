import Proofs.CoreArithmetic.MatrixLinearNs228CoeffEq692
import Proofs.ArtinGalois.MatrixLinearNs228ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs228
open PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832 MvPowerSeries IsLocalRing
open scoped Classical
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {y : T.X} {p : ℕ} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
  {φ : κ →+* κ} {Φ : LinearRecurrenceNs94 T} {t t' : m.A V ⊤ →+* PolynomialRingsNs8 T (matrix_linear_eq_lem_6312 V)}

variable (m) in
def mvpolyPolyDef_574 (w : coreArithmeticDef_1170 V) : m.A V ⊤ := ⟨_, m.matrix_linear_mem_lem_932 (c := w.1) w.2⟩
theorem IsMatrixLinearLePred72 {Ω : Type} [CommRing Ω] [Algebra (matrix_linear_eq_lem_6312 V) Ω] (β : m.A V ⊤ →+* Ω) (h : ∀ w, β (mvpolyPolyDef_574 m w) = algebraMap _ Ω (residue _ w)) (c : Ω) :
    c ∈ Algebra.adjoin (matrix_linear_eq_lem_6312 V) (.range fun i => β (zmodZmodDef_140 m V i)) ↔ ∃ a, β a = c := by
  refine ⟨fun q => Algebra.adjoin_le (S := ⟨β.range.toSubsemiring, fun r => (residue_surjective r).elim fun w e =>
    ⟨_, (h w).trans (congrArg _ e)⟩⟩) (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩) q, ?_⟩
  rintro ⟨a, rfl⟩
  obtain ⟨b, q, e⟩ := m.core_arithmetic_le_lem_2526 (S := ((Algebra.adjoin (matrix_linear_eq_lem_6312 V) (.range fun i => β (zmodZmodDef_140 m V i))).toSubring.comap β).map (m.A V ⊤).subtype)
    (fun c o => ⟨mvpolyPolyDef_574 m ⟨c, o⟩, show β _ ∈ Algebra.adjoin _ _ from (h _).symm ▸ Subalgebra.algebraMap_mem _ _, rfl⟩)
    (fun i => ⟨zmodZmodDef_140 m V i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ q
variable (τ r φ Φ t t') in
structure CoreArithmeticNs3580 : Prop where
  co : ∀ a μ, coeff μ (t a) = zmodZmodDef V (coeff μ (τ a.1)) ∧ coeff μ (t' a) = zmodZmodDef V (coeff μ (τ (Φ a.1)))
  matrix_linear_mem_lem_2394 : ∀ a : m.A V ⊤, τ a.1 ∈ matrixLinearDef_810 V _ ∧ τ (Φ a.1) ∈ matrixLinearDef_810 V _
  ker : ∀ a, r a = 0 ↔ t a = 0
  rel : ∀ a b c d, φ (r a) * r b = φ (r c) * r d ↔ t' a * t b = t' c * t d
  int : ∀ a, IsIntegral (m.A V ⊤) (Φ.symm a.1) → (φ.comp r).IsIntegralElem (r a)
theorem artin_galois_exists_lem_598 (mvpolyPolyAbsDef_78 : AbsStruct34) (core_arithmetic_eq_lem_17954 : IsCoeffLePred20) (G : ArtinGaloisNs636 m V p) (R : ConvexMeasureNs1340 r) (c : IsMvpolyPolyPropPred34 m V y I τ) (q : m.WittSubspaceNs42 AlgebraicNumbers y) (k : SchemesCurvesNs522 Φ r r φ τ) :
    ∃ t t', CoreArithmeticNs3580 τ r φ Φ t t' := by
  have i := (mvpolyPolyAbsDef_78 T m V p G y).2 I τ c
  let o := ((τ : T.R →+* PolynomialRingsNs8 T ℂ).comp (m.A V ⊤).subtype).codRestrict (matrixLinearDef_810 V _) fun a => matrix_linear_mem_lem_2394 core_arithmetic_eq_lem_17954 G c q (i a).1
  let ψ : T.R →+* PolynomialRingsNs8 T ℂ := (τ : T.R →+* PolynomialRingsNs8 T ℂ).comp (Φ : T.R →+* T.R)
  let o' := (ψ.comp (m.A V ⊤).subtype).codRestrict (matrixLinearDef_810 V _) fun a => matrix_linear_mem_lem_2394 core_arithmetic_eq_lem_17954 G c q (k a).1
  have z : ∀ a, r a = 0 ↔ matrixLinearDef_666 (o a) = 0 := fun a => (R.1 a).trans ((i a).2.symm.trans (core_arithmetic_eq_zero_lem_902 (o a)).symm)
  have j := IsFractionRing.injective (PolynomialRingsNs8 T (matrix_linear_eq_lem_6312 V)) (FractionRing (PolynomialRingsNs8 T (matrix_linear_eq_lem_6312 V)))
  generalize algebraMap (PolynomialRingsNs8 T (matrix_linear_eq_lem_6312 V)) (FractionRing (PolynomialRingsNs8 T (matrix_linear_eq_lem_6312 V))) = ι at j
  obtain ⟨θ, e⟩ := IsCoreArithmeticEqPred10 r R.2 (ι.comp (matrixLinearDef_666.comp o)) fun a => (z a).trans (map_eq_zero_iff ι j).symm
  have e' : ∀ a, θ (φ (r a)) = ι.comp (matrixLinearDef_666.comp o') a := fun a => (mvpoly_poly_exists_lem_126 R (φ (r a))).elim fun b ⟨d, n, u⟩ =>
    mul_right_cancel₀ ((map_ne_zero θ).2 n) (by
      have := (core_arithmetic_eq_zero_lem_902 (o' a * o d - o b)).2 (show CoreArithmeticNs3798 V (τ (Φ a.1) * τ d.1 - τ b.1) by
        simpa only [map_sub, map_mul] using (k a).2 b d u)
      rw [map_sub, map_mul, sub_eq_zero] at this
      rw [← map_mul, u, e, e]
      exact (congrArg ι this.symm).trans (map_mul ι _ _))
  refine ⟨matrixLinearDef_666.comp o, matrixLinearDef_666.comp o', fun a μ => ⟨coeff_iff_lem_88 _ μ, coeff_iff_lem_88 _ μ⟩, fun a => ⟨(o a).2, (o' a).2⟩, z, fun a b c d => by
    rw [← θ.injective.eq_iff, ← j.eq_iff, map_mul, map_mul, map_mul, map_mul, e, e, e', e']; rfl,
    fun a ⟨P, u, v⟩ => ⟨P, u, θ.injective ?_⟩⟩
  rw [Polynomial.hom_eval₂, e, show θ.comp (φ.comp r) = (ι.comp matrixLinearDef_666).comp o' from RingHom.ext e', map_zero]
  refine (Polynomial.hom_eval₂ P o' (ι.comp matrixLinearDef_666) (o a)).symm.trans ((congrArg _ (Subtype.ext ((Polynomial.hom_eval₂ P o' (matrixLinearDef_810 V _).subtype
    (o a)).trans ?_))).trans (map_zero _))
  have := (Polynomial.hom_eval₂ P _ ψ _).symm.trans ((congrArg ψ v).trans (map_zero ψ))
  rwa [show ψ (Φ.symm a.1) = τ a.1 from congrArg τ (Φ.apply_symm_apply _)] at this
theorem CoreArithmeticNs3580.witt_subspace_eq_lem_6 (h : CoreArithmeticNs3580 τ r φ Φ t t') {a : m.A V ⊤} {H} (e : τ a.1 = map (matrixLinearDef_888 V) H) : t a = map (residue _) H :=
  MvPowerSeries.ext fun μ => (h.co a μ).1.trans ((congrArg (zmodZmodDef V <| coeff μ ·) e).trans (matrix_linear_iff_lem_218 _))
theorem CoreArithmeticNs3580.core_arithmetic_le_lem (h : CoreArithmeticNs3580 τ r φ Φ t t') (w : coreArithmeticDef_1170 V) : t (mvpolyPolyDef_574 m w) = C (residue _ w) :=
  (h.witt_subspace_eq_lem_6 (H := C w) ((τ.commutes w.1).trans (map_C (matrixLinearDef_888 V) w).symm)).trans (map_C _ _)
theorem CoreArithmeticNs3580.complex_analytic_eq_lem_4 (h : CoreArithmeticNs3580 τ r φ Φ t t') (c : IsMvpolyPolyPropPred34 m V y I τ) (q : m.WittSubspaceNs42 AlgebraicNumbers y) (b) : ∃ a, t (zmodZmodDef_140 m V (I b)) = C a + X b :=
  (val_mem_lem_70 q (c.1.1 (I b))).elim fun w e => ⟨_, (h.witt_subspace_eq_lem_6 (H := C w + X b) ((c.2.2.2 b).trans (by rw [map_add, map_C, map_X, e]))).trans
    (by rw [map_add, map_C, map_X])⟩
theorem CoreArithmeticNs3580.deriv_sum_eq_of_coeff_lem (h : CoreArithmeticNs3580 τ r φ Φ t t') (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V y I τ) (q : m.WittSubspaceNs42 AlgebraicNumbers y) (δ : m.A V ⊤ →+ matrix_linear_eq_lem_6312 V)
    (l : ∀ f g, δ (f * g) = constantCoeff (t f) * δ g + constantCoeff (t g) * δ f) (z : ∀ w, δ (mvpolyPolyDef_574 m w) = 0) (f : m.A V ⊤) :
    δ f = ∑ b, δ (zmodZmodDef_140 m V (I b)) * coeff (.single b 1) (t f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  let _ := Module.compHom (matrix_linear_eq_lem_6312 V) (constantCoeff.comp t)
  obtain ⟨N, s⟩ := (submoduleDef_8 T m V p G d e I (matrix_linear_eq_lem_6312 V)).2 (.mk' (fun f => δ f - ∑ b, δ (zmodZmodDef_140 m V (I b)) * coeff (.single b 1) (t f)) fun f g => by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) (fun f g => by
      change _ = constantCoeff (t f) * _ + constantCoeff (t g) * _
      simp only [AddMonoidHom.mk'_apply, l, map_mul, coreArithmeticDef_42, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum]
      ring) (by
      rintro ⟨_, k⟩ (⟨w, ⟨o, -⟩, rfl⟩ | ⟨b, rfl⟩)
      · change δ (mvpolyPolyDef_574 m ⟨w, o⟩) - ∑ b, _ * coeff _ (t (mvpolyPolyDef_574 m ⟨w, o⟩)) = 0
        simp [z, h.core_arithmetic_le_lem, coeff_C]
      · change δ (zmodZmodDef_140 m V (I b)) - ∑ b', _ * coeff _ (t (zmodZmodDef_140 m V (I b))) = 0
        obtain ⟨a, o⟩ := h.complex_analytic_eq_lem_4 c q b
        simp only [o, IsCoreArithmeticLePred4]
        simp) f ⟨_, combinatorics_graph_mem_lem_292 G d I⟩ rfl
  refine sub_eq_zero.1 ((mul_eq_zero.1 (show constantCoeff (t (_ ^ N)) * (_ - _) = 0 from s)).resolve_left ?_)
  rw [map_pow, map_pow]
  exact pow_ne_zero N fun o => u.not_lt (c.2.2.1 _ ▸ (schemes_curves_finite_of_scheme_lem (coeff_iff_lem_22.1 (h.matrix_linear_mem_lem_2394 _).1 0)).1 ((h.co _ 0).1.symm.trans o))
theorem CoreArithmeticNs3580.matrixDef_8 (h : CoreArithmeticNs3580 τ r φ Φ t t') (G : ArtinGaloisNs636 m V p) (R : ConvexMeasureNs1340 r) (c : IsMvpolyPolyPropPred34 m V y I τ) (q : m.WittSubspaceNs42 AlgebraicNumbers y) (a : m.A V ⊤) :
    ∃ e d, constantCoeff (t e) ≠ 0 ∧ t' a * t e = t' 1 * t d := by
  have g := IsMatrixLinearLePred72 t h.core_arithmetic_le_lem
  have := Algebra.FiniteType.adjoin_of_finite (R := matrix_linear_eq_lem_6312 V) (Set.finite_range fun i => t (zmodZmodDef_140 m V i))
  have := Algebra.FiniteType.isNoetherianRing (matrix_linear_eq_lem_6312 V) (Algebra.adjoin (matrix_linear_eq_lem_6312 V) (.range fun i => t (zmodZmodDef_140 m V i)))
  obtain ⟨b, d, n, u⟩ := mvpoly_poly_exists_lem_126 R (φ (r a))
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_exists_lem_130 (F := t' a) _ (fun b => (h.complex_analytic_eq_lem_4 c q b).elim fun s o => eq_sub_of_add_eq' o.symm ▸
    sub_mem ((g _).2 ⟨_, rfl⟩) (Subalgebra.algebraMap_mem _ s)) (fun μ l z f o => by
      obtain ⟨f, rfl⟩ := (g f).1 o
      have k : ∀ s, μ (C s) = 0 := fun s => by
        rw [← mul_one (C s), ← smul_eq_C_mul, map_smul, show μ 1 = 0 by simpa using l 1 (one_mem _) 1 (one_mem _), smul_zero]
      exact (h.deriv_sum_eq_of_coeff_lem G c q (μ.toAddMonoidHom.comp t) (fun f f' => (congrArg μ (map_mul t f f')).trans (l _ ((g _).2 ⟨_, rfl⟩) _ ((g _).2 ⟨_, rfl⟩)))
        (fun w => (congrArg μ (h.core_arithmetic_le_lem w)).trans (k _)) f).trans (Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left ((h.complex_analytic_eq_lem_4 c q b).elim
          fun s o => (congrArg μ o).trans (by rw [map_add, k, z, add_zero])) _)) ((g _).2 ⟨d, rfl⟩) (mt (h.ker d).2 n)
    ((g _).2 ⟨b, by simpa [mul_comm] using ((h.rel a d 1 b).1 (by simpa using u)).symm⟩)
  obtain ⟨e, rfl⟩ := (g _).1 e1
  obtain ⟨d, o⟩ := (g _).1 matrix_linear_eq_lem_9940
  exact ⟨e, d, e2, by rw [map_one, one_mul, o, mul_comm]⟩

theorem core_arithmetic_eq_lem_12730 (mvpolyPolyAbsDef_78 : AbsStruct34) (core_arithmetic_eq_lem_17954 : IsCoeffLePred20) (measurableDef_2 : IsIdealExistsPred8) (eg : IsArtinGaloisExistsPred132) (core_arithmetic_eq_lem_10620 : IsCoeffValLtPred) (nm : SchemesCurvesNs.MatrixLinearNs2598) : IsCoreArithmeticExistsPred392 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' x s δ Φ φ Δ polynomial_rings_iff_lem_218 IsMvpolyPolyCoeffNeZeroPred abs_ne_zero_lem_140 le IsNormAbsLtPred
  refine or_iff_not_imp_left.2 fun nd => ?_
  have pt := polynomial_rings_iff_lem_218.fix.1
  obtain ⟨I, τ, c⟩ := (mvpolyPolyAbsDef_78 T m V p G x).1 pt
  obtain ⟨j, f, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ : ∃ j, ∃ f ∈ m.B V ⊥, T.PolynomialRingsNs64 j f ∧ (∀ y I τ, IsMvpolyPolyPropPred34 m V y I τ → PolynomialRingsNs1006 V (τ f)) ∧ PolynomialRingsNs2168 V Δ x f ∧
      ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1 :=
    by_contra fun n => nd (core_arithmetic_eq_lem_10620 T m V p G Δ x I τ abs_ne_zero_lem_140 c fun j f a b d e => by_contra fun o => n ⟨j, f, a, b, d, e, o⟩)
  obtain ⟨i, ja⟩ := mvpolyPolyMatrixDef_120 G polynomial_rings_iff_lem_218 c f2 (linear_recurrence_eq_lem_228 _ _ _ c) (by simpa using linear_recurrence_eq_lem_836 1 (one_mem _) 1 (map_one _)) linear_recurrence_eq_lem_360
  have pf := polynomial_rings_iff_lem_218.pf i
  have fx := (polynomial_rings_iff_lem_218.fix.2 i).1
  have IsNormAbsLtPred := IsNormAbsLtPred i
  refine ⟨i, ?_⟩
  generalize δ i = g, s i = s, Φ i = Φ, φ i = φ at pf fx IsNormAbsLtPred ja ⊢
  have := Fact.mk G.1
  obtain ⟨_, _, _, -, tac_step_4⟩ := G.2
  obtain ⟨_, _⟩ := zmod_eq_of_prime_val_lem tac_step_4.polynomial_rings_eq_zero_of_inj_lem_4.1
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) (matrix_linear_eq_lem_6312 V)).injective p
  let un : (coreArithmeticDef_1170 V)ˣ →* ℂˣ := Units.map (matrixLinearDef_888 V)
  have val_iff_lem_340 : ∀ t, V.valuation (un t).1 = 1 := fun t => ((V.valuation_le_one_iff _).2 t.1.2).eq_of_not_lt
    (mt (val_lt_of_mvpoly_poly_lem_10 t.1).2 (t.isUnit.map (residue _)).ne_zero)
  have complexAnalyticDef_58 : ∀ t y i, T.ev (un t • y) (m.z i) = matrixLinearDef_888 V t.1 * T.ev y (m.z i) := fun t y i => (m.matrix_linear_mem_lem_1776 i _ y).trans (congrArg (· * _) (pow_one _))
  have P : ∀ t, ∀ η ∈ Δ, m.ArtinGaloisNs1088 V (un t • η • x) ∧ m.WittSubspaceNs42 AlgebraicNumbers (un t • η • x) := fun t η a =>
    ⟨convex_measure_eq_lem_1706 (val_iff_lem_340 t) (((abs_ne_zero_lem_140 η a).1.2 x).2 pt), fun i => (complexAnalyticDef_58 t _ i).symm ▸ mul_mem t.1.1.2 (convex_measure_prop_of_zmod_lem_308 IsMvpolyPolyCoeffNeZeroPred η i)⟩
  have gy : ∀ t η, s • g • un t • η • x = un t • (g * η * g⁻¹) • x := fun t η => by rw [T.polynomialRingsDef_124, smul_comm, artin_galois_eq_lem_976 fx]
  choose E hE using fun t η a => matrixLinearDef_284 ((T.ev (un t • η • x) : T.R →+* ℂ).comp (integralClosure (m.A V ⊤) T.R).val.toRingHom)
    fun f => val_mem_lem_70 (P t η a).2 (m.matrix_linear_mem_lem_264 _ V (m.artin_galois_mem_lem_456 (P t η a).1.1) f.2)
  let 𝒢 := {a : (coreArithmeticDef_1170 V)ˣ × T.G // a.2 ∈ Δ ∧ g * a.2 * g⁻¹ ∈ Δ}
  obtain ⟨α, hα⟩ : ∃ α : m.A V ⊤ →+* 𝒢 → matrix_linear_eq_lem_6312 V, ∀ b a, α b a = zmodZmodDef V (T.ev (un a.1.1 • a.1.2 • x) b.1) :=
    ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.1).comp (algebraMap _ _), fun _ _ => hE _ _ _ _⟩
  obtain ⟨β, hβ, it⟩ : ∃ β : m.A V ⊤ →+* 𝒢 → matrix_linear_eq_lem_6312 V, (∀ b a, β b a = zmodZmodDef V (T.ev (un a.1.1 • (g * a.1.2 * g⁻¹) • x) b.1)) ∧
      ∀ i, β.IsIntegralElem (α (zmodZmodDef_140 m V i)) := ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2).comp (algebraMap _ _), fun _ _ => hE _ _ _ _,
    fun i => by
      convert RingHom.IsIntegralElem.map (integralClosure.isIntegral ⟨_, pf.int i⟩) (RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2) using 1
      exact funext fun a => (hα _ a).trans ((hE _ _ _ _).trans (congrArg (zmodZmodDef V) (show T.ev _ (Φ.symm _) = _ by
        rw [← gy, ← pf.pb, Φ.apply_symm_apply]; rfl))).symm⟩
  have matrix_deriv_coeff_eq_lem : ∀ w, α (mvpolyPolyDef_574 m w) = algebraMap _ _ (residue _ w) := fun w => funext fun a =>
    (hα _ a).trans ((congrArg (zmodZmodDef V) (AlgHom.commutes _ _)).trans (matrix_linear_iff_lem_218 w))
  have mvpoly_poly_tot_deg_exists_lem_18 := IsMatrixLinearLePred72 α matrix_deriv_coeff_eq_lem
  have IsCoreArithmeticEqPred2272 := IsMatrixLinearLePred72 β fun w => funext fun a => (hβ _ a).trans ((congrArg (zmodZmodDef V) (AlgHom.commutes _ _)).trans (matrix_linear_iff_lem_218 w))
  have IsSchemesCurvesNeZeroPred10 : ∀ t, ∀ η ∈ Δ, ∀ t' i, zmodZmodDef V (T.ev (un (t' * t) • η • x) (m.z i)) = residue _ t'.1 * zmodZmodDef V (T.ev (un t • η • x) (m.z i)) :=
    fun t η a t' i => (val_mem_lem_70 (P t η a).2 ((P t η a).1.1 i)).elim fun w e => by rw [map_mul, mul_smul, complexAnalyticDef_58, ← e, ← map_mul, matrix_linear_iff_lem_218, matrix_linear_iff_lem_218, map_mul]
  have convexMeasureDef_636 : ∀ t η, ∀ γ ∈ m.Γ, ∀ b : m.A V ⊤, T.ev (un t • (γ * η) • x) b.1 = T.ev (un t • η • x) b.1 := fun t η γ a b => by
    rw [mul_smul, ← T.polynomialRingsDef_124, artin_galois_eventually_lem_22 a (m.artin_galois_mem_lem_1256 b.2)]
  have D : ∀ a : 𝒢, ∃ I τ t t', IsMvpolyPolyPropPred34 m V (un a.1.1 • a.1.2 • x) I τ ∧ CoreArithmeticNs3580 τ r φ Φ t t' ∧
      ∀ b, constantCoeff (t b) = α b a ∧ constantCoeff (t' b) = β b a := fun a => by
    obtain ⟨I, τ, c⟩ := (mvpolyPolyAbsDef_78 T m V p G _).1 (P a.1.1 _ a.2.1).1
    obtain ⟨t, t', d⟩ := artin_galois_exists_lem_598 mvpolyPolyAbsDef_78 core_arithmetic_eq_lem_17954 G R c (P _ _ a.2.1).2 (val_eq_lem_62 pf c ((gy _ _).symm ▸ (P _ _ a.2.2).1))
    exact ⟨I, τ, t, t', c, d, fun b => ⟨(d.co b 0).1.trans ((congrArg (zmodZmodDef V) (c.2.2.1 _)).trans (hα b a).symm),
      (d.co b 0).2.trans ((congrArg (zmodZmodDef V) ((c.2.2.1 _).trans ((pf.pb _ _).trans (by rw [gy])))).trans (hβ b a).symm)⟩⟩
  have tr : ∀ a b c d, φ (r a) * r b = φ (r c) * r d → β a * α b = β c * α d := fun a b c d e => funext fun y => by
    obtain ⟨_, _, t, t', -, h, k⟩ := D y
    simpa only [map_mul, k, Pi.mul_apply] using congrArg constantCoeff ((h.rel a b c d).1 e)
  obtain ⟨C, hC⟩ : ∃ C, C = Algebra.adjoin (matrix_linear_eq_lem_6312 V) (.range fun i => β (zmodZmodDef_140 m V i)) := ⟨_, rfl⟩
  rw [← hC] at IsCoreArithmeticEqPred2272
  have matrix_linear_eq_of_matrix_lem_1332 : ∀ i, IsIntegral C (α (zmodZmodDef_140 m V i)) := fun i => (it i).elim fun Q q =>
    ⟨Q.map (β.codRestrict C fun a => (IsCoreArithmeticEqPred2272 _).2 ⟨a, rfl⟩), q.1.map _, (Polynomial.eval₂_map _ _ _).trans q.2⟩
  have : Algebra.FiniteType (matrix_linear_eq_lem_6312 V) C := hC ▸ Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have := Algebra.FiniteType.isNoetherianRing (matrix_linear_eq_lem_6312 V) C
  have sum_mem_of_ideal_lem_10 : ∀ (a : 𝒢) i, ∃ e ∈ C, e a ≠ 0 ∧ e * α (zmodZmodDef_140 m V i) ^ p ∈ C := fun a i => by
    obtain ⟨_, _, t, t', -, h, -⟩ := D a
    obtain ⟨b, e⟩ := pf.ins.1 (r (zmodZmodDef_140 m V i))
    obtain ⟨I', _, -, ⟨d, d1, d2⟩, -⟩ := (mvpolyPolyAbsDef_78 T m V p G _).1 (P a.1.1 _ a.2.2).1
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : r.IsIntegralElem b := RingHom.IsIntegralElem.of_map φ.injective
      (e ▸ @IsIntegral.pow _ _ _ _ (φ.comp r).toAlgebra _ (h.int _ (pf.int i)) p)
    obtain ⟨N, u, o⟩ := nm T m m' V p κ κ' r r' G G' R R' d d1 I' ⟨_, combinatorics_graph_mem_lem_292 G d I'⟩ rfl b fun O o _ _ =>
      (IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O b from ⟨Q.map (r.codRestrict O o), witt_subspace_eq_lem_336.map _,
        (Polynomial.eval₂_map _ _ _).trans core_arithmetic_exists_lem_182⟩)).elim fun w e => e ▸ w.2
    refine ⟨β (⟨_, combinatorics_graph_mem_lem_292 G d I'⟩ ^ (N + 1)), (IsCoreArithmeticEqPred2272 _).2 ⟨_, rfl⟩, ?_, (IsCoreArithmeticEqPred2272 _).2 ⟨u, ?_⟩⟩
    · rw [map_pow]
      exact pow_ne_zero _ fun z => d2.not_lt ((schemes_curves_finite_of_scheme_lem (val_mem_lem_70 (P _ _ a.2.2).2 ((V.valuation_le_one_iff _).1 d2.le))).1 ((hβ _ a).symm.trans z))
    · rw [← map_pow α, tr _ _ u 1 (by rw [map_one, mul_one, ← o, map_mul, e, map_pow r, map_pow r]), map_one, mul_one]
  have core_arithmetic_iff_lem_206 : ∀ η (h : η ∈ Δ ∧ g * η * g⁻¹ ∈ Δ) i, ∃ e ∈ C, e (⟨(1, η), h⟩ : 𝒢) ≠ 0 ∧ e * α (zmodZmodDef_140 m V i) ∈ C := fun η h =>
    matrix_linear_mem_of_ideal_submodule_lem_2 p C _ (Pi.evalAlgHom (matrix_linear_eq_lem_6312 V) (fun _ => matrix_linear_eq_lem_6312 V) (⟨(1, η), h⟩ : 𝒢)) matrix_linear_eq_of_matrix_lem_1332 (sum_mem_of_ideal_lem_10 _) fun F μ l u lb z i => by
      obtain ⟨I', τ', t, t', c', d, k⟩ := D ⟨(1, η), h⟩
      have q := (P 1 η h.1).2
      have polynomial_rings_le_lem_80 : ∀ b, α b ∈ F := fun b => Algebra.adjoin_le (Set.range_subset_iff.2 u) ((mvpoly_poly_tot_deg_exists_lem_18 _).2 ⟨b, rfl⟩)
      have de : ∀ b, μ (α b) = ∑ n, μ (α (zmodZmodDef_140 m V (I' n))) * coeff (.single n 1) (t b) := d.deriv_sum_eq_of_coeff_lem G c' q (μ.toAddMonoidHom.comp α)
        (fun a b => (congrArg μ (map_mul α a b)).trans ((lb _ (polynomial_rings_le_lem_80 a) _ (polynomial_rings_le_lem_80 b)).trans (by rw [(k a).1, (k b).1]; rfl)))
        fun w => (congrArg μ (matrix_deriv_coeff_eq_lem w)).trans (z _ (C.algebraMap_mem _))
      choose w hw using fun n => residue_surjective (μ (α (zmodZmodDef_140 m V (I' n))))
      obtain ⟨v1, v2⟩ := coeff_eq_lem_142 c'.2.2 fun n => matrixLinearDef_888 V (w n)
      have matrix_linear_le_lem_2338 : ∀ f H, τ' f ∈ matrixLinearDef_810 V _ → (∀ ν, coeff ν H = zmodZmodDef V (coeff ν (τ' f))) → (V.valuation (absMeasurableDef τ' (fun n => matrixLinearDef_888 V (w n)) f) < 1 ↔
          ∑ n, μ (α (zmodZmodDef_140 m V (I' n))) * coeff (.single n 1) H = 0) := fun f H ⟨J, e⟩ o => by
        simp only [coeff_sum_eq_lem_22, o, ← e, coeff_map, matrix_linear_iff_lem_218, ← hw, ← map_mul, ← map_sum, val_lt_of_mvpoly_poly_lem_10]
      rw [map_one, one_smul] at c' v1 q
      refine (de _).trans ((matrix_linear_le_lem_2338 _ _ (d.matrix_linear_mem_lem_2394 (zmodZmodDef_140 m V i)).1 fun ν => (d.co _ ν).1).1 (polynomial_rings_eq_zero_of_inj_lem_4 mvpolyPolyAbsDef_78 measurableDef_2 eg G abs_ne_zero_lem_140 le IsMvpolyPolyCoeffNeZeroPred ⟨f1, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ c pf.pb fx ja h.1 h.2 c' v1
        (fun n => (v2 n).symm ▸ (w n).2) (fun b o n => (matrix_linear_le_lem_2338 _ _ (d.matrix_linear_mem_lem_2394 ⟨b, o⟩).1 fun ν => (d.co _ ν).1).2 ((de _).symm.trans ?_))
        (fun n => (matrix_linear_le_lem_2338 _ _ (d.matrix_linear_mem_lem_2394 (zmodZmodDef_140 m V n)).2 fun ν => (d.co _ ν).2).2 ?_) i))
      · rw [show α ⟨b, o⟩ = 0 from funext fun a => (hα _ a).trans ((schemes_curves_finite_of_scheme_lem (val_mem_lem_70 (P _ _ a.2.1).2 (m.artin_galois_mem_lem_456 (P _ _ a.2.1).1.1 b o))).2
          (n _ a.2.1 _ (val_iff_lem_340 _))), map_zero]
      · obtain ⟨e, b, e1, e2⟩ := d.matrixDef_8 G R c' q (zmodZmodDef_140 m V n)
        have := congrArg μ (tr _ _ _ _ ((d.rel _ _ _ _).2 e2))
        rw [map_one, one_mul] at this e2
        rw [lb _ (l ((IsCoreArithmeticEqPred2272 _).2 ⟨_, rfl⟩)) _ (polynomial_rings_le_lem_80 e), z _ ((IsCoreArithmeticEqPred2272 _).2 ⟨_, rfl⟩), mul_zero, add_zero, de b, de e, ← e2] at this
        simp only [coreArithmeticDef_42, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum] at this
        rw [(k _).2] at this
        exact (mul_eq_zero.1 (left_eq_add.1 this)).resolve_left e1
  obtain ⟨N, n0, h⟩ := polynomial_rings_eq_lem_4466 (p := p) (u := fun a i => α (zmodZmodDef_140 m V i) a) (u' := fun a i => β (zmodZmodDef_140 m V i) a) hC (Set.Subset.antisymm (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (IsNormAbsLtPred _ a.2.1).2
      have e : g * (g⁻¹ * (γ * a.1.2) * g) * g⁻¹ = γ * a.1.2 := by group
      exact ⟨⟨(a.1.1, _), d, e.symm ▸ mul_mem (le b) a.2.1⟩, funext fun i => by simp only [hα, hβ, e, convexMeasureDef_636 _ _ _ b]⟩) (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (IsNormAbsLtPred _ a.2.2).1
      exact ⟨⟨(a.1.1, _), mul_mem (le b) a.2.2, d⟩, funext fun i => by simp only [hα, hβ, convexMeasureDef_636 _ _ _ b]⟩)) (fun t z a => by
      obtain ⟨w, rfl⟩ := residue_surjective t
      obtain ⟨w, rfl⟩ := (residue_ne_zero_iff_isUnit w).1 z
      exact ⟨⟨(w * a.1.1, a.1.2), a.2⟩, funext fun i => (hα _ _).trans ((IsSchemesCurvesNeZeroPred10 _ _ a.2.1 w i).trans (congrArg (_ * ·) (hα (zmodZmodDef_140 m V i) a).symm)),
        funext fun i => (hβ _ _).trans ((IsSchemesCurvesNeZeroPred10 _ _ a.2.2 w i).trans (congrArg (_ * ·) (hβ (zmodZmodDef_140 m V i) a).symm))⟩) matrix_linear_eq_of_matrix_lem_1332
    fun a => ⟨⟨(1, a.1.2), a.2⟩, residue _ a.1.1⁻¹.1, (a.1.1⁻¹.isUnit.map (residue _)).ne_zero, funext fun i => (hβ _ _).trans
      ((inv_mul_cancel a.1.1 ▸ IsSchemesCurvesNeZeroPred10 _ _ a.2.2 a.1.1⁻¹ i).trans (congrArg (_ * ·) (hβ (zmodZmodDef_140 m V i) a).symm)), core_arithmetic_iff_lem_206 _ a.2⟩
  refine ⟨N, n0, fun η a k => ⟨((abs_ne_zero_lem_140 _ (k N).1).1.2 x).2 pt, ((abs_ne_zero_lem_140 _ (k 0).1).1.2 x).2 pt, fun b q => ?_⟩⟩
  have := h (fun n => ⟨(1, a n * η n), mul_mem (le (k n).2.1) (k n).1, (k n).2.2 ▸ (k (n + 1)).1⟩) fun n => funext fun i => by
    simp only [hα, hβ, convexMeasureDef_636 _ _ _ (k _).2.1, (k n).2.2]
  have q' := tac_step_4.core_arithmetic_eq_lem_90 (m.val_exists_lem_148.1 q).1 (m.val_exists_lem_148.1 q).2
  have := (hα _ _).symm.trans ((Algebra.adjoin_le (S := AlgHom.equalizer (Pi.evalAlgHom (matrix_linear_eq_lem_6312 V) (fun _ => matrix_linear_eq_lem_6312 V) _)
    (Pi.evalAlgHom (matrix_linear_eq_lem_6312 V) (fun _ => matrix_linear_eq_lem_6312 V) _)) (Set.range_subset_iff.2 (congrFun this)) ((mvpoly_poly_tot_deg_exists_lem_18 _).2 ⟨⟨b, q'⟩, rfl⟩)).trans (hα _ _))
  simp only [map_one, one_smul, mul_smul, artin_galois_eventually_lem_22 (k _).2.1 (m.val_exists_lem_148.1 q).1] at this
  exact (artin_galois_eq_of_prime_lem_52 (val_mem_lem_70 (convex_measure_prop_of_zmod_lem_308 IsMvpolyPolyCoeffNeZeroPred _) (MatrixLinearNs1644.val_lt_lem_84 (((abs_ne_zero_lem_140 _ (k N).1).1.2 x).2 pt).1 q))
    (val_mem_lem_70 (convex_measure_prop_of_zmod_lem_308 IsMvpolyPolyCoeffNeZeroPred _) (MatrixLinearNs1644.val_lt_lem_84 (((abs_ne_zero_lem_140 _ (k 0).1).1.2 x).2 pt).1 q))).1 this

end PureShimura.MatrixLinearNs228
