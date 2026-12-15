import Proofs.SchemesCurves.SchemesCurvesNs568CoreArithmeticExists
import Proofs.SchemesCurves.CMatrixLinearNs2678
set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.SchemesCurvesNs568
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 Subring ArtinGaloisNs530 Filter Topology IsLocalRing
open MatrixLinearNs2048 (MatrixLinearNs62 MatrixLinearNs1610 ArtinGaloisNs2926 CoreArithmeticNs1252)
open PureShimuraBounds.C (CoreArithmeticNs3620 CoreArithmeticNs2170 MatrixLinearNs2678 CoreArithmeticNs1386 IsSchemesCurvesExistsPred48)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {j : Fin W.n} {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} (A : W.SchemesCurvesNs726 H N)
include A
theorem schemes_curves_prop_of_ideal_prime_lem_6 (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (imp : DiffStruct) (pt : ArtinGaloisNs26) (conn : MatrixLinearNs2048.IsConvexMeasureExistsPred152) {R : Type} [CommRing R] [IsDomain R] {φ : W.S j →+* R} {g}
    (e : φ.Etale) (i : MatrixLinearNs62 (W.P j) W.𝒬 φ g) (q : Ideal R) (k : q.IsPrime) {R₀ n : ℕ} {υ : Fin n → R} {ζ : 𝓞 K} (matrix_linear_mem_lem_1776 : CoreArithmeticNs3620 R₀ ζ)
    (matrix_linear_ne_zero_lem_38 : ∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) {ρ : Option (Fin (C.r 3)) → W.S j}
    (matrix_linear_mem_lem_616 : ∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) (polynomialRingsDef_754 : CoreArithmeticNs2170 R₀ υ) (h_step_hyp_15942 : ∀ i, MatrixLinearNs2678 R₀ υ (φ (ρ i)))
    (h_norm_hyp_106 : ∀ b d a, (∀ k, d (φ ((W.P j).t k)) = if b = k then 1 else 0) → ArtinGaloisNs2926 (W.P j) φ g d a →
      (∀ i, MatrixLinearNs2678 R₀ υ (d (υ i))) ∧ ∀ i, MatrixLinearNs2678 R₀ υ (a i)) :
    ∃ (a : MatrixDetStruct4 C s K N) (φ' : _) (g' : _), (W.ArtinGaloisStruct394 a j φ' g' ∧ CoreArithmeticNs1386 R₀ a) ∧ ∃ q' : Ideal a.R, q'.IsPrime ∧ q'.comap φ' = q.comap φ := by
  obtain ⟨e0, ok, un, -, e1⟩ := A.measurableDef_2 j
  have complexAnalyticDef_58 := ((schemes_curves_eq_lem_1186 _ _ _ e0).2.2.2.1 R φ).1.2 e
  obtain ⟨⟨d, du⟩, d1⟩ := deriv_sum_eq_of_coeff_lem _ _ _ complexAnalyticDef_58
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := conn s _ R _ φ ok (matrix_det_eq_lem_296 un φ) g i.1
  choose a ha using fun b => (c1 (d b) (((deriv_sum_eq_of_coeff_lem _ _ _ e0).2 _ fun i j => (ok.dt i j).1).2 R φ
    ((d b).toLinearMap.toAddMonoidHom.comp φ.toAddMonoidHom) fun x y => (congrArg (d b) (map_mul φ x y)).trans
      (((d b).leibniz _ _).trans (congrArg _ (mul_comm _ _))))).exists
  have p1 := (pt D C s K W l H N A j).2.1
  have e2 := RingHom.Etale.stableUnderComposition _ _ (e1 (W.κ.codRestrict _ A.schemes_curves_mem_lem_20) fun _ => rfl) e
  rw [comp_eval₂Hom] at e2
  refine ⟨{
    R := R, dom := inferInstance, o := φ.comp (W.κ.codRestrict _ A.schemes_curves_mem_lem_20), t := φ ∘ (W.P j).t, d := d, dt := du, A := a
    un := map_natCast φ N ▸ (IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, (A.convex_measure_le_lem_3748.1 le_rfl).2.1⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map φ
    measurableDef_2 := e2
    polynomial_rings_eq_of_inj_lem_26 := fun b b' => congrFun (c2 _ _ _ _ (ha b) (ha b') ((d1 d du).1 b b'))
    sumDef_80 := matrix_linear_eq_lem_12938 d a ha (by rw [show (of fun i k => d i (φ ((W.P j).t k))) = 1 from Matrix.ext du, det_one]; exact isUnit_one)
    i := W.i j, f := fun l => φ ⟨_, A.schemes_curves_mem_lem_286 l⟩, eta := IsConvexMeasureLePred A schemes_curves_eq_lem_1186 e rfl
    ArtinGaloisNs2186 := fun x y E => W.ArtinGaloisNs1088 y (x.comp φ) ∧ E = g.map x * W.E j y
    polynomial_rings_prop_of_mvpoly_poly_lem_412 := (A.schemes_curves_exists_lem_312 j).imp fun T u => ⟨u.1, fun l m => (u.2 l (.inr m)).elim fun P q => (IsUnit.of_mul_eq_one
      (⟨_, core_arithmetic_le_lem_10 A.schemes_curves_mem_lem_20 A.schemes_curves_mem_lem_286 P⟩ * ⟨_, (A.convex_measure_le_lem_3748.1 le_rfl).2.2⟩) (Subtype.ext ((mul_assoc _ _ _).symm.trans ((congrArg (· * (W.h (W.i j) j 1)⁻¹)
        (show W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P = W.h (W.i j) j 1 by rw [ArtinGaloisNs530.h, q, eval₂_mul, eval₂_X] <;> rfl)).trans
        (mul_inv_cancel₀ (A.gen j).2.1))))).map φ⟩
    all := fun x => ⟨fun ⟨y, _, u, _⟩ c => (p1 _).1.1 ⟨y, u⟩ ⟨_, A.schemes_curves_mem_lem_20 c⟩ c rfl, fun u =>
      ((p1 (x.comp φ)).1.2 fun b c k => (Subtype.ext k : b = ⟨_, A.schemes_curves_mem_lem_20 c⟩) ▸ u c).imp fun _ k => ⟨_, k, rfl⟩⟩
    fr := ?_
    sum_eq_of_diff_lem := ?_ }, φ, g, ⟨⟨⟨e, i⟩, fun b => ⟨rfl, ha b⟩, fun _ _ _ => Iff.rfl⟩, n, υ, ζ, polynomialRingsDef_754, matrix_linear_mem_lem_1776,
      (congrArg (fun r => MatrixLinearNs2678 R₀ υ (φ r)) (Subtype.ext (matrix_linear_mem_lem_616 none))).mp (h_step_hyp_15942 none),
      fun l => (congrArg (fun r => MatrixLinearNs2678 R₀ υ (φ r)) (Subtype.ext (matrix_linear_mem_lem_616 (some l)))).mp (h_step_hyp_15942 (some l)),
      fun b => ⟨(matrix_linear_ne_zero_lem_38 b).imp fun _ h => congrArg φ (Subtype.ext h), h_norm_hyp_106 b _ _ (du b) (ha b)⟩⟩, q, k, rfl⟩
  · rintro x y _ ⟨u, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr j y _ u
    have t := A.complex_analytic_ne_zero_lem_72 u.convex_measure_mem_lem_12 u.le
    refine ⟨u.convex_measure_mem_lem_12, (f1 _ (core_arithmetic_exists_lem_2 i x)).1, fun l => (eq_div_iff t).1 ((u ⟨_, A.schemes_curves_mem_lem_286 l⟩).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.schemes_curves_le_lem_308 u.convex_measure_mem_lem_12 t l)), fun y' E' => ⟨?_, ?_⟩⟩
    · rintro ⟨u', rfl⟩
      obtain ⟨γ, m, rfl⟩ := ((p1 _).2 y y' u).1 u'
      exact ⟨γ, m, rfl, by rw [Matrix.mul_assoc, f2 γ m]⟩
    rintro ⟨γ, m, rfl, k⟩
    refine ⟨((p1 _).2 y _ u).2 ⟨γ, m, rfl⟩, ?_⟩
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) k
    simpa only [← f2 γ m, Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.matrix_linear_eq_lem_8980 γ).1,
      Matrix.mul_one] using this
  rintro x _ _ w ⟨u, rfl⟩ r rfl
  obtain ⟨ξ, rfl, h⟩ := sum_eq_of_diff_lem A deriv_sum_eq_of_coeff_lem imp e complexAnalyticDef_58 du ha u r
  exact ⟨ξ, fun z => g.map (ξ z) * W.E j (w z), rfl, rfl, h.mono fun z h => ⟨⟨h.1, rfl⟩, h.2⟩⟩
omit A

theorem schemes_curves_prop_lem_24 (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (imp : DiffStruct) (abs_exists_lem_488 : SchemesCurvesStruct180) (pt : ArtinGaloisNs26) (reg : LinIndepAbsStruct) (schemes_curves_eq_lem_220 : IsSchemesCurvesLePred34)
    (conn : MatrixLinearNs2048.IsConvexMeasureExistsPred152) : IsSchemesCurvesExistsPred48 := fun D C s K W l H N A R₀ ⟨_, ζ, matrix_linear_mem_lem_1776, z⟩ G => by
  have k : ∀ j (𝔪 : MaximalSpectrum (W.S j)), ∃ (a : MatrixDetStruct4 C s K N) (φ : _) (g : _), (W.ArtinGaloisStruct394 a j φ g ∧ CoreArithmeticNs1386 R₀ a) ∧
      ∃ q : Ideal a.R, q.IsPrime ∧ q.comap φ = 𝔪.asIdeal := fun j 𝔪 => by
    obtain ⟨matrix_linear_ne_zero_lem_38, ρ, matrix_linear_mem_lem_616, sl⟩ := z j
    obtain ⟨U, _, _, ι, g, n, υ, q, -, a, b, c, e, polynomialRingsDef_754, h_step_hyp_15942, h_norm_hyp_106⟩ := sl 𝔪.asIdeal 𝔪.isMaximal
      (by rw [Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 𝔪.isMaximal.ne_top)
    exact e ▸ schemes_curves_prop_of_ideal_prime_lem_6 A deriv_sum_eq_of_coeff_lem schemes_curves_eq_lem_1186 imp pt conn a b q c matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 polynomialRingsDef_754 h_step_hyp_15942 h_norm_hyp_106
  choose a φ g h1 h2 using k
  choose E hE using fun j => (polynomial_rings_iff_lem_290 _ _ (fun 𝔪 => (a j 𝔪).R) (φ j) fun 𝔪 => (h1 j 𝔪).1.measurableDef_2.1).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, h2 j _⟩
  obtain ⟨𝒢, pr, ok⟩ : ∃ 𝒢, (∀ g ∈ 𝒢, CoreArithmeticNs1386 R₀ g) ∧ W.IsArtinGaloisExistsPred202 N 𝒢 := ⟨⋃ j, a j '' E j, fun _ m =>
    (Set.mem_iUnion.1 m).elim fun j ⟨𝔪, _, e⟩ => e ▸ (h1 j 𝔪).2, Set.finite_iUnion fun j => (E j).finite_toSet.image _, fun _ m =>
    (Set.mem_iUnion.1 m).imp fun j ⟨𝔪, _, e⟩ => e ▸ ⟨_, _, (h1 j 𝔪).1⟩, fun j k _ _ x => by
      obtain ⟨𝔪, m, y, e⟩ := hE j k x fun _ z => (congrArg x z).trans x.map_zero
      exact ⟨_, Set.mem_iUnion.2 ⟨j, 𝔪, m, rfl⟩, _, _, y, (h1 j 𝔪).1, e⟩⟩
  clear hE E h1 h2 g φ a
  refine ⟨𝒢, ok, ⟨⟨ok.1, A.fin.1, A.fin.2.1⟩, fun y m => ?_, fun p p1 n v y ⟨i, m, t, r, T, hT, u⟩ => ?_,
    fun a ha a' ha' σ d α β x x' y y' E E' F F' u u' c f h m m' abs_exists_lem_148 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 core_arithmetic_le_lem_2942 e => ?_,
    fun p p1 n v d al a ha a' ha' α x x' y E E' c h matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 r r' e => ?_⟩, pr⟩
  · obtain ⟨i, t⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
    obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y m
    obtain ⟨j, k⟩ := SchemesCurvesNs32 ⊤ A (convex_measure_eq_of_zmod_lem_554 (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) m t (fun _ => trivial) hT fun l h =>
      convex_measure_eq_of_zmod_lem_554 (div_ne_zero (Finset.prod_ne_zero_iff.1 u l h) t)
    have := artin_galois_eq_of_prime_lem_122 m (show W.S j ≤ W.L y from fun _ u => ((schemes_curves_iff_lem_132 m).1 (k u)).elim fun _ h => h.2.convex_measure_mem_lem_12)
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j ℂ _
    exact ⟨a, ha, x, _, (b.on _ _ _).2 ⟨e ▸ this, rfl⟩⟩
  · obtain ⟨j, k⟩ := SchemesCurvesNs32 v.V A (val_eq_lem_368 _ p1 n v.lt) m t r hT u
    obtain ⟨ε, q⟩ := schemes_curves_le_lem_30 v fun _ u => (schemes_curves_iff_lem_132 m).1 (k u)
    have := schemes_curves_eq_lem_2168 v.V
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
    obtain ⟨x, ⟨rfl, -⟩, -⟩ := (abs_exists_lem_488 _ _ φ b.measurableDef_2.1).1 v.V ε x e
    exact ⟨a, ha, polynomialRingsDef_562 v x, _, (b.on _ _ _).2 ⟨q, rfl⟩, fun r => (x r).2⟩
  all_goals
    obtain ⟨j, φ, g, b⟩ := ok.2.1 a ha
    obtain ⟨j', φ', g', b'⟩ := ok.2.1 a' ha'
    obtain ⟨abelianHeightsDef_260, rfl⟩ := (b.on _ _ _).1 matrix_linear_le_lem_2040
    obtain ⟨complexAnalyticDef_38, rfl⟩ := (b'.on _ _ _).1 polynomial_rings_le_lem_1078
  · rw [((b.on _ _ _).1 core_arithmetic_le_lem_1400).2, ((b'.on _ _ _).1 core_arithmetic_le_lem_2942).2]
    exact (schemes_curves_eq_lem_220 D C s K W l H N A j j' σ d α β y y' u u' f h m m' abs_exists_lem_148).2.2.2 _ _ c abelianHeightsDef_260.le complexAnalyticDef_38.le e
  obtain ⟨c₀, q, q'⟩ := (A.hk j j' d α h).2 y abelianHeightsDef_260.convex_measure_mem_lem_12 abelianHeightsDef_260.le complexAnalyticDef_38.le
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  obtain ⟨g₁, g1⟩ := b.measurableDef_2.2.1.1.exists_right_inv
  rw [← mul_one c, ← map_one x.mapMatrix, ← g1, map_mul, ← mul_assoc, RingHom.mapMatrix_apply, ← schemes_curves_eq_lem_2044 A abelianHeightsDef_260.convex_measure_mem_lem_12 abelianHeightsDef_260.le e]
  simp only [Matrix.mul_apply]
  have le : W.S j ⊔ W.pS α (W.S j') ⊔ IsAbelianHeightsLePred24 W.F v.V.toSubring ≤ W.MatrixLinearNs1510 y v.V.toSubring :=
    sup_le (sup_le (fun z u => (schemes_curves_iff_lem_132 abelianHeightsDef_260.convex_measure_mem_lem_12).2 ⟨_, r _, abelianHeightsDef_260 ⟨z, u⟩⟩) (by
      rintro _ ⟨z, u, rfl⟩
      exact (schemes_curves_iff_lem_132 abelianHeightsDef_260.convex_measure_mem_lem_12).2 ⟨_, r' _, (A.pull d α h y abelianHeightsDef_260.convex_measure_mem_lem_12 _ _).2 (complexAnalyticDef_38 ⟨z, u⟩)⟩))
      (abelian_heights_le_lem_778 fun c h => (schemes_curves_iff_lem_132 abelianHeightsDef_260.convex_measure_mem_lem_12).2 ⟨_, h, A.polynomial_rings_iff_lem_382 abelianHeightsDef_260.convex_measure_mem_lem_12 c⟩)
  exact fun i k => sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem (r' _) ((q b a).int (fun _ u => (schemes_curves_iff_lem_132 abelianHeightsDef_260.convex_measure_mem_lem_12).1 (le u))
    ((((reg D C s K W l H N A j j').2.2 d α h).2 _ (G p p1 n v d al)).1 b a).2.2)) (r _)
end PureShimura.PolynomialRingsNs526.SchemesCurvesNs568
