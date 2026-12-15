import Proofs.CoreArithmetic.NCoreArithmetic2592

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.N
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs1734.K
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over)
open MvPolynomial (eval₂Hom)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L L' L'' d : ℕ} {a : CoreArithmeticNs3552 e L} {b : CoreArithmeticNs3552 e L'} {c : CoreArithmeticNs3552 e L''}
  {α β : CoreArithmeticNs1920 D.n ℚ} {T : mvpolyPolySuppDef_14 e} (κ : X.WittSubspaceNs754 e)
include κ

theorem polynomial_rings_prop_lem_1302 (ha : a ∈ e.𝒜 L) (l : 3 ∣ L) {η g θ h} (o : Over c a η g α) (o' : Over a b θ h β) :
    Over c b (η.comp θ) (GeneralLinearGroup.map η h * g) (β * α) := by
  obtain ⟨φ, u⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha
  rw [CoreArithmeticNs3762.Over, show (GeneralLinearGroup.map η h * g).1 = h.1.map η * g.1 from rfl]
  refine ⟨fun i => ?_, (X.matrix_linear_iff_lem_1058 e.toPolynomialRingsNs1658).2 (matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 (X.matrix_linear_eq_lem_9084 o') η) (X.matrix_linear_eq_lem_9084 o)), fun x => (one_smul _ _).trans
    (e.hH.2.1 ▸ (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 (X.matrix_linear_eq_lem_2590 o') η) (X.matrix_linear_eq_lem_2590 o)).1.2 x), fun x y E h => ?_⟩
  · have := PureShimura.SchemesCurvesNs588.combinatorics_graph_eq_lem_798 (X.matrix_linear_eq_lem_12010 o (.id _) φ i) (schemes_curves_prop_lem_438 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha u) o' ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ η φ (.id _) (c.d i))
    rw [← e.hH.2.1, ← X.artin_galois_eq_lem_88 (a := c) i]
    exact this
  · obtain ⟨F, F', u, u', v⟩ := o.2.2.2 x y E h
    obtain ⟨F'', w, w'⟩ := X.matrix_linear_exists_lem_206 κ.core_arithmetic_eq_lem_106 l o' u'
    rw [Nat.cast_one, one_smul] at v
    refine ⟨F, F'', u, core_arithmetic_eq_lem_9512 β α y ▸ w, ?_⟩
    rw [Nat.cast_one, one_smul, matrix_eq_lem_2252, ← Matrix.mul_assoc, w', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
    exact congrArg (· * F) (Matrix.map_mul (f := e.w.V.subtype.comp x)).symm
theorem polynomial_rings_iff_lem_290 {M N : ℕ} {b : CoreArithmeticNs3552 e (3 * M)} (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 _) (matrixDef_390 : M.Coprime p) (cd : d.Coprime p) (h : ArtinGaloisNs3002 D D d β)
    (cN : N.Coprime p) (l : L ∣ 3 * N) (l' : M * d ^ 2 ∣ N) {ξ val_fld_48 y E E'} (o : a.ArtinGaloisNs2186 (e.ι.comp ξ) y E) (o' : b.ArtinGaloisNs2186 val_fld_48 (mvpoly_poly_eq_lem_4 β y) E') :
    ∃ c ∈ e.𝒜 (3 * N), ∃ η g η' g', ∃ ζ : c.R →+* e.W, ∃ E₁, Over c a η g 1 ∧ Over c b η' g' β ∧ ζ.comp η = ξ ∧
      (e.ι.comp ζ).comp η' = val_fld_48 ∧ c.ArtinGaloisNs2186 (e.ι.comp ζ) y E₁ := by
  obtain ⟨b₁, m₁, x₁, η₁, g₁, ⟨_, u₁⟩, rfl, o₁⟩ := e.val_fld_2590.matrix_linear_exists_of_coprime_lem_4 M d β y b hb val_fld_48 E' matrixDef_390 cd h (X.matrix_linear_mem_lem_128 o) o'
  obtain ⟨b₂, m₂, x₂, η₂, g₂, ⟨_, tensorLiouvilleDef_56⟩, rfl, o₂⟩ := e.val_fld_2590.up _ N (mul_assoc 3 M _ ▸ mul_dvd_mul_left 3 l') cN b₁ m₁ _ y _ u₁
  obtain ⟨a₂, m₃, x₃, η₃, g₃, ⟨_, u₃⟩, t, artinGaloisDef_346⟩ := e.val_fld_2590.up _ N l cN a ha _ y _ o
  obtain ⟨c, m, η, η', g, g', ζ, v, v', rfl, rfl, E₁, u⟩ := e.val_fld_2590.meet _ a₂ m₃ b₂ m₂ _ _ y _ _ u₃ tensorLiouvilleDef_56
  have v := polynomial_rings_prop_lem_1302 κ m₃ (dvd_mul_right _ _) v artinGaloisDef_346
  have v' := polynomial_rings_prop_lem_1302 κ m₂ (dvd_mul_right _ _) v' (polynomial_rings_prop_lem_1302 κ m₁ ((dvd_mul_right _ _).mul_right _) o₂ o₁)
  simp only [mul_one] at v v'
  obtain ⟨ζ, rfl⟩ := κ.matrix_linear_exists_lem_774 m ha v t
  exact ⟨c, m, _, _, _, _, ζ, E₁, v, v', RingHom.ext fun f => inj_eq_lem_368 _ (DFunLike.congr_fun t f), rfl, u⟩
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
theorem polynomial_rings_eq_lem_762 : SchemesCurvesNs418 p η := matrixDef_832 ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ a.measurableDef_2 ⟨b.matrix_linear_eq_zero_of_norm_lem_2, b.tendsto_eq_lem_400⟩ b.measurableDef_2 a.dt (κ.matrix_linear_eq_lem_128 ha hb o)
theorem polynomial_rings_eq_lem_4690 (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) {x : a.R →+* T.S} {f : _ → a.R} (t : ∀ i, x (f i) = T.t i) : SchemesCurvesNs418 p (eval₂Hom T.j fun i => x (η (b.t i))) := by
  obtain ⟨-, δ, d1, -, d3⟩ := matrix_linear_eq_lem_9940 p _ _ T (core_arithmetic_eq_lem_20546 κ.coeff_nat_deg_sum_iff_lem _)
  have k : ∀ f : Fin e.s.m → a.R, (of fun i l => δ i (x (f l))) = (of fun i l => δ i (x (a.t l))) * x.mapMatrix (of fun j l => a.d j (f l)) :=
    fun f => Matrix.ext fun i l => (mvpoly_poly_deriv_eq_lem_24 ha T.pad.2.toIsHausdorff x _ _).trans (by simp [Matrix.mul_apply])
  refine d3 _ ?_
  rw [k, det_mul, ← x.map_det]
  exact (isUnit_det_of_right_inverse ((k f).symm.trans (Matrix.ext fun i l => (congrArg _ (t l)).trans ((d1 i).2 l)))).mul
    ((κ.matrix_linear_eq_lem_128 ha hb o).map x)
omit κ ha hb o

theorem submodule_abs_le_of_matrix_lem (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) : IsSubmoduleAbsProdEventuallyPred := (mvpolyPolyDef_32 coeff_nat_deg_sum_iff_lem).mono fun {D _ p _} e κ M matrixDef_390 a ha M' cM' b hb => by
  have w := core_arithmetic_eq_lem_20546 coeff_nat_deg_sum_iff_lem e.toLoc
  refine ⟨fun η g β U x ⟨d, cd, h⟩ o nb => ⟨polynomial_rings_eq_lem_762 κ ha hb o, (polynomial_rings_prop_lem_392 (X.matrix_linear_eq_lem_2590 o) x).1, IsCoreArithmeticEqPred1214 (X.matrix_linear_eq_lem_9084 o) x,
    (CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha).elim fun _ l => schemes_curves_prop_lem_438 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) o U.pad x,
    fun B _ φ z G G' P l u v => κ.matrix_linear_eq_lem_13480 ha P l hb cd h o u v, fun z j => ?_⟩,
    fun β U V x x' y E E' z s z' s' ⟨d, cd, h⟩ nb tac_step u u' M₀ c₀ => ?_⟩
  · obtain ⟨y, E, u⟩ := nb.2 z j
    obtain ⟨E', u', v⟩ := X.matrix_linear_exists_lem_206 κ.core_arithmetic_eq_lem_106 (dvd_mul_right _ _) o u
    exact ⟨y, E, E', u, u', v⟩
  have cN := (matrixDef_390.mul_left c₀).mul_left (cM'.mul_left (cd.pow_left 2))
  obtain ⟨c, m, η, g, η', g', ζ, E₁, o, o', t, t', v⟩ := polynomial_rings_iff_lem_290 κ (ξ := z.comp x) ha hb cM' cd h cN
    (mul_dvd_mul_left 3 ((dvd_mul_right _ _).mul_right _)) (dvd_mul_left _ _) u u'
  obtain ⟨B, y₀, convex_measure_eq_lem_4552, q⟩ := IsIdealAbsExistsPred (W := e.W) complexAnalyticDef_134 w.1 ⟨b.matrix_linear_eq_zero_of_norm_lem_2, b.tendsto_eq_lem_400⟩ b.measurableDef_2
  obtain ⟨π₀, ⟨rfl, j₀⟩, -⟩ := q _ V.j x' V.pad.2
  obtain ⟨B₁, _, i₁, y₁, P₁, f₁, k₁, r₁⟩ := complexAnalyticDef_134 p _ _ U.S η w.1 ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ (polynomial_rings_eq_lem_762 κ m ha o) x U.pad.1
  obtain ⟨w₁, ⟨rfl, rfl⟩, -⟩ := r₁ _ z ζ w.2.1.2 t
  obtain ⟨π₁, ⟨k, j₁⟩, -⟩ := q _ (i₁.comp U.j) (y₁.comp η') P₁.2
  obtain ⟨B₂, _, i₂, y₂, P₂, f₂, k₂, r₂⟩ := complexAnalyticDef_134 p _ _ B₁ π₀ w.1 V.pad ((matrix_linear_eq_lem_9940 p _ _ B w).1 V π₀
    ⟨j₀, fun i => (congrArg π₀ (convex_measure_eq_lem_4552 i)).symm.trans (tac_step.1 i)⟩) π₁ P₁.1
  obtain ⟨w₂, ⟨rfl, rfl⟩, -⟩ := r₂ _ w₁ z' w.2.1.2 ((q _ (.id _) ((z'.comp π₀).comp y₀) w.2.1.2).unique ⟨rfl, (congrArg z'.comp j₀).trans s'⟩
    ⟨(congrArg w₁.comp k).trans (RingHom.ext fun f => inj_eq_lem_368 _ (DFunLike.congr_fun t' f)), (congrArg w₁.comp j₁).trans s⟩)
  obtain ⟨T, π, w₃, hm, matrixLinearDef_510, rfl⟩ := val_mem_lem (U := U.up _ P₂ (f₁.comp f₂)) w e1 w.2.1.2 w.2.2.1.isPrime w₂
  have k₁ := congrArg (π.comp i₂).comp k₁
  have k₃ := (congrArg (π.comp i₂).comp k).symm.trans (congrArg (fun f => (π.comp f).comp y₀) k₂).symm
  have t : ∀ i, (π.comp i₂).comp y₁ (η (a.t i)) = T.t i := fun i =>
    (DFunLike.congr_fun k₁ _).trans ((congrArg (π.comp (i₂.comp i₁)) (nb.1 i)).trans (hm.2 i))
  refine ⟨_, cN, (dvd_mul_left _ _).mul_right _, c, m, η, g, η', g', E₁, T, π.comp (i₂.comp i₁), π.comp y₂, (π.comp i₂).comp y₁, w₃,
    (hm.combinatoricsGraphDef_306 w₃).symm.trans s, o, o', hm, matrixLinearDef_510, ?_, ?_, polynomial_rings_eq_lem_4690 κ m m X.matrix_linear_eq_zero_lem_552 matrix_linear_eq_lem_9940 t, k₁, k₃, rfl, rfl, v⟩
  · exact (congrArg (π.comp y₂).comp j₀).symm.trans ((congrArg (fun f => (π.comp f).comp B.j) k₂).trans
      ((congrArg (π.comp i₂).comp j₁).trans hm.1))
  · convert polynomial_rings_eq_lem_4690 κ m hb o' matrix_linear_eq_lem_9940 t using 3 with i
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (tac_step.1 i))).symm

end PureShimura.ArtinGaloisNs1838.N
