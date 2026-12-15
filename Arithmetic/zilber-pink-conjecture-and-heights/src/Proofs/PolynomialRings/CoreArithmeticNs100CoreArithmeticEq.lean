import Proofs.SchemesCurves.CoreArithmeticNs100ConvexMeasureMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 IsLocalRing
open Subring (inclusion)
open MatrixLinearNs2048 (MatrixLinearNs62 ArtinGaloisNs2926)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : CoreArithmeticNs226 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.ArtinGaloisNs2300 v M R} {δ' : W.ArtinGaloisNs2300 v M' R'} {a : ComplexAnalyticNs64 v C s M} {b : ComplexAnalyticNs64 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : IsPolynomialRingsEqPred490 D.n ℝ} {α : CoreArithmeticNs1920 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem core_arithmetic_eq_lem_134 (A : W.SchemesCurvesNs726 H N) (P : W.PolynomialRingsNs172 N v) (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (convex_measure_prop_lem_1428 : IsDerivBijExistsPred2) (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (abs_exists_lem_488 : SchemesCurvesStruct180) (schemes_curves_eq_lem_1740 : IsCoprimeExistsPred2) (fib : MvpolyPolyIdealStruct148) (new : IsCoprimeExistsPred8) (core_arithmetic_eq_lem_1822 : IsPrimeExistsPred118)
    (matrix_linear_mem_lem_1994 : IsSchemesCurvesExistsPred64) {𝒢} (ok : W.IsArtinGaloisExistsPred202 N 𝒢) (h' : ConvexMeasureNs74 b δ' ι') (hα : ArtinGaloisNs3002 D D d α) (mvpoly_poly_det_exists_lem_2 : M' * d ^ 2 ∣ M) (cp : M.Coprime p) (m : y ∈ D.X) {x'}
    (t : b.ArtinGaloisNs2186 x' (mvpoly_poly_eq_lem_4 α y) E) : ∃ a ∈ W.IsAbsExistsPred2 v M, ∃ x η c, (∃ E, a.ArtinGaloisNs2186 x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c α := by
  have polynomial_rings_eq_lem_4404 := P.IsMvpolyPolyCardExistsPred10 d α⁻¹ _ (core_arithmetic_eq_lem_25606 hα) (b.fr _ _ _ t).1
  rw [← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 hα, matrix_linear_ne_zero_lem_240] at polynomial_rings_eq_lem_4404
  obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := new _ _ _ _ W _ H _ A p v P
  obtain ⟨j, ε₀, t₀⟩ := n1 y polynomial_rings_eq_lem_4404
  obtain ⟨S, primeDef_224, cs, le⟩ := ((schemes_curves_eq_lem_1740 _ _ _ _ W _ H _ A p v P j).2.2 δ'.j d α M hα cp).1 ((mul_dvd_mul_right δ'.primeDef_224.val_lt_lem_294.1.2 _).trans mvpoly_poly_det_exists_lem_2)
  have t' := matrix_linear_exists_lem_586 h' t
  have pl : ∀ a : W.S δ'.j, W.PolynomialRingsNs1928 y (W.π α a) (x' (ι' (δ'.φ a))) := fun a => (A.pull d α hα y m _ _).2 (t'.tensor_liouville_le_lem_2 δ'.primeDef_224.le a)
  obtain ⟨ε, h_step_hyp_25104⟩ := schemes_curves_le_lem_30 v fun s u => (schemes_curves_iff_lem_132 m).1 (schemes_curves_le_lem_142 primeDef_224.val_lt_lem_294 (schemes_curves_le_lem_74 A (A.complex_analytic_eq_lem_4 t₀)) (le.trans (schemes_curves_le_lem_360 (sup_le (sup_le (schemes_curves_exists_lem_176 t₀)
    fun _ ⟨a, u, e⟩ => (schemes_curves_iff_lem_132 m).2 ⟨_, (x' _).2, e ▸ pl ⟨a, u⟩⟩) (schemes_curves_le_lem_452 A m)))) u)
  obtain ⟨R₀, _, φ, g, x₀, measurableDef_2, is, e₀⟩ := matrixLinearDef_1116 abs_exists_lem_488 ok (ε.comp (inclusion primeDef_224.le))
  obtain ⟨Q₀, _, δ₀, -, x₁, rfl, rfl, -, -, -, t₁, -⟩ := polynomial_rings_not_lem_24 M j S primeDef_224 ε y R₀ φ g x₀ cp h_step_hyp_25104 measurableDef_2 is e₀
  obtain ⟨Q, _, η, η', ζ, matrixLinearDef_1292, cm, rfl, e, -⟩ := convex_measure_prop_lem_1428 _ Q₀ _ δ₀.matrixLinearDef_1292.1 p _ R' v.V (δ₀.lam.comp
    (((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ₀.S fun a => cs.1 ⟨a, a.2, rfl⟩)) δ'.φ (maximalIdeal v.V) x₁ (x'.comp ι')
    hp.out (schemes_curves_eq_lem_1506 A schemes_curves_eq_lem_1186 δ') inferInstance (poly_ideal_prime_mem_lem_2 v) prime_eq_of_ideal_lem_2 (RingHom.ext fun a => Subtype.ext ((t₁ ⟨W.π α a, _⟩).matrix_linear_eq_of_mvpoly_poly_lem_8 (pl a)))
  obtain ⟨δ₁, mvpolyPolyDef_182, t₂, -⟩ := (fib _ _ _ _ W _ H _ A p v P M Q (push δ₀ η matrixLinearDef_1292 ζ t₁) M' R' δ').2 d α η' ζ y hα mvpoly_poly_det_exists_lem_2 cs
    (fun a c u => (RingHom.congr_fun cm a).symm.trans (congrArg (η.comp δ₀.lam) (Subtype.ext u))) t₁ (e ▸ t')
  obtain ⟨a, ι, h⟩ := mk A P tendsto_eq_lem_400 core_arithmetic_eq_lem_1822 δ₁
  obtain ⟨x, rfl, o⟩ := on tendsto_eq_lem_400 P h t₂
  obtain ⟨θ, c, k⟩ := schemes_curves_exists_lem_20 A P tendsto_eq_lem_400 matrix_linear_mem_lem_1994 h h' mvpolyPolyDef_182 e
  exact ⟨a, convex_measure_mem_lem_12 h, x, θ, c, o, k⟩

theorem matrix_linear_eq_lem_12938 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (convex_measure_prop_lem_1428 : IsDerivBijExistsPred2) (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (abs_exists_lem_488 : SchemesCurvesStruct180) (reg : LinIndepAbsStruct) (schemes_curves_eq_lem_1740 : IsCoprimeExistsPred2) (fib : MvpolyPolyIdealStruct148) (new : IsCoprimeExistsPred8) (core_arithmetic_eq_lem_1822 : IsPrimeExistsPred118) (matrix_linear_mem_lem_1994 : IsSchemesCurvesExistsPred64) : MatrixLinearNs1582 := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  have fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ W.IsAbsExistsPred2 v (3 * M), 𝓕.Finite ∧ ∀ y, IsArtinGaloisExistsPred334 v C y → ∃ a ∈ 𝓕, ∃ x E, a.ArtinGaloisNs2186 x y E := fun M c => by
    obtain ⟨n, R, _, δ, k, -⟩ := (new _ _ _ _ W _ H _ A p v P).2.2 𝒢 ok _ (core_arithmetic_eq_of_prime_lem_4 P c).1 (core_arithmetic_eq_of_prime_lem_4 P c).2
    choose a ι h using fun i => mk A P tendsto_eq_lem_400 core_arithmetic_eq_lem_1822 (δ i)
    refine ⟨Set.range a, Set.range_subset_iff.2 fun i => convex_measure_mem_lem_12 (h i), Set.finite_range a, fun y u => ?_⟩
    obtain ⟨i, x, t⟩ := k y u
    obtain ⟨x, -, o⟩ := on tendsto_eq_lem_400 P (h i) t
    exact ⟨_, ⟨i, rfl⟩, x, o⟩
  refine ⟨fun M y c u => ?_, fin, ?_, ?_, ?_⟩
  · obtain ⟨𝓕, w, -, k⟩ := fin M c
    exact (k y u).imp fun a h => ⟨w h.1, h.2⟩
  · rintro M d α y b ⟨R, _, δ, ι, h⟩ x' E c c' hα m t
    exact core_arithmetic_eq_lem_134 A P schemes_curves_eq_lem_1186 convex_measure_prop_lem_1428 tendsto_eq_lem_400 abs_exists_lem_488 schemes_curves_eq_lem_1740 fib new core_arithmetic_eq_lem_1822 matrix_linear_mem_lem_1994 ok h hα dvd_rfl ((core_arithmetic_eq_of_prime_lem_4 P c).2.mul_left (c'.pow_left 2)) m t
  · rintro L M u c b ⟨R, _, δ, ι, h⟩ x' y E t
    exact core_arithmetic_eq_lem_134 A P schemes_curves_eq_lem_1186 convex_measure_prop_lem_1428 tendsto_eq_lem_400 abs_exists_lem_488 schemes_curves_eq_lem_1740 fib new core_arithmetic_eq_lem_1822 matrix_linear_mem_lem_1994 ok h complex_analytic_ne_zero_lem_18 (by simpa using u) (core_arithmetic_eq_of_prime_lem_4 P c).2 (matrix_linear_exists_lem_586 h t).convex_measure_mem_lem_12 ((matrix_linear_ne_zero_lem_240 y).symm ▸ t)
  · rintro M a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x x' y E E' t t'
    have F := fib _ _ _ _ W _ H _ A p v P M
    have t := matrix_linear_exists_lem_586 h t
    have t' := matrix_linear_exists_lem_586 h' t'
    obtain ⟨Q, _, δ₁, η, η', ζ, mvpolyPolyDef_182, coreArithmeticDef_1900, coreArithmeticDef_1410, cm, e, e'⟩ := (F R δ M R' δ').1 v.V (maximalIdeal v.V) (x.comp ι) (x'.comp ι') inferInstance
      (poly_ideal_prime_mem_lem_2 v) prime_eq_of_ideal_lem_2 P.pr.2.2.1.toIsHausdorff fun l l' a b a' b' h1 h2 h3 h4 => Subtype.ext <|
        (congrArg₂ (· * ·) (schemes_curves_mem_lem_324 A (t.tensor_liouville_le_lem_2 δ.primeDef_224.le) h1) (schemes_curves_mem_lem_324 A (t'.tensor_liouville_le_lem_2 δ'.primeDef_224.le) h4)).trans
          (Eq.trans (by ring) (congrArg₂ (· * ·) (schemes_curves_mem_lem_324 A (t.tensor_liouville_le_lem_2 δ.primeDef_224.le) h2) (schemes_curves_mem_lem_324 A (t'.tensor_liouville_le_lem_2 δ'.primeDef_224.le) h3)).symm)
    have sqrtNormIntegralDef : W.S δ'.j ≤ δ₁.S := coreArithmeticDef_1410 ▸ le_sup_right
    have t₁ : δ₁.ArtinGaloisNs1958 ζ y := ArtinGaloisNs1088.tensor_liouville_le_lem_2 (ε := ((polynomialRingsDef_562 v ζ).comp δ₁.lam).comp (inclusion coreArithmeticDef_1410.ge)) (ArtinGaloisNs1088.abs_eq_lem_14 (fun r => by
      obtain ⟨u, w⟩ := mvpolyPolyDef_182.2.1 r
      have := t r
      rw [← e] at this
      exact (congrArg (fun z => W.PolynomialRingsNs1928 y r (ζ z : ℂ)) (w.trans (congrArg δ₁.lam (Subtype.ext (A.schemes_curves_eq_lem_2284 _))))).mp this) fun r => by
      have := t'.tensor_liouville_le_lem_2 δ'.primeDef_224.le r
      rw [← e'] at this
      exact (congrArg (fun z => W.PolynomialRingsNs1928 y r (ζ z : ℂ)) (cm r ⟨r.1, sqrtNormIntegralDef r.2⟩ rfl)).mp this) coreArithmeticDef_1410.le
    obtain ⟨δ₂, prop_fld_1252, t₂, k⟩ := (F Q δ₁ M R' δ').2 1 1 η' ζ y complex_analytic_ne_zero_lem_18 (by simp) ⟨A.schemes_curves_le_lem_312.le.trans sqrtNormIntegralDef, fun r r' => by
      have := (reg _ _ _ _ W _ H _ A δ₁.j δ'.j).2.1 1 (one_mem _) r r'
      rw [Units.val_one, matrix_eq_lem_350] at this
      exact this.imp (sup_le δ₁.primeDef_224.le sqrtNormIntegralDef ·) (sup_le δ₁.primeDef_224.le sqrtNormIntegralDef ·)⟩ (fun r r' u => cm r r' ((A.schemes_curves_eq_lem_2284 _).symm.trans u)) t₁
      (by rw [matrix_linear_ne_zero_lem_240, e']; exact t')
    obtain ⟨c, ι₂, h₂⟩ := mk A P tendsto_eq_lem_400 core_arithmetic_eq_lem_1822 δ₂
    obtain ⟨z, rfl, o⟩ := on tendsto_eq_lem_400 P h₂ t₂
    obtain ⟨θ, g, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := schemes_curves_exists_lem_20 A P tendsto_eq_lem_400 matrix_linear_mem_lem_1994 h₂ h (k _ _ δ _ _ mvpolyPolyDef_182) e
    obtain ⟨θ', g', linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := schemes_curves_exists_lem_20 A P tendsto_eq_lem_400 matrix_linear_mem_lem_1994 h₂ h' prop_fld_1252 e'
    exact ⟨c, convex_measure_mem_lem_12 h₂, θ, θ', g, g', z, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320, o⟩

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
