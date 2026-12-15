import Proofs.ArtinGalois.ArtinGaloisNs2080CoreArithmeticNs2466
import Proofs.ArtinGalois.PArtinGaloisIff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080.CoreArithmeticNs16
open Matrix Complex MvPolynomial PureShimura PureShimura.PolynomialRingsNs280 MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.H
open PureShimura.ArtinGaloisNs2080 hiding PolynomialRingsNs410
open PureShimura.ArtinGaloisNs2080.P
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem SL IsMatrixLinearLtPred46 IsMatrixLinearExistsPred20 core_arithmetic_dvd_lem_168 matrix_eq_lem_450 artin_galois_eq_lem_6518 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef matrix_linear_mem_of_coeff_lem witt_subspace_eq_lem_746)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open scoped IntermediateField

theorem artin_galois_exists_lem_116 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (c : ComplexAnalyticNs30 D) {k R : ℕ} (wz : IsMatrixLinearExistsPred20) (sum_eq_lem_1946 : IsMatrixLinearLtPred46) (w : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k) {z ζ : ℂ}
    (hq : PureShimuraBounds.ArtinGaloisNs2080.coreArithmeticDef_1170 C c k R z) (hasDerivDef_8 : IsArtinGaloisMemPred14 C ζ) (hK : PureShimuraBounds.ArtinGaloisNs2080.MvpolyPolyStruct378 R ≤ ℚ⟮ζ⟯) (σ : ℂ ≃+* ℂ) (x x' : IsPolynomialRingsEqPred490 D.n ℝ) (e : σ ζ = ζ)
    (h : C.IsMatrixLinearExistsPred124 σ 1 3 x x') : ∃ s r, Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨s, r, a⟩ := matrix_linear_eq_of_mvpoly_poly_lem_4 C c wz sum_eq_lem_1946 three_pos dvd_rfl w (polynomial_rings_exists_lem_56 hasDerivDef_8.2 e) h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ : ∃ I, PureShimura.MatrixLinearNs806.deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) x ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 c x hx).2
  obtain ⟨Q, hQ, IsZmodLePred10, coreArithmeticDef_482⟩ := hq.2 I
  have mQ : map (σ : ℂ →+* ℂ) Q = Q := MvPolynomial.ext _ _ fun ν => by
    rw [coeff_map]; exact polynomial_rings_exists_lem_56 (hK (IntermediateField.subset_adjoin _ _ (IsZmodLePred10 ν))) e
  have h1 := coreArithmeticDef_482 x' hx'
  rw [show C.θ 3 x' = s • fun i => σ (C.θ 3 x i) from funext a.2.2.1, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 hQ, ← mQ, ← witt_subspace_eq_lem_746, ← coreArithmeticDef_482 x hx,
    show PureShimura.MatrixLinearNs806.deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) x' = r * σ (PureShimura.MatrixLinearNs806.deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) x) from a.2.2.2 I, map_mul, map_pow] at h1
  refine ⟨s, r, a, mul_right_cancel₀ (pow_ne_zero k ((map_ne_zero σ).2 hI)) ?_⟩
  linear_combination h1

theorem artin_galois_prop_lem_2806 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : IsDiffAbsExistsPred) (lv : PureShimura.F.CanonicalHeights) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (wz : IsMatrixLinearExistsPred20) (sum_eq_lem_1946 : IsMatrixLinearLtPred46) (sl : SL) :
    PureShimuraBounds.ArtinGaloisNs2080.IsPolynomialRingsExistsPred296 := fun D C c k w R z ζ hq hasDerivDef_8 hK => by
  have H := artin_galois_exists_lem_116 C c wz sum_eq_lem_1946 w hq hasDerivDef_8 hK
  have z0 : z ≠ 0 := hq.1
  refine ⟨hasDerivDef_8, hq.1, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.SchemesCurvesNs244 σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, PureShimura.MatrixLinearNs806.deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := polynomial_rings_exists_lem_414 c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := polynomial_rings_exists_lem_414 c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * M := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * M := (d₁.mul_right _).mul_right _
  have f₀ : ∀ i, D.ArtinGaloisNs1316 (M₁ * M₂ * M) k (mvpolyPolyDef_720 C i) := fun i => polynomial_rings_eq_lem_7414 lv d₃ (mvpoly_poly_eq_lem_2286 w i)
  replace f₁ := fun i => polynomial_rings_eq_lem_7414 lv ((dvd_mul_right M₁ M₂).mul_right M) (f₁ i)
  replace f₂ := fun i => polynomial_rings_eq_lem_7414 lv ((dvd_mul_left M₂ M₁).mul_right M) (f₂ i)
  have J : ∀ x x', C.IsMatrixLinearExistsPred124 σ u M x x' → ∀ w (ι : Type) (F F' : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 
      (∀ i, D.ArtinGaloisNs1316 (M₁ * M₂ * M) w (F i) ∧ D.ArtinGaloisNs1316 (M₁ * M₂ * M) w (F' i)) →
      (∀ x x', C.IsMatrixLinearExistsPred124 σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, F' i x' = s * σ (F i x)) → ∀ I J : Fin (c.N + 1) → ι,
        σ (PureShimura.MatrixLinearNs806.deriv_dvd_lem c (F ∘ I) x) * PureShimura.MatrixLinearNs806.deriv_dvd_lem c (F' ∘ J) x' = σ (PureShimura.MatrixLinearNs806.deriv_dvd_lem c (F ∘ J) x) * PureShimura.MatrixLinearNs806.deriv_dvd_lem c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    sum_eq_lem_1946 D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', core_arithmetic_dvd_lem_168 g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (matrixLinearDef_888 cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (matrix_linear_eq_lem_120 D α x) (matrix_linear_eq_lem_120 D β x') s r → ∀ i, cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C i) x' =
      s * σ (D.detDef_26 (coeff_deg_sum_mem_lem α) x) ^ k / D.detDef_26 (coeff_deg_sum_mem_lem β) x' ^ k * σ (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [PureShimura.ArtinGaloisNs2080.cont_measurable_norm_eq_lem, PureShimura.ArtinGaloisNs2080.cont_measurable_norm_eq_lem, show mvpolyPolyDef_720 C i (matrix_linear_eq_lem_120 D β x') = s * σ (mvpolyPolyDef_720 C i (matrix_linear_eq_lem_120 D α x)) from q.2.2.1 i, map_div₀, map_pow]
    field_simp
  have WittSubspaceWeightNs10 : ∀ x x', C.IsMatrixLinearExistsPred124 σ u M x x' → ∃ s r, (Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1)) ∧
      ∀ i, cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C i) x' = s * σ (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) x) := fun x x' m => by
    obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ m.choose_spec.1
    obtain ⟨s, r, q, q'⟩ := H _ _ _ m.choose_spec.1
    obtain ⟨s₁, r₁, q₁, q₁'⟩ := H _ _ _ (U x x' m).choose_spec
    obtain ⟨i, hi⟩ : ∃ i, mvpolyPolyDef_720 C i x ≠ 0 := Function.ne_iff.1 (B.model.ne x hx)
    obtain ⟨j, hj⟩ : ∃ i, mvpolyPolyDef_720 C i (matrix_linear_eq_lem_120 D α x) ≠ 0 := Function.ne_iff.1 (B.model.ne _ (convexMeasureDef_598 a hx))
    obtain ⟨I, hI⟩ := wz _ (convexMeasureDef_598 a hx)
    obtain ⟨I', hI'⟩ := wz x hx
    have E := J x x' m (k + k) _ (fun (p : _ × _) x => mvpolyPolyDef_720 C p.1 x * cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C p.2) x)
      (fun p x => mvpolyPolyDef_720 C p.1 x * cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C p.2) x) (fun p => ⟨witt_subspace_eq_lem_688 (f₀ _) (f₁ _), witt_subspace_eq_lem_688 (f₀ _) (f₂ _)⟩) (fun y y' m => by
        obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m.choose_spec.1
        obtain ⟨s, r, q, -⟩ := H _ _ _ m.choose_spec.1
        obtain ⟨s₁, r₁, q₁, -⟩ := H _ _ _ (U y y' m).choose_spec
        exact ⟨_, mul_ne_zero q.1 (div_ne_zero (mul_ne_zero q₁.1 (pow_ne_zero k (n y hy))) (pow_ne_zero k (matrixLinearDef_888 cn b hy'))),
          fun p => by rw [T y hy y' _ _ q₁, show mvpolyPolyDef_720 C p.1 y' = s * σ (mvpolyPolyDef_720 C p.1 y) from q.2.2.1 _, map_mul, mul_mul_mul_comm]⟩)
      (fun l => (I' l, j)) fun l => (i, I l)
    have abelianHeightsDef_260 : ∀ γ, (∀ i, D.ComplexAnalyticNs154 (cont_measurable_norm_eq_lem γ k (mvpolyPolyDef_720 C i))) → D.MatrixLinearNs62 D γ → ∀ y ∈ D.X,
        PureShimura.MatrixLinearNs806.deriv_dvd_lem c ((fun (p : _ × _) x => mvpolyPolyDef_720 C p.1 x * cont_measurable_norm_eq_lem γ k (mvpolyPolyDef_720 C p.2) x) ∘ fun l => (I' l, j)) y =
          cont_measurable_norm_eq_lem γ k (mvpolyPolyDef_720 C j) y ^ (c.N + 1) * PureShimura.MatrixLinearNs806.deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I') y ∧
        PureShimura.MatrixLinearNs806.deriv_dvd_lem c ((fun (p : _ × _) x => mvpolyPolyDef_720 C p.1 x * cont_measurable_norm_eq_lem γ k (mvpolyPolyDef_720 C p.2) x) ∘ fun l => (i, I l)) y = polynomial_rings_eq_lem_48 C 3 i y ^ (c.N + 1) *
          (PureShimura.MatrixLinearNs806.deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) (matrix_linear_eq_lem_120 D γ y) / D.detDef_26 (coeff_deg_sum_mem_lem γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
      ⟨(det_eq_lem_24 c (fun _ _ _ => mul_comm _ _) h).trans (matrix_det_card_eq_lem_2 c hc ce cn (F := mvpolyPolyDef_720 C ∘ I') h (o j) fun _ => (f₀ _).1.1),
        (matrix_det_card_eq_lem_2 c hc ce cn (F := fun l => cont_measurable_norm_eq_lem γ k (mvpolyPolyDef_720 C (I l))) h (f₀ i).1.1 fun _ => o _).trans
          (congrArg _ (polynomial_rings_eq_lem_1120 c hc ce cn (F := mvpolyPolyDef_720 C ∘ I) g h fun _ => (f₀ _).1.1))⟩
    obtain ⟨e1, e2⟩ := abelianHeightsDef_260 α (fun i => (f₁ i).1.1) a x hx
    obtain ⟨matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := abelianHeightsDef_260 β (fun i => (f₂ i).1.1) b x' hx'
    rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, T x hx x' _ _ q₁, q.2.2.1, q.2.2.2, q₁.2.2.2] at E
    refine ⟨s, r, ⟨q, q'⟩, fun l => (T x hx x' _ _ q₁ l).trans (congrArg (· * _) (zeta_lseries_eq_lem_74 q.1 q₁.1 (n x hx) (matrixLinearDef_888 cn b hx')
      ((map_ne_zero σ).2 z0) q' q₁' rfl (mul_left_cancel₀ ((map_ne_zero σ).2 (mul_ne_zero (mul_ne_zero hI hI') (pow_ne_zero
        (c.N + 1) (mul_ne_zero hi (div_ne_zero hj (pow_ne_zero k (matrixLinearDef_888 cn a hx))))))) ?_)))⟩
    generalize s₁ * σ (D.detDef_26 (coeff_deg_sum_mem_lem α) x) ^ k / D.detDef_26 (coeff_deg_sum_mem_lem β) x' ^ k = t at E ⊢
    change σ (PureShimura.MatrixLinearNs806.deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) (matrix_linear_eq_lem_120 D α x) * PureShimura.MatrixLinearNs806.deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I') x * (polynomial_rings_eq_lem_48 C 3 i x * cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C j) x) ^ (c.N + 1)) * _ =
      σ (PureShimura.MatrixLinearNs806.deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) (matrix_linear_eq_lem_120 D α x) * PureShimura.MatrixLinearNs806.deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I') x * (polynomial_rings_eq_lem_48 C 3 i x * cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C j) x) ^ (c.N + 1)) * _
    simp only [map_mul, map_pow, map_div₀, mul_pow] at E ⊢
    linear_combination E
  intro x x' m
  obtain ⟨s, r, ⟨q, q'⟩, t⟩ := WittSubspaceWeightNs10 x x' m
  obtain ⟨I, hI⟩ := wz x (C.wf _ _ _ _ m.choose_spec.1).1
  have E := matrix_linear_exists_lem_692 (J x x' m k _ (Sum.elim (mvpolyPolyDef_720 C) fun i => cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i)) (Sum.elim (mvpolyPolyDef_720 C) fun i => cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C i))
    (Sum.rec (fun i => ⟨f₀ i, f₀ i⟩) fun i => ⟨f₁ i, f₂ i⟩) fun y y' m =>
      let ⟨s, _, q, t⟩ := WittSubspaceWeightNs10 y y' m; ⟨s, q.1.1, Sum.rec q.1.2.2.1 t⟩) (I := .inl ∘ I) hI (q.2.2.2 I)
  refine ⟨s, q.1, fun i => ⟨q.2.2.1 i, t i⟩, fun a => ?_⟩
  have e1 := E (Function.update (.inl ∘ a.1) a.2.1 (.inr a.2.2))
  simp only [Function.comp_update] at e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w.1.ne'
  rw [PureShimura.ArtinGaloisNs2080.matrix_det_ne_zero_of_lin_indep_lem_4, PureShimura.ArtinGaloisNs2080.matrix_det_ne_zero_of_lin_indep_lem_4, show PureShimura.MatrixLinearNs806.deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ a.1) x' = r * σ (PureShimura.MatrixLinearNs806.deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ a.1) x) from q.2.2.2 _, show PureShimura.MatrixLinearNs806.deriv_dvd_lem c (Function.update (mvpolyPolyDef_720 C ∘ a.1) a.2.1
    (cont_measurable_norm_eq_lem β (k + 1) (mvpolyPolyDef_720 C a.2.2))) x' = r * σ (PureShimura.MatrixLinearNs806.deriv_dvd_lem c (Function.update (mvpolyPolyDef_720 C ∘ a.1) a.2.1 (cont_measurable_norm_eq_lem α (k + 1) (mvpolyPolyDef_720 C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

end PureShimuraBounds.ArtinGaloisNs2080.CoreArithmeticNs16
