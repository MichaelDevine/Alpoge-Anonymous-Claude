import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428TensorLiouvilleNs46
import Proofs.MatrixLinear.MatrixLinearNs1428MatrixLinearEventually
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428

theorem complex_analytic_eq_lem_474 : IsComplexAnalyticEqPred60 := by
  intro val_fld_3594 G d e _ _ h S Γ hc hconn φ han hz p hp
  obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc p.1 (hc.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hs p hp (mem_ball_self hr)
  obtain ⟨h1, h2⟩ := hB σ hσ
  have hd : ∀ w ∈ ball p.1 r, DifferentiableAt ℝ (fun y => φ (y, σ y)) w := fun w hw =>
    (AnalyticAt.comp (f := fun y => (y, σ y)) (han _ (h2 w hw))
      (analyticAt_id.prod (h1 w hw).restrictScalars)).differentiableAt
  have h0 : Set.EqOn (fderiv ℝ fun y => φ (y, σ y)) 0 (ball p.1 r) := fun w hw => ContinuousLinearMap.ext fun z => by
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have e0 : w + (0 : ℂ) • z = w := by simp
    have hw' : w + (0 : ℂ) • z ∈ ball p.1 r := by rwa [e0]
    have h3 := hz (fun t => (w + t • z, σ (w + t • z))) (hl.prod (AnalyticAt.comp_of_eq (h1 w hw) hl e0))
      ((hl.continuousAt.eventually (isOpen_ball.mem_nhds hw')).mono fun t ht => h2 _ ht)
    have h4 : HasFDerivAt (fun t : ℂ => w + t • z) (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have h5 := (HasFDerivAt.comp (f := fun t : ℂ => w + t • z) 0 (hd _ hw').hasFDerivAt h4).fderiv
    rw [show (fun t : ℂ => φ (w + t • z, σ (w + t • z))) = (fun y => φ (y, σ y)) ∘ fun t : ℂ => w + t • z from rfl,
      h5] at h3
    simpa using h3
  have key := val_fld_3594 G d e h S Γ hc hconn (fun q => ((φ q - φ (p.1, σ p.1) : ℝ) : ℂ))
    (fun q hq => (ofRealCLM.analyticAt _).comp ((han q hq).sub analyticAt_const))
    ⟨p.1, σ, (h1 _ (mem_ball_self hr)).continuousAt, Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw =>
      ⟨h2 w hw, by
        rw [isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (fun w hw => (hd w hw).differentiableWithinAt) h0 hw (mem_ball_self hr), sub_self, ofReal_zero]⟩⟩
  intro q hq
  rw [sub_eq_zero.1 (ofReal_eq_zero.1 (key p hp)), sub_eq_zero.1 (ofReal_eq_zero.1 (key q hq))]

section
variable {E E' m n m' n' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

theorem matrix_linear_eq_of_matrix_lem_166 {f : E → Matrix m n ℝ} {s : Set E} (hf : IsAnalyticMatrixMatrixEqPred ℝ f s) {β : E' → E} {u : E'} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) : IsAnalyticMatrixMatrixEqPred ℝ (fun t => f (β t)) {u} := fun i j _ hx =>
  hx ▸ AnalyticAt.comp (f := β) (hf i j _ hu) hβ.restrictScalars

theorem deriv_eq_of_matrix_lem_8 {f : E → Matrix m n ℝ} {s : Set E} (hf : IsAnalyticMatrixMatrixEqPred ℝ f s) {β : ℂ → E} {u : ℂ} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) (w : ℂ) : convexMeasureDef_96 ℝ (fun t => f (β t)) u w = convexMeasureDef_96 ℝ f (β u) (fderiv ℂ β u w) ∧
      convexMeasureDef_96 ℝ (fun t => f (β t)) u (I * w) = convexMeasureDef_96 ℝ f (β u) (I • fderiv ℂ β u w) := by
  have h := fun w => deriv_eq_of_diff_matrix_lem_4 (fun i j => (hf i j _ hu).differentiableAt) (hβ.differentiableAt.restrictScalars ℝ) w
  rw [hβ.differentiableAt.fderiv_restrictScalars ℝ] at h
  exact ⟨h w, by rw [← map_smul]; exact h _⟩

theorem matrix_linear_mem_of_matrix_lem_64 [Fintype m] [Fintype n] (T : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) {f : E → Matrix m n ℝ} {s : Set E}
    (hf : IsAnalyticMatrixMatrixEqPred ℝ f s) : IsAnalyticMatrixMatrixEqPred ℝ (fun x => T (f x)) s ∧ ∀ x ∈ s, ∀ w, convexMeasureDef_96 ℝ (fun x => T (f x)) x w = T (convexMeasureDef_96 ℝ f x w) :=
  ⟨fun i j x hx => matrix_linear_eq_of_matrix_lem_1420 ((entryLinearMap ℝ ℝ i j).comp T) fun a b => hf a b x hx, fun x hx w => by
    ext i j
    exact deriv_eq_of_diff_matrix_lem ((entryLinearMap ℝ ℝ i j).comp T) (fun a b => (hf a b x hx).differentiableAt) w⟩
end

theorem matrix_linear_eq_lem_3262 {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {S : Set (WittSubspaceNs134 G d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint G)}
    (X : ConvexMeasureNs2114 S Γ g) {q : WittSubspaceNs134 G d e} (hq : q ∈ S) : AnalyticAt ℂ (fun q : WittSubspaceNs134 G d e => X.pr q.2.1) q :=
  AnalyticAt.comp (f := fun q : WittSubspaceNs134 G d e => q.2.1) (X.matrix_linear_eq_lem_6810 q hq).1 (analyticAt_fst.comp analyticAt_snd)

theorem submodule_eq_lem_372 : IsConvexMeasureEqPred166 := by
  intro u1 _ prop_fld_68 val_fld_6520 linear_recurrence_eq_lem_844 mvpoly_poly_tot_deg_le_lem_236 G d e _ _ h S Γ hc hconn g X p _ _ R K hK
  let Λ : Submodule ℤ (p → ℤ) := (K.restrictScalars ℤ).comap ((Int.castAddHom ℚ).toIntLinearMap.compLeft p)
  have hΛ : ∀ b, b ∈ Λ ↔ (fun i => (b i : ℚ)) ∈ K := fun _ => Iff.rfl
  have hst : ∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    rw [hΛ]
    convert hK γ _ ((hΛ b).1 hb) using 1
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨r, B, hB, hinj, hC⟩ := val_fld_6520 p Λ
  set B' := B.map (Int.cast : ℤ → ℝ) with hB'
  have hcol : ∀ j, (fun i => B i j) ∈ Λ := fun j => (hB _).2 ⟨Pi.single j 1, by rw [mulVec_single_one]; rfl⟩
  have h_step_hyp_5486 : ∀ b ∈ Λ, (fun i => (b i : ℝ)) ∈ LinearMap.range B'.mulVecLin := fun b hb => by
    obtain ⟨k, rfl⟩ := (hB b).1 hb
    refine ⟨fun j => (k j : ℝ), funext fun i => ?_⟩
    simp [hB', mulVec, dotProduct]
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ))) =
      LinearMap.range B'.mulVecLin := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨n, hn⟩, h1⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      choose b hb using h1
      have hb' : ∀ i, (b i : ℚ) = n * x i := fun i => by simpa using hb i
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn)
      have := (LinearMap.range B'.mulVecLin).smul_mem (n : ℝ)⁻¹
        (h_step_hyp_5486 b ((hΛ b).2 (by rw [funext hb']; exact K.smul_mem (n : ℚ) hx)))
      refine Set.mem_of_eq_of_mem (funext fun i => ?_) this
      have h2 : (b i : ℝ) = n * x i := by exact_mod_cast hb' i
      simp [h2, hn']
    · rw [range_mulVecLin]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨_, (hΛ _).1 (hcol j), funext fun i => by simp [hB']⟩
  let L : Submodule ℝ (AbelianHeightsNs14 g ℝ) := (LinearMap.range (mulLeftLinearMap (Fin r) ℝ B')).comap
    ((mulRightLinearMap p ℝ B').comp R.matrix_fld_24)
  have hL : ∀ q ∈ S, ∀ q' ∈ S, IsAbsExistsPred380 (X.pr q.2.1) - IsAbsExistsPred380 (X.pr q'.2.1) ∈ L := fun q hq q' hq' => by
    choose c hc' using fun j => Submodule.span_le.2 (Set.image_subset_iff.2 h_step_hyp_5486)
      (linear_recurrence_eq_lem_844 G d e h S Γ hc hconn g X p R Λ hst q hq q' hq' _ (hcol j))
    exact ⟨of fun k j => c j k, by ext i j; exact congrFun (hc' j) i⟩
  have aH : IsAnalyticMatrixMatrixEqPred ℝ (fun v => mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v)) (ArtinGaloisNs2080 g) := fun i j v core_arithmetic_eq_lem_15176 =>
    AnalyticAt.aeval_mvPolynomial (f := fun v (x : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) => IsAbsExistsPred380 v x.1 x.2)
      (fun x => (prop_fld_68 g).2.1 x.1 x.2 v core_arithmetic_eq_lem_15176) (R.Hp i j)
  let M : complexAnalyticDef_90 g → Matrix (Fin r) p ℝ := fun v => B'ᵀ * mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v)
  let Ψ : complexAnalyticDef_90 g → Matrix (Fin r) p ℝ := fun v => (M v * B')⁻¹ * M v
  obtain ⟨AlgClosureLoc2, h_step_hyp_53374⟩ := matrix_linear_mem_of_matrix_lem_64 (mulLeftLinearMap p ℝ B'ᵀ) aH
  obtain ⟨aG, derivSumDef_2⟩ := matrix_linear_mem_of_matrix_lem_64 (mulRightLinearMap (Fin r) ℝ B') (f := M) AlgClosureLoc2
  have hG : ∀ v ∈ ArtinGaloisNs2080 g, (M v * B').PosDef := fun v core_arithmetic_eq_lem_15176 => (R.pos v core_arithmetic_eq_lem_15176).conjTranspose_mul_mul_same hinj
  have hu : ∀ v ∈ ArtinGaloisNs2080 g, IsUnit (M v * B').det := fun v core_arithmetic_eq_lem_15176 => (hG v core_arithmetic_eq_lem_15176).det_pos.ne'.isUnit
  have h_step_hyp_42064 : IsAnalyticMatrixMatrixEqPred ℝ Ψ (ArtinGaloisNs2080 g) := ((u1 ℝ _ _).1 _ _ _ _ M
    (((u1 ℝ _ _).2.2 _ (fun v => M v * B') aG).2.2 fun v core_arithmetic_eq_lem_15176 => (hu v core_arithmetic_eq_lem_15176).ne_zero) AlgClosureLoc2).1
  have h_diff_on_diff_hyp_24 : ∀ v ∈ ArtinGaloisNs2080 g, ∀ w, convexMeasureDef_96 ℝ IsAbsExistsPred380 v (I • w) ∈ L → convexMeasureDef_96 ℝ Ψ v w = 0 := by
    rintro v core_arithmetic_eq_lem_15176 w ⟨C, hC'⟩
    have ev := (prop_fld_68 g).1.mem_nhds core_arithmetic_eq_lem_15176
    have h1 : convexMeasureDef_96 ℝ M v w = Cᵀ * M v := by
      have h2 : (convexMeasureDef_96 ℝ (fun v => mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v)) v w)ᵀ = convexMeasureDef_96 ℝ (fun v => mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v)) v w :=
        complex_analytic_eq_of_matrix_lem_34 (f := fun v => (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v))ᵀ) (Filter.mem_of_superset ev fun y hy => (R.pos y hy).1.eq) w
      have h3 : B' * C = R.matrix_fld_24 (convexMeasureDef_96 ℝ IsAbsExistsPred380 v (I • w)) * B' := hC'
      refine (h_step_hyp_53374 v core_arithmetic_eq_lem_15176 w).trans ?_
      rw [mulLeftLinearMap_apply, ← h2, R.deriv_sum_eq_of_coeff_lem v core_arithmetic_eq_lem_15176, transpose_mul, ← Matrix.mul_assoc, ← transpose_mul, ← h3,
        transpose_mul, show (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v))ᵀ = _ from (R.pos v core_arithmetic_eq_lem_15176).1.eq, Matrix.mul_assoc]
    have h4 : ∀ y ∈ ArtinGaloisNs2080 g, M y * B' * Ψ y = M y := fun y hy => mul_nonsing_inv_cancel_left _ _ (hu y hy)
    have h5 := ((u1 ℝ _ _).1 _ _ _ (fun v => M v * B') Ψ aG h_step_hyp_42064).2 v core_arithmetic_eq_lem_15176 w
    rw [complex_analytic_eq_of_matrix_lem_34 (f' := M) (Filter.mem_of_superset ev h4), show convexMeasureDef_96 ℝ (fun v => M v * B') v w = _ from derivSumDef_2 v core_arithmetic_eq_lem_15176 w, h1,
      mulRightLinearMap_apply, Matrix.mul_assoc Cᵀ, Matrix.mul_assoc Cᵀ, h4 v core_arithmetic_eq_lem_15176, left_eq_add] at h5
    rw [← nonsing_inv_mul_cancel_left _ (convexMeasureDef_96 ℝ Ψ v w) (hu v core_arithmetic_eq_lem_15176), h5, Matrix.mul_zero]
  obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := hconn.nonempty
  have hΨ : ∀ q ∈ S, Ψ (X.pr q0.2.1) = Ψ (X.pr q.2.1) := fun q hq => by
    ext i j
    refine mvpoly_poly_tot_deg_le_lem_236 G d e h S Γ hc hconn.isPreconnected (fun q => Ψ (X.pr q.2.1) i j)
      (fun q hq => matrix_linear_eq_of_matrix_lem_166 h_step_hyp_42064 (matrix_linear_eq_lem_3262 X hq) (X.matrix_linear_eq_lem_6810 q hq).2 i j q rfl) (fun β hβ hS => ?_) q0 polynomial_rings_eq_lem_1442 q hq
    have h0 := hS.self_of_nhds
    have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) 0 := AnalyticAt.comp (f := β) (matrix_linear_eq_lem_3262 X h0) hβ
    have h1 := matrix_linear_mem_of_diff_submodule_lem L (fun i j => (matrix_linear_eq_of_matrix_lem_166 (prop_fld_68 g).2.1 hτ (X.matrix_linear_eq_lem_6810 _ h0).2 i j 0 rfl).differentiableAt) _
      (hS.mono fun t ht => hL _ ht _ h0) (I * 1)
    rw [(deriv_eq_of_matrix_lem_8 (prop_fld_68 g).2.1 hτ (X.matrix_linear_eq_lem_6810 _ h0).2 1).2] at h1
    exact congrFun (congrFun ((deriv_eq_of_matrix_lem_8 h_step_hyp_42064 hτ (X.matrix_linear_eq_lem_6810 _ h0).2 1).1.trans (h_diff_on_diff_hyp_24 _ (X.matrix_linear_eq_lem_6810 _ h0).2 _ h1)) i) j
  have h_le_hyp_15198 : Ψ (X.pr q0.2.1) * B' = 1 := by
    rw [Matrix.mul_assoc]
    exact nonsing_inv_mul _ (hu _ (X.matrix_linear_eq_lem_6810 _ polynomial_rings_eq_lem_1442).2)
  have hsy : ∀ q ∈ S, (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (X.pr q.2.1)) * (B' * Ψ (X.pr q0.2.1))).IsSymm := fun q hq => by
    have h1 : (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (X.pr q.2.1)))ᵀ = _ := (R.pos _ (X.matrix_linear_eq_lem_6810 q hq).2).1.eq
    have h2 : ((M (X.pr q.2.1) * B')⁻¹)ᵀ = _ := (hG _ (X.matrix_linear_eq_lem_6810 q hq).2).inv.1.eq
    rw [hΨ q hq, IsSymm]
    simp only [Ψ, transpose_mul, h2]
    simp only [M, transpose_mul, transpose_transpose, h1, Matrix.mul_assoc]
  generalize Ψ (X.pr q0.2.1) = ψ at h_le_hyp_15198 hsy
  have hfix : ∀ (k : Type) (C : Matrix (Fin r) k ℝ), B' * ψ * (B' * C) = B' * C := fun k C => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ, h_le_hyp_15198, Matrix.one_mul]
  have hz : ∀ γ δ : Γ, γ * δ = 1 → R.ρ (X.π γ) * R.ρ (X.π δ) = 1 := fun γ δ e => by
    rw [← map_mul, ← map_mul, e, map_one, map_one]
  have hρ : ∀ γ : Γ, B' * ψ * (card_iff_lem_18 (R.ρ (X.π γ)) * (B' * ψ)) = card_iff_lem_18 (R.ρ (X.π γ)) * (B' * ψ) := fun γ => by
    obtain ⟨C, h1, -⟩ := hC _ _ (hz γ γ⁻¹ (mul_inv_cancel γ)) fun b hb => ⟨hst γ b hb, hst γ⁻¹ b hb⟩
    have h2 := congrArg (fun A => A.map (Int.castRingHom ℝ)) h1
    simp only [Matrix.map_mul] at h2
    rw [← Matrix.mul_assoc (card_iff_lem_18 _), show card_iff_lem_18 (R.ρ (X.π γ)) * B' = B' * card_iff_lem_18 C from h2, Matrix.mul_assoc B' (card_iff_lem_18 C) ψ, hfix]
  refine ⟨B' * ψ, hfix _ ψ, fun y => ?_, hsy, fun γ => ?_⟩
  · rw [mvpoly_poly_submodule_exists_lem_6]
    refine ⟨fun hy => ⟨ψ *ᵥ y, (mulVec_mulVec _ _ _).trans hy⟩, ?_⟩
    rintro ⟨c, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, h_le_hyp_15198, Matrix.mul_one]
  · have h1 := (hsy q0 polynomial_rings_eq_lem_1442).eq
    have h2 := (hsy _ (hc.schemes_curves_eq_lem_248 γ.1 γ.2 q0 polynomial_rings_eq_lem_1442)).eq
    have h3 := R.pos _ (X.matrix_linear_eq_lem_6810 _ (hc.schemes_curves_eq_lem_248 γ.1 γ.2 q0 polynomial_rings_eq_lem_1442)).2
    have h4 : (card_iff_lem_18 _)ᵀ * _ * card_iff_lem_18 _ = _ := R.inv (X.π γ) _ (X.matrix_linear_eq_lem_6810 _ polynomial_rings_eq_lem_1442).2
    have h5 : card_iff_lem_18 (R.ρ (X.π γ)) * card_iff_lem_18 (R.ρ (X.π γ⁻¹)) = 1 := by
      have := congrArg (fun A => A.map (Int.castRingHom ℝ)) (hz γ γ⁻¹ (mul_inv_cancel γ))
      simp only [Matrix.map_mul] at this
      exact this.trans (Matrix.map_one _ (map_zero _) (map_one _))
    have core_arithmetic_eq_lem_23628 := congrArg transpose (hρ γ⁻¹)
    have h7 := congrArg transpose h5
    have h_dvd_hyp_98 := hfix _ ψ
    rw [← X.zmod_eq_lem_226 γ q0 polynomial_rings_eq_lem_1442] at h4
    rw [transpose_mul, show (mvpolyPolyMatrixDef_12 R.Hp _)ᵀ = _ from (R.pos _ (X.matrix_linear_eq_lem_6810 _ polynomial_rings_eq_lem_1442).2).1.eq] at h1
    rw [transpose_mul, show (mvpolyPolyMatrixDef_12 R.Hp _)ᵀ = _ from h3.1.eq] at h2
    rw [← hρ γ]
    refine (((isUnit_iff_isUnit_det _).2 h3.det_pos.ne'.isUnit).mul_right_inj).1 ?_
    simp only [IsAbsEqPred26] at h2 ⊢
    generalize B' * ψ = P, card_iff_lem_18 (R.ρ (X.π γ)) = ρ, card_iff_lem_18 (R.ρ (X.π γ⁻¹)) = σ, mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (X.pr q0.2.1)) = H,
      mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (X.pr (complexAnalyticDef_36 γ.1 q0.2.1))) = H' at *
    simp only [transpose_mul, transpose_one] at core_arithmetic_eq_lem_23628 h7
    have h_eq_hyp_32 : H' * (P * ρ) = Pᵀ * σᵀ * (H * P) := by
      rw [← h1, ← Matrix.mul_assoc _ Pᵀ, core_arithmetic_eq_lem_23628, ← h4, ← Matrix.mul_assoc, ← h2]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc σᵀ, h7, Matrix.one_mul]
    rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc H' _ P, h_eq_hyp_32]
    simp only [Matrix.mul_assoc, h_dvd_hyp_98]

def matrixDef_490 (R m n : Type) [CommRing R] : Matrix m n R ≃ₗ[R] (m × n → R) where
  toFun x i := x i.1 i.2
  invFun y := of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem matrix_linear_eq_of_matrix_lem_76 {R m n : Type} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m m R)
    (x : Matrix m n R) : (blockDiagonal fun _ : n => A) *ᵥ matrixDef_490 R m n x = matrixDef_490 R m n (A * x) := by
  funext y
  show ∑ z, _ = ∑ j, _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

theorem matrix_linear_eq_lem_9146 : IsMatrixLinearEqPred556 := by
  intro core_arithmetic_eq_lem_15176 ht matrixLinearDef_1370 G g r d e _ _ h S Γ hc hconn X K hK
  obtain ⟨⟨R, r1, -, matrix_linear_le_lem_238⟩, -⟩ := core_arithmetic_eq_lem_15176 g
  obtain ⟨Z, matrix_linear_mem_lem_1776, -, matrix_linear_mem_lem_616⟩ := (ht g _ (Fin r) R).2
  have IsConvexMeasureExistsPred82 : ∀ (k : Type) [CommRing k] γ, (Z.ρ γ).map (Int.cast : ℤ → k) = blockDiagonal fun _ => complexAnalyticDef_30 k γ :=
    fun k _ γ => by rw [matrix_linear_mem_lem_1776, r1, blockDiagonal_map _ _ Int.cast_zero]; rfl
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := matrixLinearDef_1370 G d e h S Γ hc hconn g X.toConvexMeasureNs2114 _ Z (K.map (matrixDef_490 ℚ _ _).toLinearMap) (by
    rintro γ _ ⟨x, hx, rfl⟩
    exact ⟨_, hK γ x hx, by rw [IsConvexMeasureExistsPred82]; exact (matrix_linear_eq_of_matrix_lem_76 _ _).symm⟩)
  have hm : ∀ x, P *ᵥ matrixDef_490 ℝ _ _ x = matrixDef_490 ℝ _ _ x ↔ x ∈ submoduleMatrixSubmoduleDef ℝ K := fun x => by
    rw [p2, Submodule.map_coe, Set.image_image, submoduleMatrixSubmoduleDef, ← Submodule.apply_mem_span_image_iff_mem_span
      (f := (matrixDef_490 ℝ _ _).toLinearMap) (matrixDef_490 ℝ _ _).injective, Set.image_image]
    rfl
  have hn : ∀ (H : AbelianHeightsNs14 g ℝ) (x y : MatrixLinearNs2262 g r ℝ),
      mvpolyPolyDef_1412 H x y = matrixDef_490 ℝ _ _ x ⬝ᵥ (blockDiagonal fun _ => H) *ᵥ matrixDef_490 ℝ _ _ y := fun H x y => by
    rw [matrix_linear_eq_of_matrix_lem_76, mvpolyPolyDef_1412, Matrix.mul_assoc, dotProduct, Fintype.sum_prod_type_right]
    rfl
  let T := (matrixDef_490 ℝ (PolynomialRingsNs1822 g) (Fin r)).symm.toLinearMap ∘ₗ P.mulVecLin ∘ₗ (matrixDef_490 ℝ (PolynomialRingsNs1822 g) (Fin r)).toLinearMap
  have hT : ∀ x, matrixDef_490 ℝ _ _ (T x) = P *ᵥ matrixDef_490 ℝ _ _ x := fun _ => rfl
  refine ⟨T, fun x => (hm _).1 (by rw [hT, mulVec_mulVec, p1]),
    fun x hx => (matrixDef_490 ℝ _ _).injective ((hT x).trans ((hm x).2 hx)), fun γ x => (matrixDef_490 ℝ _ _).injective ?_,
    fun p hp x y => ?_⟩
  · rw [hT, ← matrix_linear_eq_of_matrix_lem_76, ← matrix_linear_eq_of_matrix_lem_76, hT, mulVec_mulVec, mulVec_mulVec, ← IsConvexMeasureExistsPred82]
    exact congrArg (· *ᵥ _) (matrix_linear_le_lem_512 γ)
  · have h1 := (core_arithmetic_ne_zero_lem_70 p hp).eq
    rw [transpose_mul, show (mvpolyPolyMatrixDef_12 Z.Hp _)ᵀ = _ from (Z.pos _ (X.matrix_linear_eq_lem_6810 p hp).2).1.eq, matrix_linear_mem_lem_616, matrix_linear_le_lem_238] at h1
    rw [hn, hn, hT, hT, mulVec_mulVec, ← h1, ← mulVec_mulVec, dotProduct_mulVec _ Pᵀ, vecMul_transpose]

end OptimalSubvarieties.MatrixLinearNs1428
