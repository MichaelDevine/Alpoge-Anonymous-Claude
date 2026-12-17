import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTraceDefs
import Proofs.Matrix.MatrixTraceComplex4
import Proofs.Matrix.MatrixDetLinearMap13
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475

theorem aux_lem_15171 : auxDef_2349 := by
  intro aux_sym_6006 G d e _ _ h S Γ hc hconn φ han hz p hp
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
  have key := aux_sym_6006 G d e h S Γ hc hconn (fun q => ((φ q - φ (p.1, σ p.1) : ℝ) : ℂ))
    (fun q hq => (ofRealCLM.analyticAt _).comp ((han q hq).sub analyticAt_const))
    ⟨p.1, σ, (h1 _ (mem_ball_self hr)).continuousAt, Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw =>
      ⟨h2 w hw, by
        rw [isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (fun w hw => (hd w hw).differentiableWithinAt) h0 hw (mem_ball_self hr), sub_self, ofReal_zero]⟩⟩
  intro q hq
  rw [sub_eq_zero.1 (ofReal_eq_zero.1 (key p hp)), sub_eq_zero.1 (ofReal_eq_zero.1 (key q hq))]

section
variable {E E' m n m' n' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

theorem of_matrix_complex_lem_12 {f : E → Matrix m n ℝ} {s : Set E} (hf : matrixDef_329 ℝ f s) {β : E' → E} {u : E'} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) : matrixDef_329 ℝ (fun t => f (β t)) {u} := fun i j _ hx =>
  hx ▸ AnalyticAt.comp (f := β) (hf i j _ hu) hβ.restrictScalars

theorem complex_deriv_eq_of_matrix_lem_7 {f : E → Matrix m n ℝ} {s : Set E} (hf : matrixDef_329 ℝ f s) {β : ℂ → E} {u : ℂ} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) (w : ℂ) : aux_sym_1133 ℝ (fun t => f (β t)) u w = aux_sym_1133 ℝ f (β u) (fderiv ℂ β u w) ∧
      aux_sym_1133 ℝ (fun t => f (β t)) u (I * w) = aux_sym_1133 ℝ f (β u) (I • fderiv ℂ β u w) := by
  have h := fun w => deriv_eq_lem_19 (fun i j => (hf i j _ hu).differentiableAt) (hβ.differentiableAt.restrictScalars ℝ) w
  rw [hβ.differentiableAt.fderiv_restrictScalars ℝ] at h
  exact ⟨h w, by rw [← map_smul]; exact h _⟩

theorem eq_of_matrix_linear_map_lem_18 [Fintype m] [Fintype n] (T : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) {f : E → Matrix m n ℝ} {s : Set E}
    (hf : matrixDef_329 ℝ f s) : matrixDef_329 ℝ (fun x => T (f x)) s ∧ ∀ x ∈ s, ∀ w, aux_sym_1133 ℝ (fun x => T (f x)) x w = T (aux_sym_1133 ℝ f x w) :=
  ⟨fun i j x hx => of_matrix_linear_map_lem_11 ((entryLinearMap ℝ ℝ i j).comp T) fun a b => hf a b x hx, fun x hx w => by
    ext i j
    exact deriv_eq_of_matrix_linear_map_lem ((entryLinearMap ℝ ℝ i j).comp T) (fun a b => (hf a b x hx).differentiableAt) w⟩
end

theorem complex_analytic_of_subgroup_lem {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {S : Set (aux_sym_953 G d e)} {Γ : Subgroup (aux_sym_5458 G)}
    (X : AuxStruct325 S Γ g) {q : aux_sym_953 G d e} (hq : q ∈ S) : AnalyticAt ℂ (fun q : aux_sym_953 G d e => X.pr q.2.1) q :=
  AnalyticAt.comp (f := fun q : aux_sym_953 G d e => q.2.1) (X.aux_sym_5420 q hq).1 (analyticAt_fst.comp analyticAt_snd)

theorem aux_lem_26655 : auxDef_8898 := by
  intro u1 _ aux_sym_725 aux_sym_10616 aux_sym_9236 aux_sym_9322 G d e _ _ h S Γ hc hconn g X p _ _ R K hK
  let Λ : Submodule ℤ (p → ℤ) := (K.restrictScalars ℤ).comap ((Int.castAddHom ℚ).toIntLinearMap.compLeft p)
  have hΛ : ∀ b, b ∈ Λ ↔ (fun i => (b i : ℚ)) ∈ K := fun _ => Iff.rfl
  have hst : ∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    rw [hΛ]
    convert hK γ _ ((hΛ b).1 hb) using 1
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨r, B, hB, hinj, hC⟩ := aux_sym_10616 p Λ
  set B' := B.map (Int.cast : ℤ → ℝ) with hB'
  have hcol : ∀ j, (fun i => B i j) ∈ Λ := fun j => (hB _).2 ⟨Pi.single j 1, by rw [mulVec_single_one]; rfl⟩
  have h_step_4819 : ∀ b ∈ Λ, (fun i => (b i : ℝ)) ∈ LinearMap.range B'.mulVecLin := fun b hb => by
    obtain ⟨k, rfl⟩ := (hB b).1 hb
    refine ⟨fun j => (k j : ℝ), funext fun i => ?_⟩
    simp [hB', mulVec, dotProduct]
  have aux_sym_2720 : Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ))) =
      LinearMap.range B'.mulVecLin := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨n, hn⟩, h1⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      choose b hb using h1
      have hb' : ∀ i, (b i : ℚ) = n * x i := fun i => by simpa using hb i
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn)
      have := (LinearMap.range B'.mulVecLin).smul_mem (n : ℝ)⁻¹
        (h_step_4819 b ((hΛ b).2 (by rw [funext hb']; exact K.smul_mem (n : ℚ) hx)))
      refine Set.mem_of_eq_of_mem (funext fun i => ?_) this
      have h2 : (b i : ℝ) = n * x i := by exact_mod_cast hb' i
      simp [h2, hn']
    · rw [range_mulVecLin]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨_, (hΛ _).1 (hcol j), funext fun i => by simp [hB']⟩
  let L : Submodule ℝ (AuxNs196 g ℝ) := (LinearMap.range (mulLeftLinearMap (Fin r) ℝ B')).comap
    ((mulRightLinearMap p ℝ B').comp R.aux_sym_9310)
  have hL : ∀ q ∈ S, ∀ q' ∈ S, aux_sym_10930 (X.pr q.2.1) - aux_sym_10930 (X.pr q'.2.1) ∈ L := fun q hq q' hq' => by
    choose c hc' using fun j => Submodule.span_le.2 (Set.image_subset_iff.2 h_step_4819)
      (aux_sym_9236 G d e h S Γ hc hconn g X p R Λ hst q hq q' hq' _ (hcol j))
    exact ⟨of fun k j => c j k, by ext i j; exact congrFun (hc' j) i⟩
  have aH : matrixDef_329 ℝ (fun v => mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v)) (aux_sym_7103 g) := fun i j v aux_sym_6589 =>
    AnalyticAt.aeval_mvPolynomial (f := fun v (x : aux_sym_8611 g × aux_sym_8611 g) => aux_sym_10930 v x.1 x.2)
      (fun x => (aux_sym_725 g).2.1 x.1 x.2 v aux_sym_6589) (R.Hp i j)
  let M : complexDef_360 g → Matrix (Fin r) p ℝ := fun v => B'ᵀ * mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v)
  let Ψ : complexDef_360 g → Matrix (Fin r) p ℝ := fun v => (M v * B')⁻¹ * M v
  obtain ⟨aux_sym_2996, h_step_47268⟩ := eq_of_matrix_linear_map_lem_18 (mulLeftLinearMap p ℝ B'ᵀ) aH
  obtain ⟨aG, aux_sym_3888⟩ := eq_of_matrix_linear_map_lem_18 (mulRightLinearMap (Fin r) ℝ B') (f := M) aux_sym_2996
  have hG : ∀ v ∈ aux_sym_7103 g, (M v * B').PosDef := fun v aux_sym_6589 => (R.pos v aux_sym_6589).conjTranspose_mul_mul_same hinj
  have hu : ∀ v ∈ aux_sym_7103 g, IsUnit (M v * B').det := fun v aux_sym_6589 => (hG v aux_sym_6589).det_pos.ne'.isUnit
  have h_step_37098 : matrixDef_329 ℝ Ψ (aux_sym_7103 g) := ((u1 ℝ _ _).1 _ _ _ _ M
    (((u1 ℝ _ _).2.2 _ (fun v => M v * B') aG).2.2 fun v aux_sym_6589 => (hu v aux_sym_6589).ne_zero) aux_sym_2996).1
  have h_step_26908 : ∀ v ∈ aux_sym_7103 g, ∀ w, aux_sym_1133 ℝ aux_sym_10930 v (I • w) ∈ L → aux_sym_1133 ℝ Ψ v w = 0 := by
    rintro v aux_sym_6589 w ⟨C, hC'⟩
    have ev := (aux_sym_725 g).1.mem_nhds aux_sym_6589
    have h1 : aux_sym_1133 ℝ M v w = Cᵀ * M v := by
      have h2 : (aux_sym_1133 ℝ (fun v => mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v)) v w)ᵀ = aux_sym_1133 ℝ (fun v => mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v)) v w :=
        eq_of_nhds_lem_7 (f := fun v => (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v))ᵀ) (Filter.mem_of_superset ev fun y hy => (R.pos y hy).1.eq) w
      have h3 : B' * C = R.aux_sym_9310 (aux_sym_1133 ℝ aux_sym_10930 v (I • w)) * B' := hC'
      refine (h_step_47268 v aux_sym_6589 w).trans ?_
      rw [mulLeftLinearMap_apply, ← h2, R.aux_sym_1508 v aux_sym_6589, transpose_mul, ← Matrix.mul_assoc, ← transpose_mul, ← h3,
        transpose_mul, show (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v))ᵀ = _ from (R.pos v aux_sym_6589).1.eq, Matrix.mul_assoc]
    have h4 : ∀ y ∈ aux_sym_7103 g, M y * B' * Ψ y = M y := fun y hy => mul_nonsing_inv_cancel_left _ _ (hu y hy)
    have h5 := ((u1 ℝ _ _).1 _ _ _ (fun v => M v * B') Ψ aG h_step_37098).2 v aux_sym_6589 w
    rw [eq_of_nhds_lem_7 (f' := M) (Filter.mem_of_superset ev h4), show aux_sym_1133 ℝ (fun v => M v * B') v w = _ from aux_sym_3888 v aux_sym_6589 w, h1,
      mulRightLinearMap_apply, Matrix.mul_assoc Cᵀ, Matrix.mul_assoc Cᵀ, h4 v aux_sym_6589, left_eq_add] at h5
    rw [← nonsing_inv_mul_cancel_left _ (aux_sym_1133 ℝ Ψ v w) (hu v aux_sym_6589), h5, Matrix.mul_zero]
  obtain ⟨q0, aux_sym_2439⟩ := hconn.nonempty
  have hΨ : ∀ q ∈ S, Ψ (X.pr q0.2.1) = Ψ (X.pr q.2.1) := fun q hq => by
    ext i j
    refine aux_sym_9322 G d e h S Γ hc hconn.isPreconnected (fun q => Ψ (X.pr q.2.1) i j)
      (fun q hq => of_matrix_complex_lem_12 h_step_37098 (complex_analytic_of_subgroup_lem X hq) (X.aux_sym_5420 q hq).2 i j q rfl) (fun β hβ hS => ?_) q0 aux_sym_2439 q hq
    have h0 := hS.self_of_nhds
    have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) 0 := AnalyticAt.comp (f := β) (complex_analytic_of_subgroup_lem X h0) hβ
    have h1 := mem_of_matrix_submodule_lem_11 L (fun i j => (of_matrix_complex_lem_12 (aux_sym_725 g).2.1 hτ (X.aux_sym_5420 _ h0).2 i j 0 rfl).differentiableAt) _
      (hS.mono fun t ht => hL _ ht _ h0) (I * 1)
    rw [(complex_deriv_eq_of_matrix_lem_7 (aux_sym_725 g).2.1 hτ (X.aux_sym_5420 _ h0).2 1).2] at h1
    exact congrFun (congrFun ((complex_deriv_eq_of_matrix_lem_7 h_step_37098 hτ (X.aux_sym_5420 _ h0).2 1).1.trans (h_step_26908 _ (X.aux_sym_5420 _ h0).2 _ h1)) i) j
  have h_step_55255 : Ψ (X.pr q0.2.1) * B' = 1 := by
    rw [Matrix.mul_assoc]
    exact nonsing_inv_mul _ (hu _ (X.aux_sym_5420 _ aux_sym_2439).2)
  have hsy : ∀ q ∈ S, (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (X.pr q.2.1)) * (B' * Ψ (X.pr q0.2.1))).IsSymm := fun q hq => by
    have h1 : (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (X.pr q.2.1)))ᵀ = _ := (R.pos _ (X.aux_sym_5420 q hq).2).1.eq
    have h2 : ((M (X.pr q.2.1) * B')⁻¹)ᵀ = _ := (hG _ (X.aux_sym_5420 q hq).2).inv.1.eq
    rw [hΨ q hq, IsSymm]
    simp only [Ψ, transpose_mul, h2]
    simp only [M, transpose_mul, transpose_transpose, h1, Matrix.mul_assoc]
  generalize Ψ (X.pr q0.2.1) = ψ at h_step_55255 hsy
  have hfix : ∀ (k : Type) (C : Matrix (Fin r) k ℝ), B' * ψ * (B' * C) = B' * C := fun k C => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ, h_step_55255, Matrix.one_mul]
  have hz : ∀ γ δ : Γ, γ * δ = 1 → R.ρ (X.π γ) * R.ρ (X.π δ) = 1 := fun γ δ e => by
    rw [← map_mul, ← map_mul, e, map_one, map_one]
  have hρ : ∀ γ : Γ, B' * ψ * (aux_sym_3459 (R.ρ (X.π γ)) * (B' * ψ)) = aux_sym_3459 (R.ρ (X.π γ)) * (B' * ψ) := fun γ => by
    obtain ⟨C, h1, -⟩ := hC _ _ (hz γ γ⁻¹ (mul_inv_cancel γ)) fun b hb => ⟨hst γ b hb, hst γ⁻¹ b hb⟩
    have h2 := congrArg (fun A => A.map (Int.castRingHom ℝ)) h1
    simp only [Matrix.map_mul] at h2
    rw [← Matrix.mul_assoc (aux_sym_3459 _), show aux_sym_3459 (R.ρ (X.π γ)) * B' = B' * aux_sym_3459 C from h2, Matrix.mul_assoc B' (aux_sym_3459 C) ψ, hfix]
  refine ⟨B' * ψ, hfix _ ψ, fun y => ?_, hsy, fun γ => ?_⟩
  · rw [aux_sym_2720]
    refine ⟨fun hy => ⟨ψ *ᵥ y, (mulVec_mulVec _ _ _).trans hy⟩, ?_⟩
    rintro ⟨c, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, h_step_55255, Matrix.mul_one]
  · have h1 := (hsy q0 aux_sym_2439).eq
    have h2 := (hsy _ (hc.aux_sym_940 γ.1 γ.2 q0 aux_sym_2439)).eq
    have h3 := R.pos _ (X.aux_sym_5420 _ (hc.aux_sym_940 γ.1 γ.2 q0 aux_sym_2439)).2
    have h4 : (aux_sym_3459 _)ᵀ * _ * aux_sym_3459 _ = _ := R.inv (X.π γ) _ (X.aux_sym_5420 _ aux_sym_2439).2
    have h5 : aux_sym_3459 (R.ρ (X.π γ)) * aux_sym_3459 (R.ρ (X.π γ⁻¹)) = 1 := by
      have := congrArg (fun A => A.map (Int.castRingHom ℝ)) (hz γ γ⁻¹ (mul_inv_cancel γ))
      simp only [Matrix.map_mul] at this
      exact this.trans (Matrix.map_one _ (map_zero _) (map_one _))
    have aux_sym_10106 := congrArg transpose (hρ γ⁻¹)
    have h7 := congrArg transpose h5
    have h_step_21241 := hfix _ ψ
    rw [← X.aux_sym_2144 γ q0 aux_sym_2439] at h4
    rw [transpose_mul, show (mvpolyMatrixDef_2 R.Hp _)ᵀ = _ from (R.pos _ (X.aux_sym_5420 _ aux_sym_2439).2).1.eq] at h1
    rw [transpose_mul, show (mvpolyMatrixDef_2 R.Hp _)ᵀ = _ from h3.1.eq] at h2
    rw [← hρ γ]
    refine (((isUnit_iff_isUnit_det _).2 h3.det_pos.ne'.isUnit).mul_right_inj).1 ?_
    simp only [aux_sym_5466] at h2 ⊢
    generalize B' * ψ = P, aux_sym_3459 (R.ρ (X.π γ)) = ρ, aux_sym_3459 (R.ρ (X.π γ⁻¹)) = σ, mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (X.pr q0.2.1)) = H,
      mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (X.pr (auxDef_2809 γ.1 q0.2.1))) = H' at *
    simp only [transpose_mul, transpose_one] at aux_sym_10106 h7
    have h_step_256 : H' * (P * ρ) = Pᵀ * σᵀ * (H * P) := by
      rw [← h1, ← Matrix.mul_assoc _ Pᵀ, aux_sym_10106, ← h4, ← Matrix.mul_assoc, ← h2]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc σᵀ, h7, Matrix.one_mul]
    rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc H' _ P, h_step_256]
    simp only [Matrix.mul_assoc, h_step_21241]

def matrixLinearMapDef_16 (R m n : Type) [CommRing R] : Matrix m n R ≃ₗ[R] (m × n → R) where
  toFun x i := x i.1 i.2
  invFun y := of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem matrix_eq_lem_24 {R m n : Type} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m m R)
    (x : Matrix m n R) : (blockDiagonal fun _ : n => A) *ᵥ matrixLinearMapDef_16 R m n x = matrixLinearMapDef_16 R m n (A * x) := by
  funext y
  show ∑ z, _ = ∑ j, _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

theorem aux_lem_21593 : auxDef_4484 := by
  intro aux_sym_6589 ht aux_sym_9323 G g r d e _ _ h S Γ hc hconn X K hK
  obtain ⟨⟨R, r1, -, aux_sym_1252⟩, -⟩ := aux_sym_6589 g
  obtain ⟨Z, aux_sym_7014, -, aux_sym_2634⟩ := (ht g _ (Fin r) R).2
  have aux_sym_5944 : ∀ (k : Type) [CommRing k] γ, (Z.ρ γ).map (Int.cast : ℤ → k) = blockDiagonal fun _ => aux_sym_2041 k γ :=
    fun k _ γ => by rw [aux_sym_7014, r1, blockDiagonal_map _ _ Int.cast_zero]; rfl
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_sym_9323 G d e h S Γ hc hconn g X.toAuxStruct325 _ Z (K.map (matrixLinearMapDef_16 ℚ _ _).toLinearMap) (by
    rintro γ _ ⟨x, hx, rfl⟩
    exact ⟨_, hK γ x hx, by rw [aux_sym_5944]; exact (matrix_eq_lem_24 _ _).symm⟩)
  have hm : ∀ x, P *ᵥ matrixLinearMapDef_16 ℝ _ _ x = matrixLinearMapDef_16 ℝ _ _ x ↔ x ∈ aux_sym_9204 ℝ K := fun x => by
    rw [p2, Submodule.map_coe, Set.image_image, aux_sym_9204, ← Submodule.apply_mem_span_image_iff_mem_span
      (f := (matrixLinearMapDef_16 ℝ _ _).toLinearMap) (matrixLinearMapDef_16 ℝ _ _).injective, Set.image_image]
    rfl
  have hn : ∀ (H : AuxNs196 g ℝ) (x y : aux_sym_8656 g r ℝ),
      traceDef_9 H x y = matrixLinearMapDef_16 ℝ _ _ x ⬝ᵥ (blockDiagonal fun _ => H) *ᵥ matrixLinearMapDef_16 ℝ _ _ y := fun H x y => by
    rw [matrix_eq_lem_24, traceDef_9, Matrix.mul_assoc, dotProduct, Fintype.sum_prod_type_right]
    rfl
  let T := (matrixLinearMapDef_16 ℝ (aux_sym_8611 g) (Fin r)).symm.toLinearMap ∘ₗ P.mulVecLin ∘ₗ (matrixLinearMapDef_16 ℝ (aux_sym_8611 g) (Fin r)).toLinearMap
  have hT : ∀ x, matrixLinearMapDef_16 ℝ _ _ (T x) = P *ᵥ matrixLinearMapDef_16 ℝ _ _ x := fun _ => rfl
  refine ⟨T, fun x => (hm _).1 (by rw [hT, mulVec_mulVec, p1]),
    fun x hx => (matrixLinearMapDef_16 ℝ _ _).injective ((hT x).trans ((hm x).2 hx)), fun γ x => (matrixLinearMapDef_16 ℝ _ _).injective ?_,
    fun p hp x y => ?_⟩
  · rw [hT, ← matrix_eq_lem_24, ← matrix_eq_lem_24, hT, mulVec_mulVec, mulVec_mulVec, ← aux_sym_5944]
    exact congrArg (· *ᵥ _) (aux_sym_2364 γ)
  · have h1 := (aux_sym_838 p hp).eq
    rw [transpose_mul, show (mvpolyMatrixDef_2 Z.Hp _)ᵀ = _ from (Z.pos _ (X.aux_sym_5420 p hp).2).1.eq, aux_sym_2634, aux_sym_1252] at h1
    rw [hn, hn, hT, hT, mulVec_mulVec, ← h1, ← mulVec_mulVec, dotProduct_mulVec _ Pᵀ, vecMul_transpose]

end aux_sym_2832.aux_sym_5475
