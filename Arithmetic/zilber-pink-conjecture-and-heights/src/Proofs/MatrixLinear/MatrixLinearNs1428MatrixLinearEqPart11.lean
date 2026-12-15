import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10
import Proofs.MatrixLinear.MatrixLinearNs1428SumEqMatrix
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_eq_lem_8734 : IsComplexAnalyticEqPred264 := by
  intro mvpolyPolyDef_950 prop_fld_68 prop_fld_1064 val_fld_236 val_fld_6094 val_fld_3018 polynomial_rings_le_lem_1056 g d e _ _ h S Γ hcov hconn g' X 𝔫 hn p hp 𝔪 hm
  set L := submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g' ℚ)) with hL
  let h_step_hyp_23598 : WittSubspaceNs134 g d e → AbelianHeightsNs14 g' ℝ := fun q => IsAbsExistsPred380 (X.pr q.2.1)
  have hsq : ∀ q ∈ S, h_step_hyp_23598 q * h_step_hyp_23598 q = -1 := fun q hq => (mvpolyPolyDef_950 g' _ (X.matrix_linear_eq_lem_6810 q hq).2).2.1.1
  have h_step_hyp_32212 : ∀ q ∈ S, PolynomialRingsNs74 (h_step_hyp_23598 q) L := fun q hq => hn.normal _ ⟨q, hq, rfl⟩
  have artin_galois_eq_lem_6832 : ∀ q ∈ S, h_step_hyp_23598 q - h_step_hyp_23598 p ∈ L := fun q hq => hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
  obtain ⟨hi1, norm_le_lem_352⟩ := polynomial_rings_le_lem_1056 g' (h_step_hyp_23598 p) L (hsq p hp) (val_fld_6094 g' 𝔫).1 (h_step_hyp_32212 p hp)
  set 𝔦 := (L ⊓ pp (h_step_hyp_23598 p)) ⊔ matrix_linear_exists_lem_284 ((L ⊓ pp (h_step_hyp_23598 p) : Submodule ℝ _) : Set (AbelianHeightsNs14 g' ℝ)) with h_step_hyp_30952
  have hle : ∀ L' : Submodule ℝ (AbelianHeightsNs14 g' ℝ), L ⊓ pp (h_step_hyp_23598 p) ≤ L' → (∀ a ∈ L', ∀ b ∈ L', a * b - b * a ∈ L') →
      𝔦 ≤ L' := fun L' h1 h2 => sup_le h1 (Submodule.span_le.2 (by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact h2 a (h1 ha) b (h1 hb)))
  have h_le_hyp_14560 := hle L inf_le_left (val_fld_6094 g' 𝔫).1
  have core_arithmetic_eq_of_has_deriv_lem := hle _ hm (val_fld_6094 g' 𝔪).1
  have hni : ∀ q ∈ S, PolynomialRingsNs74 (h_step_hyp_23598 q) 𝔦 := fun q hq a ha => by
    have := 𝔦.add_mem (hi1 a ha) (norm_le_lem_352 _ (artin_galois_eq_lem_6832 q hq) a ha)
    convert this using 1
    noncomm_ring
  have hcont : ContinuousOn h_step_hyp_23598 S := fun q hq => ContinuousAt.continuousWithinAt <|
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      ContinuousAt.comp (f := fun q : WittSubspaceNs134 g d e => X.pr q.2.1) ((prop_fld_68 g').2.1 i j _ (X.matrix_linear_eq_lem_6810 q hq).2).continuousAt
        (ContinuousAt.comp (f := fun q : WittSubspaceNs134 g d e => q.2.1) (X.matrix_linear_eq_lem_6810 q hq).1.continuousAt (by fun_prop))
  have h_eq_hyp_322 : ∀ q ∈ S, L ⊓ pp (h_step_hyp_23598 q) ≤ 𝔦 := fun q hq => by
    have h1 := val_fld_3018 g' _ S h_step_hyp_23598 L hconn.isPreconnected hcont (fun x hx => ⟨hsq x hx, h_step_hyp_32212 x hx⟩) q hq p hp
    have h2 := val_fld_3018 g' _ S h_step_hyp_23598 𝔦 hconn.isPreconnected hcont (fun x hx => ⟨hsq x hx, hni x hx⟩) q hq p hp
    have h3 : 𝔦 ⊓ pp (h_step_hyp_23598 p) = L ⊓ pp (h_step_hyp_23598 p) :=
      le_antisymm (inf_le_inf_right _ h_le_hyp_14560) (le_inf le_sup_left inf_le_right)
    have h4 : 𝔦 ⊓ pp (h_step_hyp_23598 q) = L ⊓ pp (h_step_hyp_23598 q) :=
      Submodule.eq_of_le_of_finrank_eq (inf_le_inf_right _ h_le_hyp_14560) (by rw [h1, h2, h3])
    rw [← h4]
    exact inf_le_left
  obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hcov.loc p.1 (hcov.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hc p hp (mem_ball_self hr)
  obtain ⟨han, hS⟩ := hB σ hσ
  have := val_fld_236 g d e h S Γ hcov hconn.isPreconnected g' X (submoduleDef_216 (𝔪 : Set (AbelianHeightsNs14 g' ℚ)))
    ⟨p.1, σ, han _ (mem_ball_self hr), Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => ⟨hS w hw, fun z => by
      have hφ : DifferentiableAt ℝ (fun y => X.pr (σ y).1) w :=
        ((AnalyticAt.comp (f := fun y => (σ y).1) (X.matrix_linear_eq_lem_6810 _ (hS w hw)).1
          (analyticAt_fst.comp (han w hw))).differentiableAt).restrictScalars ℝ
      have matrix_eq_zero_lem_168 : ∀ i j, DifferentiableAt ℝ (fun y => IsAbsExistsPred380 y i j) (X.pr (σ w).1) := fun i j =>
        ((prop_fld_68 g').2.1 i j _ (X.matrix_linear_eq_lem_6810 _ (hS w hw)).2).differentiableAt
      refine core_arithmetic_eq_of_has_deriv_lem (h_eq_hyp_322 _ (hS w hw) ⟨?_, ?_⟩)
      · exact matrix_linear_mem_of_diff_submodule_lem L (f := fun y => IsAbsExistsPred380 (X.pr (σ y).1)) (x := w)
          (fun i j => DifferentiableAt.comp (g := fun y => IsAbsExistsPred380 y i j) w (matrix_eq_zero_lem_168 i j) hφ) (h_step_hyp_23598 p)
          (by
            filter_upwards [isOpen_ball.mem_nhds hw] with y hy
            exact artin_galois_eq_lem_6832 (y, σ y) (hS y hy)) z
      · rw [deriv_eq_of_diff_matrix_lem_4 (φ := fun y => X.pr (σ y).1) (x := w) matrix_eq_zero_lem_168 hφ]
        exact (prop_fld_1064 g' _ (X.matrix_linear_eq_lem_6810 _ (hS w hw)).2 _).2⟩⟩
  refine hn.least 𝔪 ?_
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  exact this q hq q' hq'

theorem matrix_linear_eq_lem_9420 : IsComplexAnalyticEqPred206 := by
  intro prop_fld_68 val_fld_6520 val_fld_6444 val_fld_5036 val_fld_1522 val_fld_236 g d e _ _ h S Γ hcov hconn g' X p _ _ R Λ hΛ
  obtain ⟨r, B, hB, hinj, hC⟩ := val_fld_6520 p Λ
  set B' := B.map (Int.cast : ℤ → ℝ) with hB'
  obtain ⟨h_step_hyp_57654, h_deriv_sum_hyp_4⟩ := val_fld_6444 g' p (Fin r) R B' hinj
  have hinv : ∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', detLogMatrixDef (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (complexAnalyticDef_36 (X.π γ) v))) B' = detLogMatrixDef (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v)) B' := by
    intro γ v core_arithmetic_eq_lem_15176
    obtain ⟨C, val_fld_5610, val_fld_1540⟩ := hC (R.ρ (X.π γ)) (R.ρ (X.π γ⁻¹))
      (by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]) (fun b hb => ⟨hΛ γ b hb, hΛ γ⁻¹ b hb⟩)
    have h1 : (R.ρ (X.π γ)).map (Int.cast : ℤ → ℝ) * B' = B' * C.map (Int.cast : ℤ → ℝ) := by
      have := congrArg (fun A => A.map (Int.castRingHom ℝ)) val_fld_5610
      simp only [Matrix.map_mul] at this
      exact this
    have h2 : (C.map (Int.cast : ℤ → ℝ)).det ^ 2 = 1 := by
      have := (Int.castRingHom ℝ).map_det C
      rw [show C.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix C from rfl, ← this, ← map_pow, val_fld_1540, map_one]
    unfold detLogMatrixDef
    rw [← R.inv (X.π γ) v core_arithmetic_eq_lem_15176]
    have h3 : ∀ (H ρ : Matrix p p ℝ) (C' : Matrix (Fin r) (Fin r) ℝ), ρ * B' = B' * C' →
        B'ᵀ * (ρᵀ * H * ρ) * B' = C'ᵀ * (B'ᵀ * H * B') * C' := fun H ρ C' hh => by
      calc B'ᵀ * (ρᵀ * H * ρ) * B' = (ρ * B')ᵀ * H * (ρ * B') := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hh]; simp only [transpose_mul, Matrix.mul_assoc]
    rw [h3 _ _ _ h1, det_mul, det_mul, det_transpose, mul_right_comm, ← sq, h2, one_mul]
  obtain ⟨c, hc⟩ := val_fld_5036 g d e h S Γ hcov hconn.nonempty g' X _ h_step_hyp_57654 hinv
  obtain ⟨polynomial_rings_lt_lem_158, σ, hσ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := val_fld_1522 g d e h S Γ hcov g' X _ c h_step_hyp_57654.matrix_linear_eq_lem_6810.continuousOn hinv hc
  let L : Submodule ℝ (AbelianHeightsNs14 g' ℝ) :=
    { carrier := {a | ∃ C : Matrix (Fin r) (Fin r) ℝ, R.matrix_fld_24 a * B' = B' * C}
      add_mem' := by
        rintro a b ⟨C, h1⟩ ⟨C', h2⟩
        exact ⟨C + C', by rw [map_add, Matrix.add_mul, Matrix.mul_add, h1, h2]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro t a ⟨C, h1⟩
        exact ⟨t • C, by rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, h1]⟩ }
  have key := val_fld_236 g d e h S Γ hcov hconn.isPreconnected g' X L ⟨polynomial_rings_lt_lem_158, σ, hσ, by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12.eventually_nhds, hσ.eventually_analyticAt] with w hw h_step_hyp_43952
    refine ⟨hw.self_of_nhds.1, fun z => ?_⟩
    have hX := X.matrix_linear_eq_lem_6810 _ hw.self_of_nhds.1
    have hφ : AnalyticAt ℂ (fun y => X.pr (σ y).1) w :=
      AnalyticAt.comp (f := fun y => (σ y).1) hX.1 (analyticAt_fst.comp h_step_hyp_43952)
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have h0 : w + (0 : ℂ) • z = w := by simp
    have hτ : AnalyticAt ℂ (fun t : ℂ => X.pr (σ (w + t • z)).1) 0 :=
      AnalyticAt.comp_of_eq (g := fun y => X.pr (σ y).1) hφ hl h0
    have hcst : (fun t : ℂ => detLogMatrixDef (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (X.pr (σ (w + t • z)).1))) B') =ᶠ[𝓝 0] fun _ => c := by
      have := hl.continuousAt.tendsto
      rw [h0] at this
      exact (this.eventually hw).mono fun t ht => ht.2
    have hz : ∀ s : ℂ, (fun u => fderiv ℝ
        (fun t : ℂ => detLogMatrixDef (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (X.pr (σ (w + t • z)).1))) B') u s) =ᶠ[𝓝 0] fun _ => 0 := fun s =>
      (hcst.fderiv (𝕜 := ℝ)).mono fun u hu => by simp [hu]
    obtain ⟨C, hC⟩ := h_deriv_sum_hyp_4 _ 0 hτ (by rw [h0]; exact hX.2) (by
      unfold derivDef_38
      rw [(hz 1).fderiv_eq, (hz I).fderiv_eq]
      simp)
    refine ⟨C, ?_⟩
    have hd : HasFDerivAt (fun t : ℂ => w + t • z)
        (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have := deriv_eq_of_diff_matrix_lem_4 (𝕜 := ℝ) (f := fun y => IsAbsExistsPred380 (X.pr (σ y).1)) (φ := fun t : ℂ => w + t • z) (x := 0)
      (fun i j => by
        rw [h0]
        exact DifferentiableAt.comp (g := fun y => IsAbsExistsPred380 y i j) w ((prop_fld_68 g').2.1 i j _ hX.2).differentiableAt
          (hφ.differentiableAt.restrictScalars ℝ))
      hd.differentiableAt 1
    rw [this, hd.fderiv, h0] at hC
    simpa using hC⟩
  intro q hq q' hq' b hb
  obtain ⟨C, hC⟩ := key q hq q' hq'
  obtain ⟨k, rfl⟩ := (hB b).1 hb
  have h1 : (fun i => ((B *ᵥ k) i : ℝ)) = B' *ᵥ fun j => (k j : ℝ) := by
    funext i
    simp [hB', mulVec, dotProduct]
  have h2 : ∀ t : Fin r → ℝ, B' *ᵥ t = ∑ j, t j • fun i => ((B *ᵥ Pi.single j 1) i : ℝ) := fun t => by
    funext i
    simp [hB', mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [h1, mulVec_mulVec, hC, ← mulVec_mulVec, h2]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_image_of_mem (fun (b : p → ℤ) i => (b i : ℝ)) ((hB _).2 ⟨_, rfl⟩)))

theorem matrix_linear_eq_lem_4400 : core_arithmetic_eq_lem_2176 := by
  intro matrix_det_le_of_cont_lem hsum linear_recurrence_eq_lem_844 g d e _ _ h S Γ hcov hconn g' X q hq q' hq'
  obtain ⟨R, hρ, hd⟩ := matrix_det_le_of_cont_lem g'
  obtain ⟨R', h_le_hyp_10960, hd'⟩ := hsum g' _ (PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g') R
  have h_eq_hyp_4536 : ∀ (K : Type) [CommRing K] (A B : Matrix (PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g') (PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g') K),
      (blockDiagonal fun _ : PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g' => A) *ᵥ (fun x => B x.1 x.2) = fun x => (A * B) x.1 x.2 := by
    intro K _ A B
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let Λ : Submodule ℤ ((PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g') × (PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g') → ℤ) :=
    Submodule.span ℤ (Set.range fun γ : Γ => fun x => R.ρ (X.π γ) x.1 x.2)
  have hΛ : ∀ γ : Γ, ∀ b ∈ Λ, R'.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    refine Submodule.span_le (p := Λ.comap (R'.ρ (X.π γ)).mulVecLin) |>.2 ?_ hb
    rintro _ ⟨δ, rfl⟩
    refine Submodule.subset_span ⟨γ * δ, ?_⟩
    simp only [mulVecLin_apply, h_le_hyp_10960, h_eq_hyp_4536, map_mul]
  have key := linear_recurrence_eq_lem_844 g d e h S Γ hcov hconn g' X _ R' Λ hΛ q hq q' hq' _ (Submodule.subset_span ⟨1, rfl⟩)
  set a := IsAbsExistsPred380 (X.pr q.2.1) - IsAbsExistsPred380 (X.pr q'.2.1) with ha
  let Φ : ((PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g') × (PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g') → ℝ) →ₗ[ℝ] (AbelianHeightsNs14 g' ℝ → AbelianHeightsNs14 g' ℝ) :=
    { toFun := fun t b => of fun i j => ∑ y : PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g', t ((i, j), y) * b y.1 y.2
      map_add' := fun t t' => by
        funext b; ext i j
        simp only [of_apply, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c t => by
        funext b; ext i j
        simp only [of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
          mul_assoc] }
  have h_step_hyp_1538 : ∀ γ (x y : PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g'), R.ρ γ x y = γ.1 x.1 y.1 * (γ⁻¹).1 y.2 x.2 := fun γ x y => by
    have := congrFun (hρ γ (single y.1 y.2 1)) x
    have h2 : (fun e : PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g' => (single y.1 y.2 1 : AbelianHeightsNs14 g' ℤ) e.1 e.2) = Pi.single y 1 := by
      funext e
      simp only [single, of_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
    rw [h2, mulVec_single_one] at this
    rw [show R.ρ γ x y = _ from this, Matrix.mul_apply, Finset.sum_eq_single y.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  let A : Submodule ℝ (AbelianHeightsNs14 g' ℝ → AbelianHeightsNs14 g' ℝ) := Submodule.span ℝ (complexAnalyticDef_136 ℝ '' (X.π.range : Set (IsMultiplicativeSpectrumPoint g')))
  have hA : ∀ b ∈ Λ, Φ (fun i => (b i : ℝ)) ∈ A := fun b hb => by
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      refine Submodule.subset_span ⟨X.π γ, ⟨γ, rfl⟩, ?_⟩
      funext b; ext i j
      simp only [Φ, complexAnalyticDef_136, complexAnalyticDef_30, LinearMap.coe_mk, AddHom.coe_mk, of_apply, h_step_hyp_1538, Matrix.mul_apply, map_apply,
        Int.cast_mul, Finset.sum_mul]
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    | zero =>
      convert A.zero_mem using 1
      rw [← map_zero Φ]
      congr 1
      funext i
      simp
    | add x y _ _ hx hy =>
      rw [show (fun i => (((x + y) i : ℤ) : ℝ)) = (fun i => (x i : ℝ)) + fun i => (y i : ℝ) from
        funext fun i => by simp, map_add]
      exact A.add_mem hx hy
    | smul t x _ hx =>
      rw [show (fun i => (((t • x) i : ℤ) : ℝ)) = (t : ℝ) • fun i => (x i : ℝ) from
        funext fun i => by simp, map_smul]
      exact A.smul_mem _ hx
  have h1 := Submodule.span_le (p := A.comap Φ) |>.2 (by rintro _ ⟨b, hb, rfl⟩; exact hA b hb) key
  have h2 : (fun x : (PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g') × (PolynomialRingsNs1822 g' × PolynomialRingsNs1822 g') => ((R.ρ (X.π 1) x.1 x.2 : ℤ) : ℝ)) =
      fun x => (1 : Matrix _ _ ℝ) x.1 x.2 := by
    funext x
    simp [one_apply]
  rw [Submodule.mem_comap, h2, hd', h_eq_hyp_4536, mul_one] at h1
  obtain ⟨s, hs, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ).1 h1
  classical
  refine ⟨s, fun γ => if h : γ ∈ s then c ⟨γ, h⟩ else 0, fun γ hγ => hs hγ, fun b => ?_⟩
  have := congrFun hc b
  rw [Finset.sum_apply] at this
  simp only [Pi.smul_apply] at this
  rw [← Finset.sum_coe_sort]
  simp only [Finset.coe_mem, dif_pos]
  rw [this]
  ext i j
  exact (congrFun (hd a b) (i, j)).symm

end MatrixLinearNs2372.MatrixLinearNs1428
