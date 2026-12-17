import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet115
import Proofs.Matrix.MatrixSubmoduleLinearMapEq15
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_20513 : auxDef_10999 := by
  intro aux_sym_7167 aux_sym_725 aux_sym_5151 aux_sym_791 aux_sym_9967 aux_sym_5123 aux_sym_6135 g d e _ _ h S Γ hcov hconn g' X 𝔫 hn p hp 𝔪 hm
  set L := submoduleDef_92 (𝔫 : Set (AuxNs196 g' ℚ)) with hL
  let h_step_20908 : aux_sym_953 g d e → AuxNs196 g' ℝ := fun q => aux_sym_10930 (X.pr q.2.1)
  have hsq : ∀ q ∈ S, h_step_20908 q * h_step_20908 q = -1 := fun q hq => (aux_sym_7167 g' _ (X.aux_sym_5420 q hq).2).2.1.1
  have h_step_28412 : ∀ q ∈ S, AuxNs285 (h_step_20908 q) L := fun q hq => hn.normal _ ⟨q, hq, rfl⟩
  have aux_sym_7270 : ∀ q ∈ S, h_step_20908 q - h_step_20908 p ∈ L := fun q hq => hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
  obtain ⟨hi1, aux_sym_3241⟩ := aux_sym_6135 g' (h_step_20908 p) L (hsq p hp) (aux_sym_9967 g' 𝔫).1 (h_step_28412 p hp)
  set 𝔦 := (L ⊓ pp (h_step_20908 p)) ⊔ aux_sym_2134 ((L ⊓ pp (h_step_20908 p) : Submodule ℝ _) : Set (AuxNs196 g' ℝ)) with h_step_27314
  have hle : ∀ L' : Submodule ℝ (AuxNs196 g' ℝ), L ⊓ pp (h_step_20908 p) ≤ L' → (∀ a ∈ L', ∀ b ∈ L', a * b - b * a ∈ L') →
      𝔦 ≤ L' := fun L' h1 h2 => sup_le h1 (Submodule.span_le.2 (by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact h2 a (h1 ha) b (h1 hb)))
  have h_step_52682 := hle L inf_le_left (aux_sym_9967 g' 𝔫).1
  have aux_sym_6739 := hle _ hm (aux_sym_9967 g' 𝔪).1
  have hni : ∀ q ∈ S, AuxNs285 (h_step_20908 q) 𝔦 := fun q hq a ha => by
    have := 𝔦.add_mem (hi1 a ha) (aux_sym_3241 _ (aux_sym_7270 q hq) a ha)
    convert this using 1
    noncomm_ring
  have hcont : ContinuousOn h_step_20908 S := fun q hq => ContinuousAt.continuousWithinAt <|
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      ContinuousAt.comp (f := fun q : aux_sym_953 g d e => X.pr q.2.1) ((aux_sym_725 g').2.1 i j _ (X.aux_sym_5420 q hq).2).continuousAt
        (ContinuousAt.comp (f := fun q : aux_sym_953 g d e => q.2.1) (X.aux_sym_5420 q hq).1.continuousAt (by fun_prop))
  have h_step_2030 : ∀ q ∈ S, L ⊓ pp (h_step_20908 q) ≤ 𝔦 := fun q hq => by
    have h1 := aux_sym_5123 g' _ S h_step_20908 L hconn.isPreconnected hcont (fun x hx => ⟨hsq x hx, h_step_28412 x hx⟩) q hq p hp
    have h2 := aux_sym_5123 g' _ S h_step_20908 𝔦 hconn.isPreconnected hcont (fun x hx => ⟨hsq x hx, hni x hx⟩) q hq p hp
    have h3 : 𝔦 ⊓ pp (h_step_20908 p) = L ⊓ pp (h_step_20908 p) :=
      le_antisymm (inf_le_inf_right _ h_step_52682) (le_inf le_sup_left inf_le_right)
    have h4 : 𝔦 ⊓ pp (h_step_20908 q) = L ⊓ pp (h_step_20908 q) :=
      Submodule.eq_of_le_of_finrank_eq (inf_le_inf_right _ h_step_52682) (by rw [h1, h2, h3])
    rw [← h4]
    exact inf_le_left
  obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hcov.loc p.1 (hcov.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hc p hp (mem_ball_self hr)
  obtain ⟨han, hS⟩ := hB σ hσ
  have := aux_sym_791 g d e h S Γ hcov hconn.isPreconnected g' X (submoduleDef_92 (𝔪 : Set (AuxNs196 g' ℚ)))
    ⟨p.1, σ, han _ (mem_ball_self hr), Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => ⟨hS w hw, fun z => by
      have hφ : DifferentiableAt ℝ (fun y => X.pr (σ y).1) w :=
        ((AnalyticAt.comp (f := fun y => (σ y).1) (X.aux_sym_5420 _ (hS w hw)).1
          (analyticAt_fst.comp (han w hw))).differentiableAt).restrictScalars ℝ
      have aux_sym_5952 : ∀ i j, DifferentiableAt ℝ (fun y => aux_sym_10930 y i j) (X.pr (σ w).1) := fun i j =>
        ((aux_sym_725 g').2.1 i j _ (X.aux_sym_5420 _ (hS w hw)).2).differentiableAt
      refine aux_sym_6739 (h_step_2030 _ (hS w hw) ⟨?_, ?_⟩)
      · exact mem_of_matrix_submodule_lem_11 L (f := fun y => aux_sym_10930 (X.pr (σ y).1)) (x := w)
          (fun i j => DifferentiableAt.comp (g := fun y => aux_sym_10930 y i j) w (aux_sym_5952 i j) hφ) (h_step_20908 p)
          (by
            filter_upwards [isOpen_ball.mem_nhds hw] with y hy
            exact aux_sym_7270 (y, σ y) (hS y hy)) z
      · rw [deriv_eq_lem_19 (φ := fun y => X.pr (σ y).1) (x := w) aux_sym_5952 hφ]
        exact (aux_sym_5151 g' _ (X.aux_sym_5420 _ (hS w hw)).2 _).2⟩⟩
  refine hn.least 𝔪 ?_
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  exact this q hq q' hq'

theorem aux_lem_22272 : aux_decl_787 := by
  intro aux_sym_725 aux_sym_10616 aux_sym_10527 aux_sym_8262 aux_sym_2707 aux_sym_791 g d e _ _ h S Γ hcov hconn g' X p _ _ R Λ hΛ
  obtain ⟨r, B, hB, hinj, hC⟩ := aux_sym_10616 p Λ
  set B' := B.map (Int.cast : ℤ → ℝ) with hB'
  obtain ⟨h_step_51029, h_step_51591⟩ := aux_sym_10527 g' p (Fin r) R B' hinj
  have hinv : ∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', matrixDetLogDef_2 (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (auxDef_2809 (X.π γ) v))) B' = matrixDetLogDef_2 (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v)) B' := by
    intro γ v aux_sym_6589
    obtain ⟨C, aux_sym_9197, aux_sym_2752⟩ := hC (R.ρ (X.π γ)) (R.ρ (X.π γ⁻¹))
      (by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]) (fun b hb => ⟨hΛ γ b hb, hΛ γ⁻¹ b hb⟩)
    have h1 : (R.ρ (X.π γ)).map (Int.cast : ℤ → ℝ) * B' = B' * C.map (Int.cast : ℤ → ℝ) := by
      have := congrArg (fun A => A.map (Int.castRingHom ℝ)) aux_sym_9197
      simp only [Matrix.map_mul] at this
      exact this
    have h2 : (C.map (Int.cast : ℤ → ℝ)).det ^ 2 = 1 := by
      have := (Int.castRingHom ℝ).map_det C
      rw [show C.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix C from rfl, ← this, ← map_pow, aux_sym_2752, map_one]
    unfold matrixDetLogDef_2
    rw [← R.inv (X.π γ) v aux_sym_6589]
    have h3 : ∀ (H ρ : Matrix p p ℝ) (C' : Matrix (Fin r) (Fin r) ℝ), ρ * B' = B' * C' →
        B'ᵀ * (ρᵀ * H * ρ) * B' = C'ᵀ * (B'ᵀ * H * B') * C' := fun H ρ C' hh => by
      calc B'ᵀ * (ρᵀ * H * ρ) * B' = (ρ * B')ᵀ * H * (ρ * B') := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hh]; simp only [transpose_mul, Matrix.mul_assoc]
    rw [h3 _ _ _ h1, det_mul, det_mul, det_transpose, mul_right_comm, ← sq, h2, one_mul]
  obtain ⟨c, hc⟩ := aux_sym_8262 g d e h S Γ hcov hconn.nonempty g' X _ h_step_51029 hinv
  obtain ⟨aux_sym_6643, σ, hσ, aux_sym_398⟩ := aux_sym_2707 g d e h S Γ hcov g' X _ c h_step_51029.aux_sym_5420.continuousOn hinv hc
  let L : Submodule ℝ (AuxNs196 g' ℝ) :=
    { carrier := {a | ∃ C : Matrix (Fin r) (Fin r) ℝ, R.aux_sym_9310 a * B' = B' * C}
      add_mem' := by
        rintro a b ⟨C, h1⟩ ⟨C', h2⟩
        exact ⟨C + C', by rw [map_add, Matrix.add_mul, Matrix.mul_add, h1, h2]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro t a ⟨C, h1⟩
        exact ⟨t • C, by rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, h1]⟩ }
  have key := aux_sym_791 g d e h S Γ hcov hconn.isPreconnected g' X L ⟨aux_sym_6643, σ, hσ, by
    filter_upwards [aux_sym_398.eventually_nhds, hσ.eventually_analyticAt] with w hw h_step_38827
    refine ⟨hw.self_of_nhds.1, fun z => ?_⟩
    have hX := X.aux_sym_5420 _ hw.self_of_nhds.1
    have hφ : AnalyticAt ℂ (fun y => X.pr (σ y).1) w :=
      AnalyticAt.comp (f := fun y => (σ y).1) hX.1 (analyticAt_fst.comp h_step_38827)
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have h0 : w + (0 : ℂ) • z = w := by simp
    have hτ : AnalyticAt ℂ (fun t : ℂ => X.pr (σ (w + t • z)).1) 0 :=
      AnalyticAt.comp_of_eq (g := fun y => X.pr (σ y).1) hφ hl h0
    have hcst : (fun t : ℂ => matrixDetLogDef_2 (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (X.pr (σ (w + t • z)).1))) B') =ᶠ[𝓝 0] fun _ => c := by
      have := hl.continuousAt.tendsto
      rw [h0] at this
      exact (this.eventually hw).mono fun t ht => ht.2
    have hz : ∀ s : ℂ, (fun u => fderiv ℝ
        (fun t : ℂ => matrixDetLogDef_2 (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (X.pr (σ (w + t • z)).1))) B') u s) =ᶠ[𝓝 0] fun _ => 0 := fun s =>
      (hcst.fderiv (𝕜 := ℝ)).mono fun u hu => by simp [hu]
    obtain ⟨C, hC⟩ := h_step_51591 _ 0 hτ (by rw [h0]; exact hX.2) (by
      unfold aux_sym_2369
      rw [(hz 1).fderiv_eq, (hz I).fderiv_eq]
      simp)
    refine ⟨C, ?_⟩
    have hd : HasFDerivAt (fun t : ℂ => w + t • z)
        (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have := deriv_eq_lem_19 (𝕜 := ℝ) (f := fun y => aux_sym_10930 (X.pr (σ y).1)) (φ := fun t : ℂ => w + t • z) (x := 0)
      (fun i j => by
        rw [h0]
        exact DifferentiableAt.comp (g := fun y => aux_sym_10930 y i j) w ((aux_sym_725 g').2.1 i j _ hX.2).differentiableAt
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

theorem aux_lem_10470 : aux_decl_494 := by
  intro aux_sym_5150 hsum aux_sym_9236 g d e _ _ h S Γ hcov hconn g' X q hq q' hq'
  obtain ⟨R, hρ, hd⟩ := aux_sym_5150 g'
  obtain ⟨R', h_step_39170, hd'⟩ := hsum g' _ (aux_sym_8611 g' × aux_sym_8611 g') R
  have h_step_26231 : ∀ (K : Type) [CommRing K] (A B : Matrix (aux_sym_8611 g' × aux_sym_8611 g') (aux_sym_8611 g' × aux_sym_8611 g') K),
      (blockDiagonal fun _ : aux_sym_8611 g' × aux_sym_8611 g' => A) *ᵥ (fun x => B x.1 x.2) = fun x => (A * B) x.1 x.2 := by
    intro K _ A B
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let Λ : Submodule ℤ ((aux_sym_8611 g' × aux_sym_8611 g') × (aux_sym_8611 g' × aux_sym_8611 g') → ℤ) :=
    Submodule.span ℤ (Set.range fun γ : Γ => fun x => R.ρ (X.π γ) x.1 x.2)
  have hΛ : ∀ γ : Γ, ∀ b ∈ Λ, R'.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    refine Submodule.span_le (p := Λ.comap (R'.ρ (X.π γ)).mulVecLin) |>.2 ?_ hb
    rintro _ ⟨δ, rfl⟩
    refine Submodule.subset_span ⟨γ * δ, ?_⟩
    simp only [mulVecLin_apply, h_step_39170, h_step_26231, map_mul]
  have key := aux_sym_9236 g d e h S Γ hcov hconn g' X _ R' Λ hΛ q hq q' hq' _ (Submodule.subset_span ⟨1, rfl⟩)
  set a := aux_sym_10930 (X.pr q.2.1) - aux_sym_10930 (X.pr q'.2.1) with ha
  let Φ : ((aux_sym_8611 g' × aux_sym_8611 g') × (aux_sym_8611 g' × aux_sym_8611 g') → ℝ) →ₗ[ℝ] (AuxNs196 g' ℝ → AuxNs196 g' ℝ) :=
    { toFun := fun t b => of fun i j => ∑ y : aux_sym_8611 g' × aux_sym_8611 g', t ((i, j), y) * b y.1 y.2
      map_add' := fun t t' => by
        funext b; ext i j
        simp only [of_apply, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c t => by
        funext b; ext i j
        simp only [of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
          mul_assoc] }
  have h_step_1308 : ∀ γ (x y : aux_sym_8611 g' × aux_sym_8611 g'), R.ρ γ x y = γ.1 x.1 y.1 * (γ⁻¹).1 y.2 x.2 := fun γ x y => by
    have := congrFun (hρ γ (single y.1 y.2 1)) x
    have h2 : (fun e : aux_sym_8611 g' × aux_sym_8611 g' => (single y.1 y.2 1 : AuxNs196 g' ℤ) e.1 e.2) = Pi.single y 1 := by
      funext e
      simp only [single, of_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
    rw [h2, mulVec_single_one] at this
    rw [show R.ρ γ x y = _ from this, Matrix.mul_apply, Finset.sum_eq_single y.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  let A : Submodule ℝ (AuxNs196 g' ℝ → AuxNs196 g' ℝ) := Submodule.span ℝ (auxDef_13176 ℝ '' (X.π.range : Set (aux_sym_5458 g')))
  have hA : ∀ b ∈ Λ, Φ (fun i => (b i : ℝ)) ∈ A := fun b hb => by
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      refine Submodule.subset_span ⟨X.π γ, ⟨γ, rfl⟩, ?_⟩
      funext b; ext i j
      simp only [Φ, auxDef_13176, aux_sym_2041, LinearMap.coe_mk, AddHom.coe_mk, of_apply, h_step_1308, Matrix.mul_apply, map_apply,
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
  have h2 : (fun x : (aux_sym_8611 g' × aux_sym_8611 g') × (aux_sym_8611 g' × aux_sym_8611 g') => ((R.ρ (X.π 1) x.1 x.2 : ℤ) : ℝ)) =
      fun x => (1 : Matrix _ _ ℝ) x.1 x.2 := by
    funext x
    simp [one_apply]
  rw [Submodule.mem_comap, h2, hd', h_step_26231, mul_one] at h1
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

end aux_sym_9078.aux_sym_5475
