import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428MvpolyPolyTot
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}
theorem matrix_eq_lem_660 (R : Type) [CommRing R] (γ δ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 R (γ * δ) = complexAnalyticDef_30 R γ * complexAnalyticDef_30 R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem matrix_eq_lem_334 (R : Type) [CommRing R] : complexAnalyticDef_30 R (1 : IsMultiplicativeSpectrumPoint g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
def matrixDef_478 (R : Type) [Field R] (γ : IsMultiplicativeSpectrumPoint g) : Module.End R (AbelianHeightsNs14 g R) :=
  LinearMap.mulRight R (complexAnalyticDef_30 R γ⁻¹) ∘ₗ LinearMap.mulLeft R (complexAnalyticDef_30 R γ)
theorem matrix_eq_lem_1760 (R : Type) [CommRing R] (γ δ : IsMultiplicativeSpectrumPoint g) (b : AbelianHeightsNs14 g R) : complexAnalyticDef_136 R γ (complexAnalyticDef_136 R δ b) = complexAnalyticDef_136 R (γ * δ) b := by
  simp only [complexAnalyticDef_136, _root_.mul_inv_rev, matrix_eq_lem_660, Matrix.mul_assoc]
theorem core_arithmetic_eq_lem_23376 (R : Type) [CommRing R] (b : AbelianHeightsNs14 g R) : complexAnalyticDef_136 R 1 b = b := by
  simp only [complexAnalyticDef_136, inv_one, matrix_eq_lem_334, Matrix.one_mul, Matrix.mul_one]
theorem core_arithmetic_eq_lem_6512 (R : Type) [CommRing R] (γ : IsMultiplicativeSpectrumPoint g) (a b : AbelianHeightsNs14 g R) : complexAnalyticDef_136 R γ (a * b) = complexAnalyticDef_136 R γ a * complexAnalyticDef_136 R γ b := by
  simp only [complexAnalyticDef_136, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (complexAnalyticDef_30 R γ⁻¹), ← matrix_eq_lem_660, inv_mul_cancel, matrix_eq_lem_334, Matrix.one_mul]
theorem matrix_linear_eq_lem_2112 (γ : IsMultiplicativeSpectrumPoint g) : (complexAnalyticDef_30 ℚ γ).map (Rat.castHom ℝ) = complexAnalyticDef_30 ℝ γ := by
  ext i j
  simp [complexAnalyticDef_30]
theorem matrix_eq_lem_2532 (γ : IsMultiplicativeSpectrumPoint g) (b : AbelianHeightsNs14 g ℚ) : (complexAnalyticDef_136 ℚ γ b).map (Rat.castHom ℝ) = complexAnalyticDef_136 ℝ γ (b.map (Rat.castHom ℝ)) := by
  simp only [complexAnalyticDef_136, Matrix.map_mul, matrix_linear_eq_lem_2112]

theorem matrix_linear_mem_lem_986 : IsMatrixLinearEqPred1604 := by
  intro mvpolyPolyDef_950 prop_fld_68 val_fld_6094 a3 matrix_linear_eq_zero_lem_1696 G d e _ _ h S Γ hcov hconn g X 𝔫 hn
  constructor
  · have hle : ∀ a ∈ matrix_linear_exists_lem_284 (𝔫 : Set (AbelianHeightsNs14 g ℚ)), a ∈ 𝔫 := fun a ha => Submodule.span_le (p := 𝔫.toSubmodule) |>.2 (by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact 𝔫.lie_mem hx hy) ha
    let 𝔡 : Lie g := { matrix_linear_exists_lem_284 (𝔫 : Set (AbelianHeightsNs14 g ℚ)) with
      lie_mem' := fun hx hy => Submodule.subset_span ⟨_, hle _ hx, _, hle _ hy, rfl⟩ }
    obtain ⟨p, hp⟩ := hconn.nonempty
    refine matrix_linear_eq_zero_lem_1696 G d e h S Γ hcov hconn g X 𝔫 hn p hp 𝔡 ((a3 g _ _ (mvpolyPolyDef_950 g _ (X.matrix_linear_eq_lem_6810 p hp).2).2.1 ((val_fld_6094 g 𝔫).2 hn.sp)
      (val_fld_6094 g 𝔫).1 (hn.normal _ ⟨p, hp, rfl⟩)).trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    show x * y - y * x ∈ submoduleDef_216 (𝔡 : Set (AbelianHeightsNs14 g ℚ))
    clear hp hn
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, rfl⟩ := hy
        refine Submodule.subset_span ⟨a * b - b * a, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, ?_⟩
        ext i j
        simp [Matrix.mul_apply]
      | zero => simp
      | add y z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
      | smul t y _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
    | zero => simp
    | add x z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
    | smul t x _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
  · intro γ
    let 𝔪 : Lie g := { 𝔫.toSubmodule.comap (matrixDef_478 ℚ (X.π γ)) with
      lie_mem' := fun {x y} hx hy => by
        show matrixDef_478 ℚ (X.π γ) (x * y - y * x) ∈ 𝔫
        rw [map_sub]
        show complexAnalyticDef_136 ℚ _ _ - complexAnalyticDef_136 ℚ _ _ ∈ 𝔫
        rw [core_arithmetic_eq_lem_6512, core_arithmetic_eq_lem_6512]
        exact 𝔫.lie_mem hx hy }
    refine hn.least 𝔪 ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have h1 := Submodule.span_le (p := (submoduleDef_216 𝔪).comap (matrixDef_478 ℝ (X.π γ)⁻¹)) |>.2 (by
      rintro _ ⟨a, ha, rfl⟩
      refine Submodule.subset_span ⟨complexAnalyticDef_136 ℚ (X.π γ)⁻¹ a, ?_, matrix_eq_lem_2532 _ a⟩
      show complexAnalyticDef_136 ℚ _ _ ∈ 𝔫
      rwa [matrix_eq_lem_1760, mul_inv_cancel, core_arithmetic_eq_lem_23376])
      (hn.diff _ ⟨_, hcov.schemes_curves_eq_lem_248 γ.1 γ.2 p hp, rfl⟩ _ ⟨_, hcov.schemes_curves_eq_lem_248 γ.1 γ.2 q hq, rfl⟩)
    rw [Submodule.mem_comap, map_sub] at h1
    have h2 : ∀ p ∈ S, matrixDef_478 ℝ (X.π γ)⁻¹ (IsAbsExistsPred380 (X.pr (complexAnalyticDef_36 γ.1 p.2.1))) = IsAbsExistsPred380 (X.pr p.2.1) := fun p hp => by
      show complexAnalyticDef_136 ℝ _ _ = _
      rw [X.zmod_eq_lem_226 γ p hp, ((prop_fld_68 g).2.2 _).2 _ (X.matrix_linear_eq_lem_6810 p hp).2, matrix_eq_lem_1760, inv_mul_cancel, core_arithmetic_eq_lem_23376]
    rw [← h2 p hp, ← h2 q hq]
    exact h1

theorem matrix_linear_eq_lem_246 : IsMatrixLinearEqPred672 := by
  intro core_arithmetic_eq_lem_15176 ht linear_recurrence_eq_lem_844 G d e _ _ h S Γ hcov hconn g X p _ _ R q hq q' hq'
  obtain ⟨ArtinGaloisNs1956, h1, h_eq_hyp_8490⟩ := (core_arithmetic_eq_lem_15176 g).2
  obtain ⟨Z, hρ, hd⟩ := ((ht g p Unit R).1 ArtinGaloisNs1956).1
  obtain ⟨Z', h_le_hyp_10960, hd', -⟩ := (ht g _ (p ⊕ Unit) Z).2
  have h_eq_hyp_4536 : ∀ (K : Type) [CommRing K] (A B : Matrix (p ⊕ Unit) (p ⊕ Unit) K),
      (blockDiagonal fun _ : p ⊕ Unit => A) *ᵥ (fun x => B x.1 x.2) = fun x => (A * B) x.1 x.2 := by
    intro K _ A B
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let Λ : Submodule ℤ ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) :=
    Submodule.span ℤ (Set.range fun γ : Γ => fun x => Z.ρ (X.π γ) x.1 x.2)
  have hΛ : ∀ γ : Γ, ∀ b ∈ Λ, Z'.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    refine Submodule.span_le (p := Λ.comap (Z'.ρ (X.π γ)).mulVecLin) |>.2 ?_ hb
    rintro _ ⟨δ, rfl⟩
    refine Submodule.subset_span ⟨γ * δ, ?_⟩
    simp only [mulVecLin_apply, h_le_hyp_10960, h_eq_hyp_4536, map_mul]
  have key := linear_recurrence_eq_lem_844 G d e h S Γ hcov hconn g X _ Z' Λ hΛ q hq q' hq' _ (Submodule.subset_span ⟨1, rfl⟩)
  let Φ : ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) →ₗ[ℝ] Matrix p p ℝ :=
    { toFun := fun t => (of fun i j => t (.inl i, .inl j)) - t (.inr (), .inr ()) • 1
      map_add' := fun t t' => by ext i j; simp; ring
      map_smul' := fun c t => by ext i j; simp; ring }
  set A := Submodule.span ℝ (Set.range fun γ : Γ => card_iff_lem_18 (R.ρ (X.π γ)) - 1) with hA
  let ι : ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) →ₗ[ℤ] ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) :=
    (Int.castAddHom ℝ).toIntLinearMap.compLeft _
  have h2 := Submodule.span_le (p := A.comap Φ) |>.2 (by
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.span_le (p := ((A.comap Φ).restrictScalars ℤ).comap ι) |>.2 ?_ hb
    rintro _ ⟨γ, rfl⟩
    refine Submodule.subset_span ⟨γ, ?_⟩
    ext i j
    simp [Φ, ι, hρ, h1, card_iff_lem_18]) key
  have h3 : (fun x : (p ⊕ Unit) × (p ⊕ Unit) => ((Z.ρ (X.π 1) x.1 x.2 : ℤ) : ℝ)) =
      fun x => (1 : Matrix _ _ ℝ) x.1 x.2 := by
    funext x
    simp [one_apply]
  rw [Submodule.mem_comap, h3, hd', h_eq_hyp_4536, mul_one, hd, h_eq_hyp_8490] at h2
  convert h2 using 1
  ext i j
  simp [Φ]

theorem submodule_iff_lem_188 {Γ : Type} [Group Γ] (π : Γ →* IsMultiplicativeSpectrumPoint g) (R : Type) [Field R] (a : AbelianHeightsNs14 g R) : IsSumExistsPred90 π R a ↔
    (a, LieAlgebra.ad R _ a) ∈ Submodule.span R (Set.range fun γ => (complexAnalyticDef_30 R (π γ), matrixDef_478 R (π γ)) - 1) := by
  have h : ∀ (s : Finset Γ) (t : Γ → R), (a, LieAlgebra.ad R _ a) = ∑ γ ∈ s, t γ • ((complexAnalyticDef_30 R (π γ), matrixDef_478 R (π γ)) - 1) ↔
      a = ∑ γ ∈ s, t γ • (complexAnalyticDef_30 R (π γ) - 1) ∧ ∀ b, a * b - b * a = ∑ γ ∈ s, t γ • (complexAnalyticDef_136 R (π γ) b - b) := fun s t => by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, LinearMap.ext_iff]
    simp only [LinearMap.sum_apply]
    rfl
  refine ⟨fun ⟨s, t, h1⟩ => (h s t).2 h1 ▸ sum_mem fun γ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩),
    fun h1 => ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  exact ⟨c.support, c, (h _ _).1 hc.symm⟩

theorem matrix_linear_eq_lem_6480 : IsMatrixLinearEqPred1704 := by
  intro matrix_det_le_of_cont_lem core_arithmetic_eq_lem_15176 ht val_fld_5704 h_step_hyp_45828 G d e _ _ h S Γ hcov hconn g X
  obtain ⟨R, hρ, hd⟩ := matrix_det_le_of_cont_lem g
  obtain ⟨V, hV, hV', -⟩ := (core_arithmetic_eq_lem_15176 g).1
  obtain ⟨Z, IsConvexMeasureExistsPred82, hZ'⟩ := ((ht g _ _ V).1 R).1
  have h_step_hyp_1538 : ∀ γ (x y : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g), R.ρ γ x y = γ.1 x.1 y.1 * (γ⁻¹).1 y.2 x.2 := fun γ x y => by
    have := congrFun (hρ γ (single y.1 y.2 1)) x
    have h2 : (fun e : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g => (single y.1 y.2 1 : AbelianHeightsNs14 g ℤ) e.1 e.2) = Pi.single y 1 := by
      funext e
      simp only [single, of_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
    rw [h2, mulVec_single_one] at this
    rw [show R.ρ γ x y = _ from this, Matrix.mul_apply, Finset.sum_eq_single y.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  have h_le_hyp_13792 : ∀ γ (b : AbelianHeightsNs14 g ℝ) i j, (card_iff_lem_18 (R.ρ γ) *ᵥ fun e => b e.1 e.2) (i, j) = complexAnalyticDef_136 ℝ γ b i j := fun γ b i j => by
    simp only [card_iff_lem_18, mulVec, dotProduct, complexAnalyticDef_136, complexAnalyticDef_30, h_step_hyp_1538, Matrix.mul_apply, map_apply, Int.cast_mul, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h1 : ∀ q ∈ S, ∀ q' ∈ S, IsSumExistsPred90 X.π ℝ (IsAbsExistsPred380 (X.pr q.2.1) - IsAbsExistsPred380 (X.pr q'.2.1)) := fun q hq q' hq' => by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h_step_hyp_45828 G d e h S Γ hcov hconn g X _ Z q hq q' hq')
    rw [hZ', hV', Finsupp.sum] at hc
    refine ⟨c.support, c, ?_, fun b => ?_⟩
    · ext i j
      have := congrFun (congrFun hc (.inl i)) (.inl j)
      simpa [Matrix.sum_apply, IsConvexMeasureExistsPred82, hV, card_iff_lem_18, complexAnalyticDef_30, one_apply] using this.symm
    · have h2 : R.matrix_fld_24 (IsAbsExistsPred380 (X.pr q.2.1) - IsAbsExistsPred380 (X.pr q'.2.1)) = ∑ γ ∈ c.support, c γ • (card_iff_lem_18 (R.ρ (X.π γ)) - 1) := by
        ext i j
        have := congrFun (congrFun hc (.inr i)) (.inr j)
        simpa [Matrix.sum_apply, IsConvexMeasureExistsPred82, card_iff_lem_18, one_apply] using this.symm
      ext i j
      rw [← congrFun (hd _ b) (i, j), h2, sum_mulVec]
      simp only [Finset.sum_apply, Matrix.sum_apply, smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply, Pi.sub_apply,
        h_le_hyp_13792, Matrix.smul_apply, Matrix.sub_apply]
  refine ⟨h1, fun 𝔫 hn a ha => (submodule_iff_lem_188 _ _ _).2 ?_⟩
  set I := Submodule.span ℚ (Set.range fun γ : Γ => (complexAnalyticDef_30 ℚ (X.π γ), matrixDef_478 ℚ (X.π γ)) - 1) with hI
  have hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := fun x hx y hy => by
    have := Submodule.mul_mem_mul hx hy
    rw [hI, Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩
    have h2 : (complexAnalyticDef_30 ℚ (X.π (γ * δ)), matrixDef_478 ℚ (X.π (γ * δ))) =
        (complexAnalyticDef_30 ℚ (X.π γ), matrixDef_478 ℚ (X.π γ)) * (complexAnalyticDef_30 ℚ (X.π δ), matrixDef_478 ℚ (X.π δ)) := by
      rw [map_mul]
      exact Prod.ext (matrix_eq_lem_660 _ _ _) (LinearMap.ext fun b => (matrix_eq_lem_1760 ℚ _ _ b).symm)
    have h3 := I.sub_mem (I.sub_mem (Submodule.subset_span ⟨γ * δ, rfl⟩) (Submodule.subset_span ⟨γ, rfl⟩))
      (Submodule.subset_span ⟨δ, rfl⟩)
    beta_reduce at h3 ⊢
    rw [h2] at h3
    have h4 : ∀ u w : AbelianHeightsNs14 g ℚ × Module.End ℚ (AbelianHeightsNs14 g ℚ), (u - 1) * (w - 1) = u * w - 1 - (u - 1) - (w - 1) :=
      fun u w => by noncomm_ring
    rw [h4]
    exact h3
  let 𝔪 : Lie g := { I.comap (LinearMap.id.prod (LieAlgebra.ad ℚ (AbelianHeightsNs14 g ℚ)).toLinearMap) with
    lie_mem' := fun {x y} hx hy => by
      show (⁅x, y⁆, LieAlgebra.ad ℚ _ ⁅x, y⁆) ∈ I
      rw [LieHom.map_lie]
      exact I.sub_mem (hmul _ hx _ hy) (hmul _ hy _ hx) }
  refine hn.least 𝔪 ?_ ha
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  refine (val_fld_5704 g _ _).2 fun l => Submodule.subset_span ((submodule_iff_lem_188 _ _ (Matrix.map _ l)).1 ?_)
  obtain ⟨s, t, h2, h3⟩ := h1 q hq q' hq'
  have hl : ∀ (x : ℝ) (y : ℚ), l (x * y) = l x * y := fun x y => by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hs : ∀ F : Γ → AbelianHeightsNs14 g ℚ, (∑ γ ∈ s, t γ • (F γ).map (Rat.castHom ℝ)).map l = ∑ γ ∈ s, l (t γ) • F γ := fun F => by
    ext i j
    simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, Rat.coe_castHom, hl]
  have hsub : ∀ A B : AbelianHeightsNs14 g ℚ, (A - B).map (Rat.castHom ℝ) = A.map (Rat.castHom ℝ) - B.map (Rat.castHom ℝ) :=
    fun A B => by ext i j; simp
  beta_reduce
  generalize IsAbsExistsPred380 (X.pr q.2.1) - IsAbsExistsPred380 (X.pr q'.2.1) = a at h2 h3
  clear * - hl hs hsub h2 h3
  refine ⟨s, fun γ => l (t γ), ?_, fun b => ?_⟩
  · rw [← hs, h2]
    simp only [hsub, matrix_linear_eq_lem_2112, Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))]
  · rw [← hs]
    simp only [hsub, matrix_eq_lem_2532]
    rw [← h3]
    ext i j
    simp only [map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, Rat.coe_castHom, mul_comm ((b i _ : ℚ) : ℝ),
      hl, mul_comm (b i _)]

end OptimalSubvarieties.MatrixLinearNs1428
