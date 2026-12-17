import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixSubmodule28
import Proofs.Matrix.MatrixDetLinearMap13
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}
theorem aux_eq_lem_3513 (R : Type) [CommRing R] (γ δ : aux_sym_5458 g) : aux_sym_2041 R (γ * δ) = aux_sym_2041 R γ * aux_sym_2041 R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem aux_eq_lem_1694 (R : Type) [CommRing R] : aux_sym_2041 R (1 : aux_sym_5458 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
def aux_sym_5248 (R : Type) [Field R] (γ : aux_sym_5458 g) : Module.End R (AuxNs196 g R) :=
  LinearMap.mulRight R (aux_sym_2041 R γ⁻¹) ∘ₗ LinearMap.mulLeft R (aux_sym_2041 R γ)
theorem aux_eq_lem_9553 (R : Type) [CommRing R] (γ δ : aux_sym_5458 g) (b : AuxNs196 g R) : auxDef_13176 R γ (auxDef_13176 R δ b) = auxDef_13176 R (γ * δ) b := by
  simp only [auxDef_13176, _root_.mul_inv_rev, aux_eq_lem_3513, Matrix.mul_assoc]
theorem aux_sym_10022 (R : Type) [CommRing R] (b : AuxNs196 g R) : auxDef_13176 R 1 b = b := by
  simp only [auxDef_13176, inv_one, aux_eq_lem_1694, Matrix.one_mul, Matrix.mul_one]
theorem aux_sym_2938 (R : Type) [CommRing R] (γ : aux_sym_5458 g) (a b : AuxNs196 g R) : auxDef_13176 R γ (a * b) = auxDef_13176 R γ a * auxDef_13176 R γ b := by
  simp only [auxDef_13176, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (aux_sym_2041 R γ⁻¹), ← aux_eq_lem_3513, inv_mul_cancel, aux_eq_lem_1694, Matrix.one_mul]
theorem aux_eq_lem_2607 (γ : aux_sym_5458 g) : (aux_sym_2041 ℚ γ).map (Rat.castHom ℝ) = aux_sym_2041 ℝ γ := by
  ext i j
  simp [aux_sym_2041]
theorem aux_eq_lem_13815 (γ : aux_sym_5458 g) (b : AuxNs196 g ℚ) : (auxDef_13176 ℚ γ b).map (Rat.castHom ℝ) = auxDef_13176 ℝ γ (b.map (Rat.castHom ℝ)) := by
  simp only [auxDef_13176, Matrix.map_mul, aux_eq_lem_2607]

theorem aux_lem_11766 : auxDef_11418 := by
  intro aux_sym_7167 aux_sym_725 aux_sym_9967 a3 aux_sym_10867 G d e _ _ h S Γ hcov hconn g X 𝔫 hn
  constructor
  · have hle : ∀ a ∈ aux_sym_2134 (𝔫 : Set (AuxNs196 g ℚ)), a ∈ 𝔫 := fun a ha => Submodule.span_le (p := 𝔫.toSubmodule) |>.2 (by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact 𝔫.lie_mem hx hy) ha
    let 𝔡 : Lie g := { aux_sym_2134 (𝔫 : Set (AuxNs196 g ℚ)) with
      lie_mem' := fun hx hy => Submodule.subset_span ⟨_, hle _ hx, _, hle _ hy, rfl⟩ }
    obtain ⟨p, hp⟩ := hconn.nonempty
    refine aux_sym_10867 G d e h S Γ hcov hconn g X 𝔫 hn p hp 𝔡 ((a3 g _ _ (aux_sym_7167 g _ (X.aux_sym_5420 p hp).2).2.1 ((aux_sym_9967 g 𝔫).2 hn.sp)
      (aux_sym_9967 g 𝔫).1 (hn.normal _ ⟨p, hp, rfl⟩)).trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    show x * y - y * x ∈ submoduleDef_92 (𝔡 : Set (AuxNs196 g ℚ))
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
    let 𝔪 : Lie g := { 𝔫.toSubmodule.comap (aux_sym_5248 ℚ (X.π γ)) with
      lie_mem' := fun {x y} hx hy => by
        show aux_sym_5248 ℚ (X.π γ) (x * y - y * x) ∈ 𝔫
        rw [map_sub]
        show auxDef_13176 ℚ _ _ - auxDef_13176 ℚ _ _ ∈ 𝔫
        rw [aux_sym_2938, aux_sym_2938]
        exact 𝔫.lie_mem hx hy }
    refine hn.least 𝔪 ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have h1 := Submodule.span_le (p := (submoduleDef_92 𝔪).comap (aux_sym_5248 ℝ (X.π γ)⁻¹)) |>.2 (by
      rintro _ ⟨a, ha, rfl⟩
      refine Submodule.subset_span ⟨auxDef_13176 ℚ (X.π γ)⁻¹ a, ?_, aux_eq_lem_13815 _ a⟩
      show auxDef_13176 ℚ _ _ ∈ 𝔫
      rwa [aux_eq_lem_9553, mul_inv_cancel, aux_sym_10022])
      (hn.diff _ ⟨_, hcov.aux_sym_940 γ.1 γ.2 p hp, rfl⟩ _ ⟨_, hcov.aux_sym_940 γ.1 γ.2 q hq, rfl⟩)
    rw [Submodule.mem_comap, map_sub] at h1
    have h2 : ∀ p ∈ S, aux_sym_5248 ℝ (X.π γ)⁻¹ (aux_sym_10930 (X.pr (auxDef_2809 γ.1 p.2.1))) = aux_sym_10930 (X.pr p.2.1) := fun p hp => by
      show auxDef_13176 ℝ _ _ = _
      rw [X.aux_sym_2144 γ p hp, ((aux_sym_725 g).2.2 _).2 _ (X.aux_sym_5420 p hp).2, aux_eq_lem_9553, inv_mul_cancel, aux_sym_10022]
    rw [← h2 p hp, ← h2 q hq]
    exact h1

theorem aux_lem_667 : auxDef_5119 := by
  intro aux_sym_6589 ht aux_sym_9236 G d e _ _ h S Γ hcov hconn g X p _ _ R q hq q' hq'
  obtain ⟨aux_sym_6736, h1, h_step_48525⟩ := (aux_sym_6589 g).2
  obtain ⟨Z, hρ, hd⟩ := ((ht g p Unit R).1 aux_sym_6736).1
  obtain ⟨Z', h_step_39170, hd', -⟩ := (ht g _ (p ⊕ Unit) Z).2
  have h_step_26231 : ∀ (K : Type) [CommRing K] (A B : Matrix (p ⊕ Unit) (p ⊕ Unit) K),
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
    simp only [mulVecLin_apply, h_step_39170, h_step_26231, map_mul]
  have key := aux_sym_9236 G d e h S Γ hcov hconn g X _ Z' Λ hΛ q hq q' hq' _ (Submodule.subset_span ⟨1, rfl⟩)
  let Φ : ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) →ₗ[ℝ] Matrix p p ℝ :=
    { toFun := fun t => (of fun i j => t (.inl i, .inl j)) - t (.inr (), .inr ()) • 1
      map_add' := fun t t' => by ext i j; simp; ring
      map_smul' := fun c t => by ext i j; simp; ring }
  set A := Submodule.span ℝ (Set.range fun γ : Γ => aux_sym_3459 (R.ρ (X.π γ)) - 1) with hA
  let ι : ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) →ₗ[ℤ] ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) :=
    (Int.castAddHom ℝ).toIntLinearMap.compLeft _
  have h2 := Submodule.span_le (p := A.comap Φ) |>.2 (by
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.span_le (p := ((A.comap Φ).restrictScalars ℤ).comap ι) |>.2 ?_ hb
    rintro _ ⟨γ, rfl⟩
    refine Submodule.subset_span ⟨γ, ?_⟩
    ext i j
    simp [Φ, ι, hρ, h1, aux_sym_3459]) key
  have h3 : (fun x : (p ⊕ Unit) × (p ⊕ Unit) => ((Z.ρ (X.π 1) x.1 x.2 : ℤ) : ℝ)) =
      fun x => (1 : Matrix _ _ ℝ) x.1 x.2 := by
    funext x
    simp [one_apply]
  rw [Submodule.mem_comap, h3, hd', h_step_26231, mul_one, hd, h_step_48525] at h2
  convert h2 using 1
  ext i j
  simp [Φ]

theorem submodule_iff_lem_19 {Γ : Type} [Group Γ] (π : Γ →* aux_sym_5458 g) (R : Type) [Field R] (a : AuxNs196 g R) : finsetSumDef_98 π R a ↔
    (a, LieAlgebra.ad R _ a) ∈ Submodule.span R (Set.range fun γ => (aux_sym_2041 R (π γ), aux_sym_5248 R (π γ)) - 1) := by
  have h : ∀ (s : Finset Γ) (t : Γ → R), (a, LieAlgebra.ad R _ a) = ∑ γ ∈ s, t γ • ((aux_sym_2041 R (π γ), aux_sym_5248 R (π γ)) - 1) ↔
      a = ∑ γ ∈ s, t γ • (aux_sym_2041 R (π γ) - 1) ∧ ∀ b, a * b - b * a = ∑ γ ∈ s, t γ • (auxDef_13176 R (π γ) b - b) := fun s t => by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, LinearMap.ext_iff]
    simp only [LinearMap.sum_apply]
    rfl
  refine ⟨fun ⟨s, t, h1⟩ => (h s t).2 h1 ▸ sum_mem fun γ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩),
    fun h1 => ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  exact ⟨c.support, c, (h _ _).1 hc.symm⟩

theorem aux_lem_15275 : auxDef_12165 := by
  intro aux_sym_5150 aux_sym_6589 ht aux_sym_9344 h_step_40469 G d e _ _ h S Γ hcov hconn g X
  obtain ⟨R, hρ, hd⟩ := aux_sym_5150 g
  obtain ⟨V, hV, hV', -⟩ := (aux_sym_6589 g).1
  obtain ⟨Z, aux_sym_5944, hZ'⟩ := ((ht g _ _ V).1 R).1
  have h_step_1308 : ∀ γ (x y : aux_sym_8611 g × aux_sym_8611 g), R.ρ γ x y = γ.1 x.1 y.1 * (γ⁻¹).1 y.2 x.2 := fun γ x y => by
    have := congrFun (hρ γ (single y.1 y.2 1)) x
    have h2 : (fun e : aux_sym_8611 g × aux_sym_8611 g => (single y.1 y.2 1 : AuxNs196 g ℤ) e.1 e.2) = Pi.single y 1 := by
      funext e
      simp only [single, of_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
    rw [h2, mulVec_single_one] at this
    rw [show R.ρ γ x y = _ from this, Matrix.mul_apply, Finset.sum_eq_single y.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  have h_step_49983 : ∀ γ (b : AuxNs196 g ℝ) i j, (aux_sym_3459 (R.ρ γ) *ᵥ fun e => b e.1 e.2) (i, j) = auxDef_13176 ℝ γ b i j := fun γ b i j => by
    simp only [aux_sym_3459, mulVec, dotProduct, auxDef_13176, aux_sym_2041, h_step_1308, Matrix.mul_apply, map_apply, Int.cast_mul, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h1 : ∀ q ∈ S, ∀ q' ∈ S, finsetSumDef_98 X.π ℝ (aux_sym_10930 (X.pr q.2.1) - aux_sym_10930 (X.pr q'.2.1)) := fun q hq q' hq' => by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h_step_40469 G d e h S Γ hcov hconn g X _ Z q hq q' hq')
    rw [hZ', hV', Finsupp.sum] at hc
    refine ⟨c.support, c, ?_, fun b => ?_⟩
    · ext i j
      have := congrFun (congrFun hc (.inl i)) (.inl j)
      simpa [Matrix.sum_apply, aux_sym_5944, hV, aux_sym_3459, aux_sym_2041, one_apply] using this.symm
    · have h2 : R.aux_sym_9310 (aux_sym_10930 (X.pr q.2.1) - aux_sym_10930 (X.pr q'.2.1)) = ∑ γ ∈ c.support, c γ • (aux_sym_3459 (R.ρ (X.π γ)) - 1) := by
        ext i j
        have := congrFun (congrFun hc (.inr i)) (.inr j)
        simpa [Matrix.sum_apply, aux_sym_5944, aux_sym_3459, one_apply] using this.symm
      ext i j
      rw [← congrFun (hd _ b) (i, j), h2, sum_mulVec]
      simp only [Finset.sum_apply, Matrix.sum_apply, smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply, Pi.sub_apply,
        h_step_49983, Matrix.smul_apply, Matrix.sub_apply]
  refine ⟨h1, fun 𝔫 hn a ha => (submodule_iff_lem_19 _ _ _).2 ?_⟩
  set I := Submodule.span ℚ (Set.range fun γ : Γ => (aux_sym_2041 ℚ (X.π γ), aux_sym_5248 ℚ (X.π γ)) - 1) with hI
  have hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := fun x hx y hy => by
    have := Submodule.mul_mem_mul hx hy
    rw [hI, Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩
    have h2 : (aux_sym_2041 ℚ (X.π (γ * δ)), aux_sym_5248 ℚ (X.π (γ * δ))) =
        (aux_sym_2041 ℚ (X.π γ), aux_sym_5248 ℚ (X.π γ)) * (aux_sym_2041 ℚ (X.π δ), aux_sym_5248 ℚ (X.π δ)) := by
      rw [map_mul]
      exact Prod.ext (aux_eq_lem_3513 _ _ _) (LinearMap.ext fun b => (aux_eq_lem_9553 ℚ _ _ b).symm)
    have h3 := I.sub_mem (I.sub_mem (Submodule.subset_span ⟨γ * δ, rfl⟩) (Submodule.subset_span ⟨γ, rfl⟩))
      (Submodule.subset_span ⟨δ, rfl⟩)
    beta_reduce at h3 ⊢
    rw [h2] at h3
    have h4 : ∀ u w : AuxNs196 g ℚ × Module.End ℚ (AuxNs196 g ℚ), (u - 1) * (w - 1) = u * w - 1 - (u - 1) - (w - 1) :=
      fun u w => by noncomm_ring
    rw [h4]
    exact h3
  let 𝔪 : Lie g := { I.comap (LinearMap.id.prod (LieAlgebra.ad ℚ (AuxNs196 g ℚ)).toLinearMap) with
    lie_mem' := fun {x y} hx hy => by
      show (⁅x, y⁆, LieAlgebra.ad ℚ _ ⁅x, y⁆) ∈ I
      rw [LieHom.map_lie]
      exact I.sub_mem (hmul _ hx _ hy) (hmul _ hy _ hx) }
  refine hn.least 𝔪 ?_ ha
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  refine (aux_sym_9344 g _ _).2 fun l => Submodule.subset_span ((submodule_iff_lem_19 _ _ (Matrix.map _ l)).1 ?_)
  obtain ⟨s, t, h2, h3⟩ := h1 q hq q' hq'
  have hl : ∀ (x : ℝ) (y : ℚ), l (x * y) = l x * y := fun x y => by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hs : ∀ F : Γ → AuxNs196 g ℚ, (∑ γ ∈ s, t γ • (F γ).map (Rat.castHom ℝ)).map l = ∑ γ ∈ s, l (t γ) • F γ := fun F => by
    ext i j
    simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, Rat.coe_castHom, hl]
  have hsub : ∀ A B : AuxNs196 g ℚ, (A - B).map (Rat.castHom ℝ) = A.map (Rat.castHom ℝ) - B.map (Rat.castHom ℝ) :=
    fun A B => by ext i j; simp
  beta_reduce
  generalize aux_sym_10930 (X.pr q.2.1) - aux_sym_10930 (X.pr q'.2.1) = a at h2 h3
  clear * - hl hs hsub h2 h3
  refine ⟨s, fun γ => l (t γ), ?_, fun b => ?_⟩
  · rw [← hs, h2]
    simp only [hsub, aux_eq_lem_2607, Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))]
  · rw [← hs]
    simp only [hsub, aux_eq_lem_13815]
    rw [← h3]
    ext i j
    simp only [map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, Rat.coe_castHom, mul_comm ((b i _ : ℚ) : ℝ),
      hl, mul_comm (b i _)]

end aux_sym_2832.aux_sym_5475
