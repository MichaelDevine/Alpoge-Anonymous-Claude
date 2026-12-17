import Proofs.Matrix.MatrixDetSubmoduleMem3
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_8961
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_mem_lem_669 (R : Type) [Field R] (γ : aux_sym_5458 g) : aux_sym_2041 R γ ∈ symplecticGroup (Fin g) R := by
  have h := congrArg (fun x : AuxNs196 g ℤ => x.map (Int.castRingHom R)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, map_J] at h
  exact SymplecticGroup.mem_iff.2 h
theorem aux_eq_lem_2959 (R : Type) [Field R] (γ : aux_sym_5458 g) : (aux_sym_2041 R γ)⁻¹ = aux_sym_2041 R γ⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← aux_eq_lem_3513, mul_inv_cancel, aux_eq_lem_1694])

theorem aux_lem_21410 : auxDef_5144 := by
  intro m1 aux_sym_1112 _ dg g r Γ _ π b c B L A a ha ⟨s₀, t₀, aux_sym_3145, h_step_32407⟩ x hx S hS
  classical
  let W := ℚ × ↥(matrixSubmoduleDef_12 g ℚ) × aux_sym_8656 g r ℚ × AuxNs4330 r ℚ
  let Y : W →ₗ[ℚ] AuxNs196 (g + r) ℚ := linearMapDef_123 m1 ℚ ∘ₗ LinearMap.id.prodMap ((matrixSubmoduleDef_12 g ℚ).subtype.prodMap LinearMap.id)
  have hY : ∀ w : W, Y w = aux_sym_241 w.1 w.2.1.1 w.2.2.1 w.2.2.2 := fun _ => rfl
  obtain ⟨n, ⟨β⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℚ W) := ⟨_, ⟨Module.finBasis ℚ W⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : Γ → AuxNs196 (g + r) ℚ, ∀ γ, G γ = aux_sym_175 (aux_sym_2041 ℚ (π γ)) (b γ) (c γ) := ⟨_, fun _ => rfl⟩
  have hc : ∀ γ (w : W), G γ * Y w * (G γ)⁻¹ - Y w = aux_sym_241 0 (auxDef_13176 ℚ (π γ) w.2.1.1 - w.2.1.1)
      (aux_sym_2041 ℚ (π γ) * w.2.2.1 - w.2.2.1 + (w.1 • b γ - auxDef_13176 ℚ (π γ) w.2.1.1 * b γ))
      (aux_sym_6869 (b γ) (aux_sym_2041 ℚ (π γ) * w.2.2.1) - (2 : ℚ)⁻¹ • aux_sym_6869 (b γ) (auxDef_13176 ℚ (π γ) w.2.1.1 * b γ) + (2 * w.1) • c γ) := by
    intro γ w
    obtain ⟨aux_sym_5336, -, aux_sym_5555⟩ := (aux_sym_1112 g r).1 ℚ
    have u := SymplecticGroup.symplectic_det ((aux_sym_5336 _).2 ⟨_, aux_mem_lem_669 ℚ (π γ), b γ, c γ, A.aux_sym_7843.aux_sym_4960 γ, hG γ⟩).1
    rw [hY, hG, (aux_sym_5555 _ (aux_mem_lem_669 ℚ (π γ)) (b γ) (c γ)).2.2 _ _ _ _ w.2.1.2, ← hG, Matrix.mul_nonsing_inv_cancel_right _ _ u,
      aux_lem_32800 m1, aux_eq_lem_2959, sub_self]
    congr 1 <;> rw [auxDef_13176] <;> abel
  have key : (fun k => aux_sym_241 0 a x S * Y (β k) - Y (β k) * aux_sym_241 0 a x S) ∈
      Submodule.span ℚ (Set.range fun γ k => G γ * Y (β k) * (G γ)⁻¹ - Y (β k)) := by
    refine mem_of_submodule_linear_map_lem_11 _ _ fun φ hφ => ?_
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin n → (ℚ × AuxNs196 g ℚ × aux_sym_8656 g r ℚ × AuxNs4330 r ℚ) →ₗ[ℚ] ℚ,
        ∀ F : Fin n → ℚ × AuxNs196 g ℚ × aux_sym_8656 g r ℚ × AuxNs4330 r ℚ, φ (fun k => linearMapDef_123 m1 ℚ (F k)) = ∑ k, ψ k (F k) :=
      ⟨fun k => φ ∘ₗ LinearMap.single ℚ (fun _ => AuxNs196 (g + r) ℚ) k ∘ₗ linearMapDef_123 m1 ℚ, fun F => by
        rw [← Finset.univ_sum_single (fun k => linearMapDef_123 m1 ℚ (F k)), map_sum]; rfl⟩
    obtain ⟨aux_sym_2052, aux_sym_11010, aux_sym_7854, hψ'⟩ : ∃ (aux_sym_2052 : Fin n → AuxNs196 g ℚ →ₗ[ℚ] ℚ) (aux_sym_11010 : Fin n → aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ)
        (aux_sym_7854 : Fin n → AuxNs4330 r ℚ →ₗ[ℚ] ℚ), ∀ (a' : Fin n → AuxNs196 g ℚ) (v' : Fin n → aux_sym_8656 g r ℚ) (S' : Fin n → AuxNs4330 r ℚ),
        φ (fun k => aux_sym_241 0 (a' k) (v' k) (S' k)) = ∑ k, (aux_sym_2052 k (a' k) + aux_sym_11010 k (v' k) + aux_sym_7854 k (S' k)) :=
      ⟨fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _, fun a' v' S' =>
        (hψ fun k => (0, a' k, v' k, S' k)).trans (Finset.sum_congr rfl fun k _ => by
          simp only [LinearMap.comp_apply, ← map_add, LinearMap.inr_apply, LinearMap.inl_apply, Prod.mk_add_mk,
            add_zero, zero_add])⟩
    have aux_sym_1012 : ∀ z : AuxNs196 g ℚ, aux_sym_2554 π fun γ => auxDef_13176 ℚ (π γ) z := fun z =>
      (aux_lem_28389.mul (of_matrix_lem_124 z)).mul fun i j => aux_sym_7896 (aux_lem_13236 (aux_lem_28389 i j)) fun γ => by simp only [map_inv]
    have hd := dg g r Γ π b c B L A (fun _ => ∑ k, (2 * (β k).1) • aux_sym_7854 k)
      (fun γ => ∑ k, (-(2 : ℚ)⁻¹) • ((matrixLinearMapDef_5 ℚ).compr₂ (aux_sym_7854 k)).compl₂
        (mulLeftLinearMap (Fin r) ℚ (auxDef_13176 ℚ (π γ) (β k).2.1.1)))
      (fun γ => ∑ k, ((β k).1 • aux_sym_11010 k - aux_sym_11010 k ∘ₗ mulLeftLinearMap (Fin r) ℚ (auxDef_13176 ℚ (π γ) (β k).2.1.1) +
        aux_sym_7854 k ∘ₗ (matrixLinearMapDef_5 ℚ).flip (aux_sym_2041 ℚ (π γ) * (β k).2.2.1)))
      (fun γ => ∑ k, (aux_sym_2052 k (auxDef_13176 ℚ (π γ) (β k).2.1.1 - (β k).2.1.1) + aux_sym_11010 k (aux_sym_2041 ℚ (π γ) * (β k).2.2.1 - (β k).2.2.1)))
      (fun _ => aux_mem_lem_346 _)
      (fun y z => aux_sym_7896 (aux_sym_5526 fun k => aux_lem_11858 (aux_mem_lem_346 (-(2 : ℚ)⁻¹))
        (((aux_sym_1012 (β k).2.1.1).mul (of_matrix_lem_124 z)).aux_sym_378 (aux_sym_7854 k ∘ₗ matrixLinearMapDef_5 ℚ y))) fun γ => by
          rw [LinearMap.sum_apply, LinearMap.sum_apply]; rfl)
      (fun y => aux_sym_7896 (aux_sym_5526 fun k => aux_lem_10668 (aux_lem_27638 (aux_mem_lem_346 ((β k).1 * aux_sym_11010 k y))
        (((aux_sym_1012 (β k).2.1.1).mul (of_matrix_lem_124 y)).aux_sym_378 (aux_sym_11010 k)))
        ((aux_lem_28389.mul (of_matrix_lem_124 (β k).2.2.1)).aux_sym_378 (aux_sym_7854 k ∘ₗ matrixLinearMapDef_5 ℚ y))) fun γ => by rw [LinearMap.sum_apply]; rfl)
      (aux_sym_5526 fun k => aux_lem_10668 (aux_sym_2554.aux_sym_378 (fun i j => aux_lem_27638 (aux_sym_1012 (β k).2.1.1 i j) (aux_mem_lem_346 _)) (aux_sym_2052 k))
        (aux_sym_2554.aux_sym_378 (fun i j => aux_lem_27638 ((aux_lem_28389.mul (of_matrix_lem_124 (β k).2.2.1)) i j) (aux_mem_lem_346 _)) (aux_sym_11010 k)))
      (fun γ => by
        have h1 := hφ _ (Submodule.subset_span ⟨γ, rfl⟩)
        simp only [hc] at h1
        rw [hψ'] at h1
        rw [← h1]
        simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.flip_apply, aux_eq_lem_14275,
          mulLeftLinearMap_apply, smul_eq_mul]
        ring)
    have e1 := (hd 1).1 S hS
    have e2 := ((hd 1).2.1 x hx).2
    have aux_sym_7858 : ∑ k, (aux_sym_2052 k (a * (β k).2.1.1 - (β k).2.1.1 * a) + aux_sym_11010 k (a * (β k).2.2.1)) = 0 := by
      have h1 : ∀ v : aux_sym_8656 g r ℚ, a * v = ∑ γ ∈ s₀, t₀ γ • (aux_sym_2041 ℚ (π γ) * v - v) := fun v => by
        conv_lhs => rw [aux_sym_3145]
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
      simp only [h_step_32407, h1, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun γ _ => by rw [← Finset.smul_sum, (hd γ).2.2, smul_zero]
    have aux_sym_755 := fun k => aux_lem_16282 m1 (c := 0) (v := x) (S := S) (c' := (β k).1) (a' := (β k).2.1.1) (v' := (β k).2.2.1)
      (S' := (β k).2.2.2) ha (β k).2.1.2
    simp only [hY, aux_sym_755]
    rw [hψ', ← add_zero (0 : ℚ), ← add_zero (0 + 0 : ℚ)]
    refine Eq.trans ?_ (congrArg₂ _ (congrArg₂ _ e1 e2) aux_sym_7858)
    simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, aux_eq_lem_14275, mulLeftLinearMap_apply, smul_eq_mul, map_one, auxDef_13176,
      inv_one, aux_eq_lem_1694, Matrix.one_mul, Matrix.mul_one]
    ring
  obtain ⟨t, ht⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 key
  refine ⟨t.support, t, fun Z ⟨aux_sym_5944, c₀, hc₀⟩ => ?_⟩
  obtain ⟨a', v', S', h1, -, rfl⟩ := ((m1 g r).2.1 ℚ Z (-c₀)).1 ⟨aux_sym_5944, by simpa only [neg_neg] using hc₀⟩
  have hD : (LinearMap.mulLeft ℚ (aux_sym_241 0 a x S) - LinearMap.mulRight ℚ (aux_sym_241 0 a x S)) ∘ₗ Y =
      ∑ γ ∈ t.support, t γ • (LinearMap.mulRight ℚ (G γ)⁻¹ ∘ₗ LinearMap.mulLeft ℚ (G γ) - LinearMap.id) ∘ₗ Y :=
    β.ext fun k => by
      have h2 := congrFun ht k
      rw [Finsupp.sum, Finset.sum_apply] at h2
      rw [LinearMap.sum_apply]
      exact h2.symm
  have h3 := LinearMap.congr_fun hD (-c₀, ⟨a', h1⟩, v', S')
  rw [LinearMap.sum_apply] at h3
  simp only [← hG]
  exact h3

open scoped MatrixOrder ComplexOrder in
theorem aux_lem_8953 : auxDef_10137 := by
  intro l1 aux_sym_10256 g r 𝔫 τ N x hn hN
  obtain ⟨hcc, -, hQ, aux_sym_6395, -⟩ := (l1 g).1 τ hn.1
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have ht : ∀ z : AuxNs196 g ℝ, (aux_sym_267 z)ᴴ = aux_sym_267 zᵀ := fun z => by ext i j; simp [aux_sym_267]
  have hQ' : aux_sym_267 (aux_sym_9137 τ) = (aux_sym_267 P)ᴴ * aux_sym_267 P := by rw [ht, ← aux_lem_7235, hP]; rfl
  have h_step_45035 : ∀ z : aux_sym_8656 g r ℂ, (zᴴ * (aux_sym_267 (aux_sym_9137 τ) * z)).trace = 0 → z = 0 := fun z hz => by
    rw [hQ', Matrix.mul_assoc, ← Matrix.mul_assoc zᴴ, ← conjTranspose_mul, trace_conjTranspose_mul_self_eq_zero_iff] at hz
    have h1 : aux_sym_267 (aux_sym_9137 τ)⁻¹ * aux_sym_267 (aux_sym_9137 τ) = 1 := by
      rw [← aux_lem_7235, Matrix.nonsing_inv_mul _ (by rw [aux_sym_6395]; exact isUnit_one)]
      exact Matrix.map_one _ ofReal_zero ofReal_one
    rw [← Matrix.one_mul z, ← h1, hQ', Matrix.mul_assoc, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.mul_zero]
  have hadj : ∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, ∃ a' ∈ aux_sym_2832.aux_sym_13 𝔫, aᴴ * aux_sym_267 (aux_sym_9137 τ) = aux_sym_267 (aux_sym_9137 τ) * a' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨A, hA, rfl⟩ := hz
      refine ⟨_, aux_mem_lem_520 ((aux_sym_10256 g 𝔫 τ hn).1 _ (of_matrix_submodule_lem_13 (U := 𝔫.toSubmodule) hA)), ?_⟩
      have aux_sym_2720 := eq_neg_of_add_eq_zero_left (aux_lem_22712 (Rat.castHom ℝ).toAddMonoidHom (hn.2.1 A hA))
      change (A.map (Rat.cast : ℚ → ℝ))ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * A.map (Rat.cast : ℚ → ℝ)) at aux_sym_2720
      rw [aux_sym_2832.toC, ← eq_of_matrix_lem_287, ht, ← aux_lem_7235, ← aux_lem_7235, aux_sym_9137, Matrix.mul_neg, ← Matrix.mul_assoc, aux_sym_2720, Matrix.neg_mul,
        Matrix.neg_mul, neg_neg, Matrix.mul_assoc (aux_sym_822 τ), Matrix.mul_assoc _ (aux_sym_822 τ), ← Matrix.mul_assoc (aux_sym_822 τ) (aux_sym_822 τ),
        hcc, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', h1, h2⟩ := hy
      obtain ⟨z', h3, h4⟩ := hz
      exact ⟨_, add_mem h1 h3, by rw [conjTranspose_add, Matrix.add_mul, h2, h4, Matrix.mul_add]⟩
    | smul t y _ hy =>
      obtain ⟨y', h1, h2⟩ := hy
      exact ⟨star t • y', Submodule.smul_mem _ _ h1, by rw [conjTranspose_smul, Matrix.smul_mul, h2, Matrix.mul_smul]⟩
  let β : LinearMap.BilinForm ℝ (aux_sym_8656 g r ℂ) := LinearMap.mk₂ ℝ (fun u w => (wᴴ * (aux_sym_267 (aux_sym_9137 τ) * u)).trace.re)
    (fun _ _ _ => by simp only [Matrix.mul_add, trace_add, add_re])
    (fun _ _ _ => by simp only [Matrix.mul_smul, trace_smul, smul_re])
    (fun _ _ _ => by simp only [conjTranspose_add, Matrix.add_mul, trace_add, add_re])
    (fun _ _ _ => by simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, smul_re])
  have hβ : ∀ u w, β u w = (wᴴ * (aux_sym_267 (aux_sym_9137 τ) * u)).trace.re := fun _ _ => rfl
  have hrefl : β.IsRefl := fun u w h => by
    rw [hβ] at h ⊢
    rw [← h, ← conj_re, ← star_def, ← trace_conjTranspose, hQ']
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h_step_6597 : ∀ y ∈ β.orthogonal (N.restrictScalars ℝ), ∀ z ∈ N, (yᴴ * (aux_sym_267 (aux_sym_9137 τ) * z)).trace = 0 := by
    intro y hy z hz
    have h1 : β z y = 0 := hy z hz
    have h2 : β (I • z) y = 0 := hy _ (N.smul_mem I hz)
    rw [hβ, Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, I_mul_re, neg_eq_zero] at h2
    exact Complex.ext h1 h2
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := N.restrictScalars ℝ) hrefl).2
    (Submodule.disjoint_def.2 fun z h1 h2 => h_step_45035 z (h_step_6597 z h2 z h1))
  obtain ⟨n, hn', y, hy, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
  refine ⟨y, by rwa [add_sub_cancel_right], fun a ha => h_step_45035 _ ?_⟩
  obtain ⟨a', h1, h2⟩ := hadj a ha
  have h3 : a * y ∈ N := by
    have := N.sub_mem (hN a ha).1 ((hN a ha).2 n hn')
    rwa [Matrix.mul_add, add_sub_cancel_left] at this
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, h2, Matrix.mul_assoc]
  exact h_step_6597 y hy _ ((hN a' h1).2 _ h3)

theorem trace_linear_map_eq_zero_lem (aux_sym_10256 : aux_sym_3740) {𝔫 : Lie g} {τ : aux_sym_3628 g} (hn : aux_sym_9078.aux_sym_5787 𝔫 τ) :
    (∀ Y ∈ aux_sym_2832.aux_sym_13 𝔫, (∀ Z ∈ aux_sym_2832.aux_sym_13 𝔫, (Z * Y).trace = 0) → Y = 0) ∧ ∃ p : AuxNs196 g ℂ →ₗ[ℂ] AuxNs196 g ℂ,
      ∀ Y, p Y ∈ aux_sym_2832.aux_sym_13 𝔫 ∧ ∀ Z ∈ aux_sym_2832.aux_sym_13 𝔫, (Z * (Y - p Y)).trace = 0 := by
  have h1 : ∀ Y ∈ aux_sym_2832.aux_sym_13 𝔫, (∀ Z ∈ aux_sym_2832.aux_sym_13 𝔫, (Z * Y).trace = 0) → Y = 0 := fun Y hY h =>
    (Submodule.mem_bot ℂ).1 (mem_of_matrix_submodule_lem_19 ⊥ Y fun l => by
      have h2 := (aux_sym_10256 g 𝔫 τ hn).2.1 _ (of_matrix_submodule_lem_13 (U := 𝔫.toSubmodule) (aux_lem_7480 hY l)) fun Z aux_sym_5944 =>
        le_of_matrix_submodule_lem (U := 𝔫.toSubmodule) (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ
          LinearMap.mulLeft ℝ ((Y.map l).map Rat.cast))) (fun A hA => by
            change ((Y.map l).map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ)).trace = 0
            have h3 : (Y.map l * A).trace = 0 := by
              rw [trace_mul_comm, ← eq_of_matrix_linear_map_lem_17, ← AddMonoidHom.map_trace l]
              exact (congrArg l (h _ (aux_mem_lem_975 hA))).trans (map_zero l)
            rw [← eq_of_matrix_lem_2]
            exact (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm.trans (by rw [h3, map_zero])) aux_sym_5944
      rw [← eq_of_matrix_lem_287, h2]
      exact (Submodule.mem_bot ℂ).2 (Matrix.map_zero _ ofReal_zero))
  let β : LinearMap.BilinForm ℂ (AuxNs196 g ℂ) := (LinearMap.mul ℂ (AuxNs196 g ℂ)).compr₂ (Matrix.traceLinearMap _ ℂ ℂ)
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := β) (W := aux_sym_2832.aux_sym_13 𝔫)
    fun u w h => (trace_mul_comm w u).trans h).2 (Submodule.disjoint_def.2 fun z h2 h3 => h1 z h2 h3)
  refine ⟨h1, (aux_sym_2832.aux_sym_13 𝔫).projection _ hc, fun Y => ⟨Submodule.projection_apply_mem hc Y, ?_⟩⟩
  refine (Submodule.projection_apply_eq_zero_iff hc).1 ?_
  rw [map_sub, Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc Y), sub_self]

theorem aux_eq_lem_13612 {𝔫 : Lie g} {a : AuxNs196 g ℂ}
    (h : ∀ z : AuxNs196 g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * aux_sym_2832.toC z = aux_sym_2832.toC z * a) (z : AuxNs196 g ℂ)
    (hz : ∀ b ∈ aux_sym_2832.aux_sym_13 𝔫, z * b = b * z) : a * z = z * a :=
  aux_iff_lem_1823.1 (mem_of_matrix_submodule_lem_19 (aux_sym_5619 a) z fun l => aux_iff_lem_1823.2 (h _ fun b hb => by
    rw [← eq_of_matrix_linear_map_lem_19, ← eq_of_matrix_linear_map_lem_17]
    exact congrArg (fun x : AuxNs196 g ℂ => x.map l) (hz _ (aux_mem_lem_975 hb))))

theorem aux_lem_30757 : auxDef_6890 := by
  intro _ aux_sym_10256 g 𝔫 τ a hn ha h1 h2
  obtain ⟨nd, p, hp⟩ := trace_linear_map_eq_zero_lem aux_sym_10256 hn
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := hp a
  generalize p a = n at aux_sym_5336 aux_sym_5555
  have s1 : aux_sym_2941 (a - n) := (matrixSubmoduleDef_12 g ℂ).sub_mem ha (of_complex_lem_507 hn.2.1 aux_sym_5336)
  have c1 : ∀ b ∈ aux_sym_2832.aux_sym_13 𝔫, (a - n) * b = b * (a - n) := fun b hb => by
    refine sub_eq_zero.1 (nd _ ?_ fun Z aux_sym_5944 => ?_)
    · convert (aux_sym_2832.aux_sym_13 𝔫).sub_mem (h2 b hb) (aux_lem_9387 aux_sym_5336 hb) using 1
      noncomm_ring
    · rw [← aux_sym_5555 _ (aux_lem_9387 hb aux_sym_5944)]
      generalize a - n = ζ
      simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc]
      rw [trace_mul_comm b, Matrix.mul_assoc]
  have c2 : ∀ z : AuxNs196 g ℂ, (∀ b ∈ aux_sym_2832.aux_sym_13 𝔫, z * b = b * z) → (a - n) * z = z * (a - n) := fun z hz => by
    rw [Matrix.sub_mul, Matrix.mul_sub, aux_eq_lem_13612 h1 z hz, hz n aux_sym_5336]
  refine ⟨a - n, by rwa [sub_sub_cancel], s1, ?_, c1, c2, fun y hy => ?_⟩
  · obtain ⟨A, hA, hA'⟩ := (aux_sym_10256 g 𝔫 τ hn).2.2.2.2.1
    have h3 := c2 (aux_sym_267 (aux_sym_822 τ - A)) fun b hb => aux_iff_lem_1823.1 (aux_lem_4604 (aux_sym_5619 _) (fun B hB => aux_iff_lem_1823.2 (by
      rw [aux_sym_2832.toC, ← eq_of_matrix_lem_287, ← aux_lem_7235, ← aux_lem_7235, (hA' _ (of_matrix_submodule_lem_13 (U := 𝔫.toSubmodule) hB)).1])) hb)
    rw [eq_of_matrix_lem_208, Matrix.mul_sub (a - n), Matrix.sub_mul _ _ (a - n), c1 _ (aux_mem_lem_520 hA)] at h3
    exact sub_left_injective h3
  · have e : ∀ b : AuxNs196 g ℂ, aux_sym_2941 b → b * (vecMulVec y y * J (Fin g) ℂ) - vecMulVec y y * J (Fin g) ℂ * b =
        (vecMulVec (b *ᵥ y) y + vecMulVec y (b *ᵥ y)) * J (Fin g) ℂ := fun b hb => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right hb, Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul y y bᵀ, vecMul_transpose, Matrix.add_mul]
    have h3 := c2 (vecMulVec y y * J (Fin g) ℂ) fun b hb => (sub_eq_zero.1 (by
      rw [e b (of_complex_lem_507 hn.2.1 hb), hy b hb]; simp)).symm
    rw [← sub_eq_zero, e _ s1] at h3
    have h4 := congrArg (fun X : AuxNs196 g ℂ => X * J (Fin g) ℂ) h3
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at h4
    by_cases h0 : y = 0
    · rw [h0, mulVec_zero]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    generalize (a - n) *ᵥ y = u at h4
    have h5 : ∀ i, u i * y j + y i * u j = 0 := fun i => congrFun (congrFun h4 i) j
    have aux_sym_10106 : u j = 0 := (mul_eq_zero.1 (show u j * y j = 0 by linear_combination h5 j / 2)).resolve_right hj
    ext i
    exact (mul_eq_zero.1 (show u i * y j = 0 by linear_combination h5 i - y i * aux_sym_10106)).resolve_right hj

end aux_sym_2832.aux_sym_5475.aux_sym_8961
