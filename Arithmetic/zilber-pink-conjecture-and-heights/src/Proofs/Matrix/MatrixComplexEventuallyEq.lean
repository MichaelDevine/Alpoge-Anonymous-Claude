import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

variable {g : ℕ}

private lemma aux_eq_lem_2102 (i j : Fin g) : ∃ p : aux_sym_6959 g, ∀ w : complexDef_360 g, sym w i j = w p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun w => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun w => by simp [sym, h]⟩

private lemma of_matrix_continuous_lem {X : Type} [TopologicalSpace X] {n : Type} [Fintype n]
    (M : X → Matrix n n ℝ) (hM : Continuous M) (hS : ∀ x, (M x).IsHermitian) :
    IsOpen {x | (M x).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  have hc : Continuous fun z : X × (n → ℝ) => z.2 ⬝ᵥ (M z.1 *ᵥ z.2) :=
    continuous_snd.dotProduct ((hM.comp continuous_fst).matrix_mulVec continuous_snd)
  have aux_sym_398 : ∀ᶠ x in 𝓝 x0, ∀ y ∈ sphere (0 : n → ℝ) 1, 0 < y ⬝ᵥ (M x *ᵥ y) := by
    apply (isCompact_sphere (0 : n → ℝ) 1).eventually_forall_of_forall_eventually
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hpos : 0 < y ⬝ᵥ (M x0 *ᵥ y) := by
      simpa using hx0.dotProduct_mulVec_pos hy0
    exact (hc.tendsto (x0, y)).eventually (lt_mem_nhds hpos)
  filter_upwards [aux_sym_398] with x hx
  refine PosDef.of_dotProduct_mulVec_pos (hS x) fun y hy => ?_
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖y‖⁻¹ • y ∈ sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hx _ hu
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  have hi : 0 < ‖y‖⁻¹ := inv_pos.mpr hn
  simp only [star_trivial]
  by_contra hq
  replace hq := not_lt.mp hq
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hi hi).le hq]

private lemma of_matrix_norm_lem {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {l m n o : Type} {A : E → Matrix n l 𝕜} {B : E → Matrix n m 𝕜}
    {C : E → Matrix o l 𝕜} {D : E → Matrix o m 𝕜} (hA : matrixDef_329 𝕜 A s) (hB : matrixDef_329 𝕜 B s)
    (hC : matrixDef_329 𝕜 C s) (hD : matrixDef_329 𝕜 D s) :
    matrixDef_329 𝕜 (fun x => fromBlocks (A x) (B x) (C x) (D x)) s := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using hA i j
  · simpa using hB i j
  · simpa using hC i j
  · simpa using hD i j

private lemma of_matrix_norm_lem_3 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A : E → Matrix m n 𝕜} (hA : matrixDef_329 𝕜 A s) :
    matrixDef_329 𝕜 (fun x => -A x) s := fun i j => fun x hx => (hA i j x hx).neg

private lemma of_matrix_norm_lem_2 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A B : E → Matrix m n 𝕜} (hA : matrixDef_329 𝕜 A s)
    (hB : matrixDef_329 𝕜 B s) : matrixDef_329 𝕜 (fun x => A x + B x) s := fun i j =>
  fun x hx => (hA i j x hx).add (hB i j x hx)

private lemma of_matrix_lem_294 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} (A : Matrix m n 𝕜) : matrixDef_329 𝕜 (fun _ : E => A) s :=
  fun _ _ => analyticOnNhd_const

private lemma complex_lem_105 (s : Set (complexDef_360 g)) : matrixDef_329 ℂ (fun v : complexDef_360 g => sym v) s := by
  intro i j
  obtain ⟨p, hp⟩ := aux_eq_lem_2102 (g := g) i j
  simp only [hp]
  exact (ContinuousLinearMap.proj (R := ℂ) p).analyticOnNhd s

private lemma aux_lem_24310 (s : Set (complexDef_360 g)) :
    matrixDef_329 ℝ (fun v : complexDef_360 g => (sym v).map re) s ∧ matrixDef_329 ℝ (fun v : complexDef_360 g => (sym v).map im) s := by
  constructor <;>
  · intro i j
    obtain ⟨p, hp⟩ := aux_eq_lem_2102 (g := g) i j
    simp only [map_apply, hp]
    first
    | exact (reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s
    | exact (imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s

private lemma aux_iff_lem_319 (hJ2 : aux_sym_2033) (v : complexDef_360 g) :
    v ∈ aux_sym_7103 g ↔ ((sym v).map im).PosDef := by
  have hs := ((hJ2 g).2.1 v).2
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

private lemma complex_eq_lem_426 (γ : aux_sym_5458 g) (b : AuxNs196 g ℝ) :
    (auxDef_13176 ℝ γ b).map ofReal = aux_sym_2041 ℂ γ * b.map ofReal * aux_sym_2041 ℂ γ⁻¹ := by
  have aux_sym_2720 : ∀ δ : aux_sym_5458 g, (aux_sym_2041 ℝ δ).map ofReal = aux_sym_2041 ℂ δ := fun δ => by
    ext i j
    simp [aux_sym_2041]
  have hm : ∀ M N : AuxNs196 g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  simp only [auxDef_13176, hm, aux_sym_2720]

private lemma aux_eq_lem_7322 (γ : aux_sym_5458 g) : aux_sym_2041 ℂ γ⁻¹ * aux_sym_2041 ℂ γ = 1 := by
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have h2 : aux_sym_2041 ℂ γ⁻¹ * aux_sym_2041 ℂ γ = ((γ⁻¹).1 * γ.1).map (Int.castRingHom ℂ) :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  rw [h2, h1]
  simp

theorem aux_lem_5226 : aux_decl_689 := by
  intro aux_sym_8118 hJ1 hJ2 g
  refine ⟨?_, ?_, fun γ => ⟨?_, fun v aux_sym_6589 => ?_⟩⟩
  ·
    have h_step_10179 : aux_sym_7103 g = {v : complexDef_360 g | ((sym v).map im).PosDef} :=
      Set.ext fun v => aux_iff_lem_319 hJ2 v
    rw [h_step_10179]
    refine of_matrix_continuous_lem _ ?_ fun v => ?_
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      obtain ⟨p, hp⟩ := aux_eq_lem_2102 (g := g) i j
      simp only [map_apply, hp]
      exact continuous_im.comp (continuous_apply p)
    · refine IsHermitian.ext fun i j => ?_
      simp only [star_trivial, map_apply]
      rw [((hJ2 g).2.1 v).2.apply i j]
  ·
    obtain ⟨hmul, -, hinv⟩ := aux_sym_8118 ℝ (complexDef_360 g) (aux_sym_7103 g)
    obtain ⟨aux_sym_8919, aux_sym_6739⟩ := aux_lem_24310 (g := g) (aux_sym_7103 g)
    have hY : matrixDef_329 ℝ (fun v : complexDef_360 g => ((sym v).map im)⁻¹) (aux_sym_7103 g) :=
      (hinv _ _ aux_sym_6739).2.2 fun v aux_sym_6589 => ((aux_iff_lem_319 hJ2 v).1 aux_sym_6589).det_pos.ne'
    have hXY := (hmul _ _ _ _ _ aux_sym_8919 hY).1
    have h_step_51402 := (hmul _ _ _ _ _ hXY aux_sym_8919).1
    have hYX := (hmul _ _ _ _ _ hY aux_sym_8919).1
    exact of_matrix_norm_lem hXY (of_matrix_norm_lem_3 (of_matrix_norm_lem_2 aux_sym_6739 h_step_51402)) hY (of_matrix_norm_lem_3 hYX)
  ·
    obtain ⟨hmul, -, hinv⟩ := aux_sym_8118 ℂ (complexDef_360 g) (aux_sym_7103 g)
    have hs := complex_lem_105 (g := g) (aux_sym_7103 g)
    have hden : matrixDef_329 ℂ (fun v : complexDef_360 g => den γ.1 (sym v)) (aux_sym_7103 g) :=
      of_matrix_norm_lem_2 (hmul _ _ _ _ _ (of_matrix_lem_294 _) hs).1 (of_matrix_lem_294 _)
    have h_step_10356 : matrixDef_329 ℂ (fun v : complexDef_360 g => (den γ.1 (sym v))⁻¹) (aux_sym_7103 g) :=
      (hinv _ _ hden).2.2 fun v aux_sym_6589 => ((hJ2 g).2.2.2 γ v aux_sym_6589).1
    have hnum : matrixDef_329 ℂ (fun v : complexDef_360 g =>
        (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (aux_sym_7103 g) :=
      of_matrix_norm_lem_2 (hmul _ _ _ _ _ (of_matrix_lem_294 _) hs).1 (of_matrix_lem_294 _)
    have hact := (hmul _ _ _ _ _ hnum h_step_10356).1
    exact AnalyticOnNhd.pi fun p => hact p.1.1 p.1.2
  ·
    obtain ⟨hd, hmem, heq, -⟩ := (hJ2 g).2.2.2 γ v aux_sym_6589
    have hτ : sym v ∈ aux_sym_5808 g := aux_sym_6589
    have hτ' : sym (auxDef_2809 γ v) ∈ aux_sym_5808 g := hmem
    have hcx := (hJ1 g _ hτ).1
    obtain ⟨h_step_49192, -, hinj⟩ := hJ1 g _ hτ'
    set P := fromRows (sym v) (1 : aux_sym_3628 g)
    set P' := fromRows (sym (auxDef_2809 γ v)) (1 : aux_sym_3628 g)
    set d := den γ.1 (sym v)
    have h_step_12493 : d * d⁻¹ = 1 := mul_nonsing_inv d (isUnit_iff_ne_zero.mpr hd)
    have hP' : P' = aux_sym_2041 ℂ γ * P * d⁻¹ := by
      rw [heq, Matrix.mul_assoc, h_step_12493, Matrix.mul_one]
    have aux_sym_1012 : (auxDef_13176 ℝ γ (aux_sym_10930 v)).map ofReal * P' = I • P' := by
      rw [complex_eq_lem_426, hP']
      calc aux_sym_2041 ℂ γ * (aux_sym_10930 v).map ofReal * aux_sym_2041 ℂ γ⁻¹ * (aux_sym_2041 ℂ γ * P * d⁻¹)
          = aux_sym_2041 ℂ γ * ((aux_sym_5531 (sym v)).map ofReal * P) * d⁻¹ := by
            simp only [aux_sym_10930, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (aux_sym_2041 ℂ γ⁻¹), aux_eq_lem_7322, Matrix.one_mul]
        _ = I • (aux_sym_2041 ℂ γ * P * d⁻¹) := by
            rw [hcx, Matrix.mul_smul, Matrix.smul_mul]
    symm
    rw [← sub_eq_zero]
    apply hinj
    have h_step_15733 : (aux_sym_10930 (auxDef_2809 γ v)).map ofReal * P' = I • P' := h_step_49192
    rw [Matrix.map_sub, Matrix.sub_mul, aux_sym_1012, h_step_15733, sub_self]
    exact fun a b => ofReal_sub a b

end aux_sym_9078.aux_sym_5475
