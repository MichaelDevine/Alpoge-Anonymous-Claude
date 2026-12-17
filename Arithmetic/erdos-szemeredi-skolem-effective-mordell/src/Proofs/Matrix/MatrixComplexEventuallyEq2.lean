module

public import Proofs.Matrix.MatrixDetComplex36
import Proofs.Matrix.MatrixDetComplexEq19
import Proofs.Matrix.MatrixComplexDerivLe9
import Proofs.Measure.MeasureIntegrableIntegralLe11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex AuxNs6654

variable {g : ℕ}

private lemma eq_of_matrix_complex_lem_30 {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_step_13602 : τ₀.IsSymm) : matrixComplexSumDef_16 τ₀ (matrixComplexDef_112 (τ - τ₀)) = τ := by
  change τ₀ + matrixComplexSumDef_14 (matrixComplexDef_112 (τ - τ₀)) = τ
  rw [eq_of_matrix_complex_lem_151 (hτ.sub h_step_13602)]
  abel

private lemma continuous_lem_183 : Continuous (matrixComplexDef_112 (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold matrixComplexDef_112
  split_ifs <;> fun_prop

private theorem matrix_complex_lem_37 (M : ℕ) (c : aux_sym_10374 g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => aux_sym_3667 M x.1 x.2 c)
      {x | AuxNs1421 x.1} := by
  intro x₀ hx₀
  have h_step_13169 : AuxNs1421 x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := aux_lem_2214 g M x₀.1 h_step_13169
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (auxDef_8359 g → ℂ) × (Fin g → ℂ) :=
    fun x => (matrixComplexDef_112 (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (continuous_lem_183.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : matrixComplexDef_112 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [matrixComplexDef_112]
  have hmem : φ x₀ ∈ Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : AuxNs1421 x.1 := hx
    simp only [Function.comp_apply, φ, eq_of_matrix_complex_lem_30 hx'.1 h_step_13169.1]
  · simp only [Function.comp_apply, φ, eq_of_matrix_complex_lem_30 h_step_13169.1 h_step_13169.1]

private lemma continuous_of_matrix_complex_lem_6 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_13602 : AuxNs1421 τ₀) :
    ContinuousAt (fun τ => (matrixComplexDef_19 γ τ)⁻¹) τ₀ := by
  have hu := (aux_lem_33507 g γ hγ τ₀ h_step_13602).1
  have hd : Continuous (matrixComplexDef_19 γ) := by
    unfold matrixComplexDef_19
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma continuous_of_matrix_complex_lem_5
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_13602 : AuxNs1421 τ₀) :
    ContinuousAt (fun τ => (matrixComplexDef_19 γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (continuous_of_matrix_complex_lem_6 hγ h_step_13602)

private lemma continuous_of_matrix_complex_lem_7 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_13602 : AuxNs1421 τ₀) :
    ContinuousAt (matrixComplexDef_3 γ) τ₀ := by
  have hn : Continuous (matrixComplexDef_17 γ) := by
    unfold matrixComplexDef_17
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (continuous_of_matrix_complex_lem_6 hγ h_step_13602))

private theorem continuous_of_matrix_complex_lem_4 {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : aux_sym_10374 g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, AuxNs1421 τ → ∀ z c,
      aux_sym_3667 M (matrixComplexDef_3 γ τ) ((matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (matrixComplexDef_19 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * aux_sym_3667 M τ z c) :
    ContinuousOn S {τ | AuxNs1421 τ} := by
  intro τ₀ h_step_13602
  have h_step_53595 : AuxNs1421 τ₀ := h_step_13602
  let c₀ : aux_sym_10374 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := aux_lem_32920 g M τ₀ h_step_53595 c₀
  have hθ := matrix_complex_lem_37 M c₀
  have hP := continuous_of_matrix_complex_lem_5 hγ h_step_53595
  have hden : ContinuousWithinAt (fun τ => aux_sym_3667 M τ z₀ c₀) {τ | AuxNs1421 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => aux_sym_3667 M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) h_step_53595)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have h_step_27897 : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have aux_sym_5060 : ContinuousAt (fun τ => (matrixComplexDef_3 γ τ, (matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (continuous_of_matrix_complex_lem_7 hγ h_step_53595).prodMk (h_step_27897.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => aux_sym_3667 M (matrixComplexDef_3 γ τ) ((matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | AuxNs1421 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => aux_sym_3667 M x.1 x.2 c₀)
      (f := fun τ => (matrixComplexDef_3 γ τ, (matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (aux_lem_33507 g γ hγ τ₀ h_step_53595).2.1) aux_sym_5060.continuousWithinAt
      (fun τ (hτ : AuxNs1421 τ) => (aux_lem_33507 g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have aux_sym_4200 := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | AuxNs1421 τ})
  have aux_sym_8036 : ∀ᶠ τ in nhdsWithin τ₀ {τ | AuxNs1421 τ}, aux_sym_3667 M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((aux_sym_4200.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [aux_sym_8036, self_mem_nhdsWithin] with τ hτ h_step_24743
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ h_step_24743 z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ h_step_53595 z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring


theorem aux_lem_31685 :
    auxDef_2811 := by
  intro hT g N hN M hM hKM hNM γ hγ hcong
  obtain ⟨ε, hε0, hε, hτ⟩ := hT g N hN M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : AuxNs1421 τ then (hτ τ h).choose else 0
  have hS : ∀ τ, AuxNs1421 τ → S τ ≠ 0 ∧ ∀ z c,
      aux_sym_3667 M (matrixComplexDef_3 γ τ) ((matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (matrixComplexDef_19 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * aux_sym_3667 M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := continuous_of_matrix_complex_lem_4 hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (matrixComplexDef_19 γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (matrixComplexDef_19 γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (continuous_of_matrix_complex_lem_5 hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((continuous_of_matrix_complex_lem_5 hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end aux_sym_5167.aux_sym_6953
