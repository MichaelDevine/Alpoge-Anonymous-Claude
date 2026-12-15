module
public import Proofs.PolynomialRings.AbelianHeightsMatrix746
public import Proofs.SchemesCurves.CoreArithmeticNs3048SchemesCurvesMatrix
public import Proofs.CoreArithmetic.PolynomialRingsNs260CoreArithmetic1126
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Filter Topology

variable {g : ℕ}

open Classical in
private def matrixDef_130 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CoreArithmeticNs3768 g M}
    (f : matrixDef_746 M τ b → ℂ) : (Fin g → ℂ) → ℂ :=
  fun w => if h : w ∈ matrixDef_746 M τ b then f ⟨w, h⟩ else 0

private theorem schemes_curves_eq_of_analytic_matrix_lem (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ)
    (b : CoreArithmeticNs3768 g M) {f : matrixDef_746 M τ b → ℂ} (hf : f ∈ matrixDef_570 M τ b) :
    ∃ (N : ℕ) (F : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ F Set.univ ∧
      ∀ z : matrixDef_746 M τ b, matrixDef_362 M τ z b ^ N * f z = F z := by
  have hθ := matrix_linear_eq_lem_6734 g M τ hτ b
  unfold matrixDef_570 at hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    refine ⟨1, fun z => matrixDef_362 M τ z c, matrix_linear_eq_lem_6734 g M τ hτ c, fun z => ?_⟩
    have hz : matrixDef_362 M τ z b ≠ 0 := z.2
    simp only [matrixDef_276, pow_one]
    exact mul_div_cancel₀ _ hz
  | algebraMap r =>
    exact ⟨0, fun _ => r, analyticOnNhd_const, fun z => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, F₁, hF₁, e₁⟩ := h₁
    obtain ⟨N₂, F₂, hF₂, e₂⟩ := h₂
    refine ⟨N₁ + N₂, fun z => matrixDef_362 M τ z b ^ N₂ * F₁ z +
      matrixDef_362 M τ z b ^ N₁ * F₂ z, ((hθ.pow N₂).mul hF₁).add ((hθ.pow N₁).mul hF₂),
      fun z => ?_⟩
    simp only [Pi.add_apply]
    rw [← e₁ z, ← e₂ z]
    ring
  | mul f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, F₁, hF₁, e₁⟩ := h₁
    obtain ⟨N₂, F₂, hF₂, e₂⟩ := h₂
    refine ⟨N₁ + N₂, fun z => F₁ z * F₂ z, hF₁.mul hF₂, fun z => ?_⟩
    simp only [Pi.mul_apply]
    rw [← e₁ z, ← e₂ z]
    ring

private theorem schemes_curves_prop_of_matrix_lem_6 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ)
    (b : CoreArithmeticNs3768 g M) (z₀ : matrixDef_746 M τ b) : IsDomain (matrixDef_570 M τ b) := by
  have hθ := matrix_linear_eq_lem_6734 g M τ hτ b
  have : Nontrivial (matrixDef_570 M τ b) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg (fun f : matrixDef_570 M τ b => (f : matrixDef_746 M τ b → ℂ) z₀) h
    simp at this
  have : NoZeroDivisors (matrixDef_570 M τ b) := by
    refine ⟨fun {f₁ f₂} h12 => ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨h1, h2⟩ := coeff_ne_zero_of_val_lem
    obtain ⟨y, hy⟩ : ∃ y : matrixDef_746 M τ b, (f₂ : matrixDef_746 M τ b → ℂ) y ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      exact h2 (Subtype.ext (funext core_arithmetic_eq_lem_7230))
    obtain ⟨N, F, hF, IsArtinGaloisLtPred82⟩ := schemes_curves_eq_of_analytic_matrix_lem M τ hτ b f₁.2
    obtain ⟨N', G, hG, h_le_hyp_10430⟩ := schemes_curves_eq_of_analytic_matrix_lem M τ hτ b f₂.2
    have mvpoly_poly_tot_deg_le_lem_206 : ∀ w, matrixDef_362 M τ w b * F w * G w = 0 := by
      intro w
      by_cases hw : matrixDef_362 M τ w b = 0
      · simp [hw]
      · have hfh : (f₁ : matrixDef_746 M τ b → ℂ) ⟨w, hw⟩ * (f₂ : matrixDef_746 M τ b → ℂ) ⟨w, hw⟩
            = 0 := by
          have := congrArg
            (fun k : matrixDef_570 M τ b => (k : matrixDef_746 M τ b → ℂ) ⟨w, hw⟩) h12
          simpa using this
        have e1 := IsArtinGaloisLtPred82 ⟨w, hw⟩
        have e2 := h_le_hyp_10430 ⟨w, hw⟩
        simp only at e1 e2
        rw [← e1, ← e2]
        calc _ = matrixDef_362 M τ w b * matrixDef_362 M τ w b ^ N * matrixDef_362 M τ w b ^ N' *
              ((f₁ : matrixDef_746 M τ b → ℂ) ⟨w, hw⟩ * (f₂ : matrixDef_746 M τ b → ℂ) ⟨w, hw⟩) := by
              ring
          _ = 0 := by rw [hfh, mul_zero]
    have h_tendsto_hyp_40 : G y ≠ 0 := by
      rw [← h_le_hyp_10430 y]
      exact mul_ne_zero (pow_ne_zero _ y.2) hy
    have h_step_hyp_47996 : ∀ᶠ w in 𝓝 (y : Fin g → ℂ), G w ≠ 0 :=
      (hG y (Set.mem_univ _)).continuousAt.eventually_ne h_tendsto_hyp_40
    have witt_subspace_eq_zero_lem_174 : (fun w => matrixDef_362 M τ w b * F w) =ᶠ[𝓝 (y : Fin g → ℂ)] 0 := by
      filter_upwards [h_step_hyp_47996] with w hw
      exact (mul_eq_zero.mp (mvpoly_poly_tot_deg_le_lem_206 w)).resolve_right hw
    have core_arithmetic_eq_lem_7230 := (hθ.mul hF).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) witt_subspace_eq_zero_lem_174
    apply h1
    apply Subtype.ext
    funext z
    have hz : matrixDef_362 M τ z b ≠ 0 := z.2
    have h0 := core_arithmetic_eq_lem_7230 (Set.mem_univ (z : Fin g → ℂ))
    simp only [Pi.zero_apply] at h0
    have h_step_hyp_10432 : F z = 0 := (mul_eq_zero.mp h0).resolve_left hz
    have e := IsArtinGaloisLtPred82 z
    rw [h_step_hyp_10432] at e
    simpa using (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hz)
  exact NoZeroDivisors.to_isDomain _

private theorem schemes_curves_prop_of_matrix_lem_12 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ)
    (b : CoreArithmeticNs3768 g M) : IsOpen (matrixDef_746 M τ b) :=
  isOpen_ne_fun (f := fun z => matrixDef_362 M τ z b) (g := fun _ => (0 : ℂ))
    (continuousOn_univ.mp (matrix_linear_eq_lem_6734 g M τ hτ b).continuousOn) continuous_const

private theorem schemes_curves_eq_of_matrix_lem_16 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CoreArithmeticNs3768 g M}
    (f : matrixDef_746 M τ b → ℂ) (z : matrixDef_746 M τ b) : matrixDef_130 f z = f z := by
  simp [matrixDef_130, z.2]

private theorem schemes_curves_eq_of_matrix_lem_32 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CoreArithmeticNs3768 g M}
    (f f' : matrixDef_746 M τ b → ℂ) : matrixDef_130 (f + f') = matrixDef_130 f + matrixDef_130 f' := by
  funext w
  simp only [matrixDef_130, Pi.add_apply]
  split_ifs <;> simp

private theorem schemes_curves_eq_of_matrix_lem_8 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CoreArithmeticNs3768 g M}
    (f f' : matrixDef_746 M τ b → ℂ) : matrixDef_130 (f * f') = matrixDef_130 f * matrixDef_130 f' := by
  funext w
  simp only [matrixDef_130, Pi.mul_apply]
  split_ifs <;> simp

private theorem schemes_curves_eq_of_matrix_lem_4 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CoreArithmeticNs3768 g M}
    (r : ℂ) (f : matrixDef_746 M τ b → ℂ) : matrixDef_130 (r • f) = r • matrixDef_130 f := by
  funext w
  simp only [matrixDef_130, Pi.smul_apply]
  split_ifs <;> simp

private theorem schemes_curves_eq_of_matrix_lem_30 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {b : CoreArithmeticNs3768 g M} (f : matrixDef_746 M τ b → ℂ) (F : (Fin g → ℂ) → ℂ)
    (hF : ∀ w (hw : w ∈ matrixDef_746 M τ b), f ⟨w, hw⟩ = F w) {z : Fin g → ℂ}
    (hz : z ∈ matrixDef_746 M τ b) : matrixDef_130 f =ᶠ[𝓝 z] F := by
  filter_upwards [(schemes_curves_prop_of_matrix_lem_12 M τ hτ b).mem_nhds hz] with w hw
  simp [matrixDef_130, hw, hF w hw]

private theorem schemes_curves_prop_of_matrix_lem_14 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {b : CoreArithmeticNs3768 g M} {f : matrixDef_746 M τ b → ℂ} (hf : f ∈ matrixDef_570 M τ b)
    {z : Fin g → ℂ} (hz : z ∈ matrixDef_746 M τ b) : AnalyticAt ℂ (matrixDef_130 f) z := by
  unfold matrixDef_570 at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    have hA : AnalyticAt ℂ (fun w => matrixDef_362 M τ w c / matrixDef_362 M τ w b) z :=
      ((matrix_linear_eq_lem_6734 g M τ hτ c) z (Set.mem_univ z)).div
        ((matrix_linear_eq_lem_6734 g M τ hτ b) z (Set.mem_univ z)) hz
    exact hA.congr (schemes_curves_eq_of_matrix_lem_30 hτ _ _ (fun w hw => rfl) hz).symm
  | algebraMap r =>
    exact (analyticAt_const (v := r)).congr
      (schemes_curves_eq_of_matrix_lem_30 hτ _ _ (fun w hw => by simp) hz).symm
  | add f f' _ _ hf hf' => rw [schemes_curves_eq_of_matrix_lem_32]; exact hf.add hf'
  | mul f f' _ _ hf hf' => rw [schemes_curves_eq_of_matrix_lem_8]; exact hf.mul hf'

private def matrixDef_890 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CoreArithmeticNs3768 g M}
    (k : Fin g) (f : matrixDef_746 M τ b → ℂ) : matrixDef_746 M τ b → ℂ :=
  fun z => fderiv ℂ (matrixDef_130 f) z (Pi.single k 1)

private theorem artin_galois_eq_of_mvpoly_poly_lem_192 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {b : CoreArithmeticNs3768 g M} (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) (z : matrixDef_746 M τ b) :
    aeval (matrixDef_276 M τ b) P z =
      eval (fun a => matrixDef_362 M τ z a / matrixDef_362 M τ z b) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, matrixDef_276]

private theorem schemes_curves_mem_of_mvpoly_poly_lem_2 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {b : CoreArithmeticNs3768 g M}
    (hP : ∀ (c : CoreArithmeticNs3768 g M) (k : Fin g), ∃ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ,
      ∀ z, matrixDef_362 M τ z b ≠ 0 →
        fderiv ℂ (fun w => matrixDef_362 M τ w c / matrixDef_362 M τ w b) z (Pi.single k 1) =
          eval (fun a => matrixDef_362 M τ z a / matrixDef_362 M τ z b) P)
    (k : Fin g) {f : matrixDef_746 M τ b → ℂ} (hf : f ∈ matrixDef_570 M τ b) :
    matrixDef_890 k f ∈ matrixDef_570 M τ b := by
  unfold matrixDef_570 at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨P, hPc⟩ := hP c k
    have h : matrixDef_890 k (matrixDef_276 M τ b c) = aeval (matrixDef_276 M τ b) P := by
      funext z
      rw [matrixDef_890, (schemes_curves_eq_of_matrix_lem_30 hτ _
        (fun w => matrixDef_362 M τ w c / matrixDef_362 M τ w b) (fun w hw => rfl) z.2).fderiv_eq,
        hPc z z.2, artin_galois_eq_of_mvpoly_poly_lem_192]
    rw [h, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  | algebraMap r =>
    have h : matrixDef_890 k (algebraMap ℂ (matrixDef_746 M τ b → ℂ) r) = 0 := by
      funext z
      rw [matrixDef_890, (schemes_curves_eq_of_matrix_lem_30 hτ _ (fun _ => r) (fun w hw => by simp)
        z.2).fderiv_eq]
      simp
    rw [h]
    exact zero_mem _
  | add f f' hf hf' h_step_hyp_43324 h_step_hyp_62360 =>
    have h : matrixDef_890 k (f + f') = matrixDef_890 k f + matrixDef_890 k f' := by
      funext z
      simp only [matrixDef_890, Pi.add_apply, schemes_curves_eq_of_matrix_lem_32]
      rw [fderiv_add (schemes_curves_prop_of_matrix_lem_14 hτ hf z.2).differentiableAt
        (schemes_curves_prop_of_matrix_lem_14 hτ hf' z.2).differentiableAt]
      rfl
    rw [h]
    exact add_mem h_step_hyp_43324 h_step_hyp_62360
  | mul f f' hf hf' h_step_hyp_43324 h_step_hyp_62360 =>
    have h : matrixDef_890 k (f * f') = f * matrixDef_890 k f' + f' * matrixDef_890 k f := by
      funext z
      simp only [matrixDef_890, Pi.add_apply, Pi.mul_apply, schemes_curves_eq_of_matrix_lem_8]
      rw [fderiv_mul (schemes_curves_prop_of_matrix_lem_14 hτ hf z.2).differentiableAt
        (schemes_curves_prop_of_matrix_lem_14 hτ hf' z.2).differentiableAt]
      simp [schemes_curves_eq_of_matrix_lem_16]
    rw [h]
    exact add_mem (mul_mem hf h_step_hyp_62360) (mul_mem hf' h_step_hyp_43324)

private def mvpolyPolyDef_632 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ)
    (b : CoreArithmeticNs3768 g M)
    (hP : ∀ (c : CoreArithmeticNs3768 g M) (k : Fin g), ∃ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ,
      ∀ z, matrixDef_362 M τ z b ≠ 0 →
        fderiv ℂ (fun w => matrixDef_362 M τ w c / matrixDef_362 M τ w b) z (Pi.single k 1) =
          eval (fun a => matrixDef_362 M τ z a / matrixDef_362 M τ z b) P)
    (k : Fin g) : Derivation ℂ (matrixDef_570 M τ b) (matrixDef_570 M τ b) :=
  Derivation.mk'
    { toFun := fun f => ⟨matrixDef_890 k f, schemes_curves_mem_of_mvpoly_poly_lem_2 hτ hP k f.2⟩
      map_add' := fun f f' => by
        ext z
        change fderiv ℂ (matrixDef_130 (f + f' : matrixDef_746 M τ b → ℂ)) z (Pi.single k 1) = _
        rw [schemes_curves_eq_of_matrix_lem_32, fderiv_add (schemes_curves_prop_of_matrix_lem_14 hτ f.2 z.2).differentiableAt
          (schemes_curves_prop_of_matrix_lem_14 hτ f'.2 z.2).differentiableAt]
        rfl
      map_smul' := fun r f => by
        ext z
        change fderiv ℂ (matrixDef_130 (r • f : matrixDef_746 M τ b → ℂ)) z (Pi.single k 1) = _
        rw [schemes_curves_eq_of_matrix_lem_4,
          fderiv_const_smul (schemes_curves_prop_of_matrix_lem_14 hτ f.2 z.2).differentiableAt]
        rfl }
    fun f f' => by
      ext z
      change fderiv ℂ (matrixDef_130 (f * f' : matrixDef_746 M τ b → ℂ)) z (Pi.single k 1) = _
      rw [schemes_curves_eq_of_matrix_lem_8, fderiv_mul (schemes_curves_prop_of_matrix_lem_14 hτ f.2 z.2).differentiableAt
        (schemes_curves_prop_of_matrix_lem_14 hτ f'.2 z.2).differentiableAt]
      simp [schemes_curves_eq_of_matrix_lem_16, matrixDef_890]

private theorem schemes_curves_prop_of_mvpoly_poly_lem_48 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ)
    (b : CoreArithmeticNs3768 g M)
    (hP : ∀ (c : CoreArithmeticNs3768 g M) (k : Fin g), ∃ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ,
      ∀ z, matrixDef_362 M τ z b ≠ 0 →
        fderiv ℂ (fun w => matrixDef_362 M τ w c / matrixDef_362 M τ w b) z (Pi.single k 1) =
          eval (fun a => matrixDef_362 M τ z a / matrixDef_362 M τ z b) P)
    (k : Fin g) (c : CoreArithmeticNs3768 g M) (z : matrixDef_746 M τ b) :
    ((mvpolyPolyDef_632 M τ hτ b hP k
      ⟨matrixDef_276 M τ b c, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : matrixDef_570 M τ b) :
        matrixDef_746 M τ b → ℂ) z =
      fderiv ℂ (fun w => matrixDef_362 M τ w c / matrixDef_362 M τ w b) z (Pi.single k 1) := by
  change fderiv ℂ (matrixDef_130 (matrixDef_276 M τ b c)) z (Pi.single k 1) = _
  rw [(schemes_curves_eq_of_matrix_lem_30 hτ _
    (fun w => matrixDef_362 M τ w c / matrixDef_362 M τ w b) (fun w hw => rfl) z.2).fderiv_eq]

private theorem mvpoly_poly_ideal_mem_lem_38 {n : Type*} (c : n → ℂ) (P : MvPolynomial n ℂ) :
    P - C (eval c P) ∈ Ideal.span (Set.range fun j => (X j - C (c j) : MvPolynomial n ℂ)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have h : P + Q - C (eval c (P + Q)) = (P - C (eval c P)) + (Q - C (eval c Q)) := by
      simp only [map_add]; ring
    rw [h]
    exact add_mem hP hQ
  | mul_X P j hP =>
    have hX : (X j - C (c j) : MvPolynomial n ℂ) ∈
        Ideal.span (Set.range fun j => (X j - C (c j) : MvPolynomial n ℂ)) :=
      Ideal.subset_span ⟨j, rfl⟩
    have h : P * X j - C (eval c (P * X j)) =
        P * (X j - C (c j)) + C (c j) * (P - C (eval c P)) := by
      simp only [eval_X, map_mul]; ring
    rw [h]
    exact add_mem (Ideal.mul_mem_left _ _ hX) (Ideal.mul_mem_left _ _ hP)

private theorem ideal_prime_eq_of_mvpoly_poly_lem {C : Type*} [CommRing C] [Algebra ℂ C] {n : Type*}
    (p : Ideal C) [p.IsPrime] (x : n → C) (c : n → ℂ)
    (hxc : ∀ j, x j - algebraMap ℂ C (c j) ∈ p) (u : C) (hu : u ∉ p)
    (het : (MvPolynomial.aeval (fun i ↦ algebraMap C (Localization.Away u) (x i)) :
        MvPolynomial n ℂ →ₐ[ℂ] Localization.Away u).toRingHom.Etale) :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) =
      Ideal.span (Set.range fun j =>
        algebraMap C (Localization.AtPrime p) (x j - algebraMap ℂ C (c j))) := by
  classical
  let linear_recurrence_eq_lem_96 : MvPolynomial n ℂ →+* C := (MvPolynomial.aeval x).toRingHom
  have core_arithmetic_eq_zero_lem_46 : ∀ j, linear_recurrence_eq_lem_96 (X j - MvPolynomial.C (c j)) = x j - algebraMap ℂ C (c j) := by
    intro j; simp [linear_recurrence_eq_lem_96]
  set J : Ideal (MvPolynomial n ℂ) :=
    Ideal.span (Set.range fun j => (X j - MvPolynomial.C (c j) : MvPolynomial n ℂ)) with matrix_eq_zero_lem_168
  have h_le_hyp_14648 : J ≤ p.comap linear_recurrence_eq_lem_96 := Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    change linear_recurrence_eq_lem_96 _ ∈ p
    rw [core_arithmetic_eq_zero_lem_46]; exact hxc j)
  have h_le_hyp_12064 : p.comap linear_recurrence_eq_lem_96 = J := by
    refine le_antisymm (fun P hP => ?_) h_le_hyp_14648
    have h1 := mvpoly_poly_ideal_mem_lem_38 c P
    have h2 : MvPolynomial.C (eval c P) ∈ p.comap linear_recurrence_eq_lem_96 := by
      have := sub_mem hP (h_le_hyp_14648 h1); simpa using this
    have h3 : eval c P = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      apply (inferInstance : p.IsPrime).ne_top
      have h4 : linear_recurrence_eq_lem_96 (MvPolynomial.C (eval c P)) ∈ p := h2
      rw [show linear_recurrence_eq_lem_96 (MvPolynomial.C (eval c P)) = algebraMap ℂ C (eval c P) by simp [linear_recurrence_eq_lem_96]]
        at h4
      exact Ideal.eq_top_of_isUnit_mem _ h4 ((IsUnit.mk0 _ coeff_ne_zero_of_val_lem).map _)
    simpa [h3] using h1
  let L := Localization.Away u
  let S := Localization.AtPrime p
  have hle : Submonoid.powers u ≤ p.primeCompl := Submonoid.powers_le.mpr hu
  let : Algebra L S :=
    IsLocalization.localizationAlgebraOfSubmonoidLe L S (Submonoid.powers u) p.primeCompl hle
  have : IsScalarTower C L S :=
    IsLocalization.localization_isScalarTower_of_submonoid_le L S _ _ hle
  have : IsLocalization ((p.primeCompl).map (algebraMap C L)) S :=
    IsLocalization.isLocalization_of_submonoid_le L S _ _ hle
  let fL : MvPolynomial n ℂ →+* L :=
    (MvPolynomial.aeval (fun i ↦ algebraMap C L (x i)) : MvPolynomial n ℂ →ₐ[ℂ] L).toRingHom
  let : Algebra (MvPolynomial n ℂ) L := fL.toAlgebra
  have : Algebra.Etale (MvPolynomial n ℂ) L := het
  let : Algebra (MvPolynomial n ℂ) S := ((algebraMap L S).comp fL).toAlgebra
  have : IsScalarTower (MvPolynomial n ℂ) L S := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallyUnramified L S :=
    Algebra.FormallyUnramified.of_isLocalization ((p.primeCompl).map (algebraMap C L))
  have : Algebra.FormallyUnramified (MvPolynomial n ℂ) S :=
    Algebra.FormallyUnramified.comp _ L _
  have : Algebra.EssFiniteType L S :=
    Algebra.EssFiniteType.of_isLocalization _ ((p.primeCompl).map (algebraMap C L))
  have : Algebra.EssFiniteType (MvPolynomial n ℂ) S := Algebra.EssFiniteType.comp _ L _
  have artin_galois_exists_lem_314 : algebraMap (MvPolynomial n ℂ) S = (algebraMap C S).comp linear_recurrence_eq_lem_96 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change algebraMap L S (fL (MvPolynomial.C a)) = algebraMap C S (linear_recurrence_eq_lem_96 (MvPolynomial.C a))
      simp only [fL, linear_recurrence_eq_lem_96, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply ℂ C L, ← IsScalarTower.algebraMap_apply C L S]
    · intro i
      change algebraMap L S (fL (X i)) = algebraMap C S (linear_recurrence_eq_lem_96 (X i))
      simp only [fL, linear_recurrence_eq_lem_96, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rw [← IsScalarTower.algebraMap_apply C L S]
  have : (p.comap linear_recurrence_eq_lem_96).IsPrime := Ideal.comap_isPrime linear_recurrence_eq_lem_96 p
  let ArtinGaloisNs3170 := Localization.AtPrime (p.comap linear_recurrence_eq_lem_96)
  let φ : ArtinGaloisNs3170 →+* S := Localization.localRingHom (p.comap linear_recurrence_eq_lem_96) p linear_recurrence_eq_lem_96 rfl
  let : Algebra ArtinGaloisNs3170 S := φ.toAlgebra
  have : IsLocalHom (algebraMap ArtinGaloisNs3170 S) := Localization.isLocalHom_localRingHom (p.comap linear_recurrence_eq_lem_96) p linear_recurrence_eq_lem_96 rfl
  have : IsScalarTower (MvPolynomial n ℂ) ArtinGaloisNs3170 S := IsScalarTower.of_algebraMap_eq (fun P => by
    change algebraMap _ S P = φ (algebraMap _ ArtinGaloisNs3170 P)
    rw [Localization.localRingHom_to_map, artin_galois_exists_lem_314]; rfl)
  have : Algebra.FormallyUnramified ArtinGaloisNs3170 S :=
    Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial n ℂ) ArtinGaloisNs3170 S
  have : Algebra.EssFiniteType ArtinGaloisNs3170 S := Algebra.EssFiniteType.of_comp (MvPolynomial n ℂ) ArtinGaloisNs3170 S
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := ArtinGaloisNs3170) (S := S)
  change IsLocalRing.maximalIdeal S = _
  rw [← hmax, ← IsLocalization.AtPrime.map_eq_maximalIdeal (p.comap linear_recurrence_eq_lem_96) ArtinGaloisNs3170, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq, h_le_hyp_12064, matrix_eq_zero_lem_168, Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun j => ?_))
  simp only [Function.comp_apply, artin_galois_exists_lem_314, RingHom.comp_apply, core_arithmetic_eq_zero_lem_46]
  rfl

private theorem schemes_curves_prop_of_mvpoly_poly_lem_44 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ)
    (b : CoreArithmeticNs3768 g M)
    (hP : ∀ (c : CoreArithmeticNs3768 g M) (k : Fin g), ∃ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ,
      ∀ z, matrixDef_362 M τ z b ≠ 0 →
        fderiv ℂ (fun w => matrixDef_362 M τ w c / matrixDef_362 M τ w b) z (Pi.single k 1) =
          eval (fun a => matrixDef_362 M τ z a / matrixDef_362 M τ z b) P)
    (matrix_linear_mem_lem_1702 : Algebra.trdeg ℂ (matrixDef_570 M τ b) ≤ Fintype.card (Fin g))
    (z₀ : matrixDef_746 M τ b) (I : Fin g → CoreArithmeticNs3768 g M)
    (matrix_eq_zero_lem_168 : matrixDef_826 M τ b I z₀ ≠ 0) : IsMatrixPropPred38 M τ b z₀ I := by
  classical
  have := schemes_curves_prop_of_matrix_lem_6 M τ hτ b z₀
  let φ : matrixDef_570 M τ b →ₐ[ℂ] FractionRing (matrixDef_570 M τ b) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let D := mvpolyPolyDef_632 M τ hτ b hP
  let x : Fin g → matrixDef_570 M τ b := fun j =>
    ⟨matrixDef_276 M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩
  let t : matrixDef_570 M τ b := (Matrix.of fun a j => D a (x j)).det
  let ev : matrixDef_570 M τ b →+* ℂ :=
    (Pi.evalRingHom (fun _ : matrixDef_746 M τ b => ℂ) z₀).comp (matrixDef_570 M τ b).val.toRingHom
  have matrix_linear_exists_lem_1318 : ev t = matrixDef_826 M τ b I z₀ := by
    rw [RingHom.map_det, matrixDef_826, ← Matrix.det_transpose]
    congr 1
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact schemes_curves_prop_of_mvpoly_poly_lem_48 M τ hτ b hP k (I j) z₀
  have ht : t ≠ 0 := fun h => matrix_eq_zero_lem_168 (by rw [← matrix_linear_exists_lem_1318, h, map_zero])
  let d : Fin g → Derivation ℂ (FractionRing (matrixDef_570 M τ b))
      (FractionRing (matrixDef_570 M τ b)) :=
    fun a => Arithmetic2.PolynomialRingsNs260.Derivation.coreArithmeticDef_2034 (D a)
  have hd : ∀ a y, d a (φ y) = φ (D a y) := fun a y =>
    Arithmetic2.PolynomialRingsNs260.Derivation.core_arithmetic_prop_lem_1504 (D a) y
  let s : Set (matrixDef_570 M τ b) := Subtype.val ⁻¹' Set.range (matrixDef_276 M τ b)
  have hfin : s.Finite := (Set.finite_range _).preimage Subtype.val_injective.injOn
  have hgen : Algebra.adjoin ℂ s = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  have hφt : φ t ≠ 0 := fun h => ht (hφ (by rw [h, map_zero]))
  have h_mem_hyp_3958 : ∀ y, φ y ∈ Algebra.adjoin ℂ (insert (φ t)⁻¹ (φ '' s)) := by
    intro y
    refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
    rw [← AlgHom.map_adjoin, hgen]
    exact ⟨y, Algebra.mem_top, rfl⟩
  have diff_det_eq_of_matrix_lem_6 : (φ t)⁻¹ * (Matrix.of fun a j => d a (φ (x j))).det = 1 := by
    have : (Matrix.of fun a j => d a (φ (x j))) =
        (φ : matrixDef_570 M τ b →+* FractionRing (matrixDef_570 M τ b)).mapMatrix
          (Matrix.of fun a j => D a (x j)) := by
      ext a j
      simp [hd]
    rw [this, ← RingHom.map_det]
    exact inv_mul_cancel₀ hφt
  obtain ⟨a, ha, het⟩ := CoreArithmeticNs3048.schemes_curves_prop_of_matrix_det_lem (K := ℂ) φ hφ s hfin
    hgen t (φ t)⁻¹ (mul_inv_cancel₀ hφt) x d (φ t)⁻¹
    (Algebra.subset_adjoin (Set.mem_insert _ _)) diff_det_eq_of_matrix_lem_6 (fun y _ a => by rw [hd]; exact h_mem_hyp_3958 _) matrix_linear_mem_lem_1702
  refine ideal_prime_eq_of_mvpoly_poly_lem (idealMatrixDef M τ b z₀) x
    (fun j => matrixDef_276 M τ b (I j) z₀) (fun j => ?_) _ ?_ het
  · change ev _ = 0
    simp [ev, x]
  · change ev _ ≠ 0
    rw [map_mul, matrix_linear_exists_lem_1318]
    simpa [ev] using mul_ne_zero ha matrix_eq_zero_lem_168

theorem schemes_curves_eq_lem_2178 : IsMatrixExistsPred170 := by
  intro h_step_hyp_12012 h_le_hyp_5486 g
  obtain ⟨M₁, hM₁, hD⟩ := h_step_hyp_12012 g
  obtain ⟨M₂, hM₂, hT⟩ := h_le_hyp_5486 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ hτ b z₀ I matrix_eq_zero_lem_168 => ?_⟩
  exact schemes_curves_prop_of_mvpoly_poly_lem_44 M τ hτ b (hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ b)
    (hT M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ b) z₀ I matrix_eq_zero_lem_168

end Arithmetic2.AbelianHeights
