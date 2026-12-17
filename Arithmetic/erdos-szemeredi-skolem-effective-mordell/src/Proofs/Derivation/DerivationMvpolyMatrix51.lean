module
public import Proofs.MvPolynomial.MvpolyMatrixDet93
public import Proofs.Derivation.DerivationMvpolyMatrixNeZero
public import Proofs.Derivation.DerivationLocalizationRingHom
public import Proofs.Matrix.MatrixComplexContinuousLe2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial Filter Topology

variable {g : ℕ}

open Classical in
private def matrixComplexDef_24 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : aux_sym_10374 g M}
    (f : auxDef_10777 M τ b → ℂ) : (Fin g → ℂ) → ℂ :=
  fun w => if h : w ∈ auxDef_10777 M τ b then f ⟨w, h⟩ else 0

private theorem complex_eq_of_matrix_lem_11 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ)
    (b : aux_sym_10374 g M) {f : auxDef_10777 M τ b → ℂ} (hf : f ∈ matrixSubalgebraComplexDef M τ b) :
    ∃ (N : ℕ) (F : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ F Set.univ ∧
      ∀ z : auxDef_10777 M τ b, aux_sym_3667 M τ z b ^ N * f z = F z := by
  have hθ := aux_lem_15788 g M τ hτ b
  unfold matrixSubalgebraComplexDef at hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    refine ⟨1, fun z => aux_sym_3667 M τ z c, aux_lem_15788 g M τ hτ c, fun z => ?_⟩
    have hz : aux_sym_3667 M τ z b ≠ 0 := z.2
    simp only [matrixComplexDef_53, pow_one]
    exact mul_div_cancel₀ _ hz
  | algebraMap r =>
    exact ⟨0, fun _ => r, analyticOnNhd_const, fun z => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, F₁, hF₁, e₁⟩ := h₁
    obtain ⟨N₂, F₂, hF₂, e₂⟩ := h₂
    refine ⟨N₁ + N₂, fun z => aux_sym_3667 M τ z b ^ N₂ * F₁ z +
      aux_sym_3667 M τ z b ^ N₁ * F₂ z, ((hθ.pow N₂).mul hF₁).add ((hθ.pow N₁).mul hF₂),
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

private theorem of_matrix_complex_lem_87 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ)
    (b : aux_sym_10374 g M) (z₀ : auxDef_10777 M τ b) : IsDomain (matrixSubalgebraComplexDef M τ b) := by
  have hθ := aux_lem_15788 g M τ hτ b
  have : Nontrivial (matrixSubalgebraComplexDef M τ b) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg (fun f : matrixSubalgebraComplexDef M τ b => (f : auxDef_10777 M τ b → ℂ) z₀) h
    simp at this
  have : NoZeroDivisors (matrixSubalgebraComplexDef M τ b) := by
    refine ⟨fun {f₁ f₂} h12 => ?_⟩
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    obtain ⟨h1, h2⟩ := aux_sym_8036
    obtain ⟨y, hy⟩ : ∃ y : auxDef_10777 M τ b, (f₂ : auxDef_10777 M τ b → ℂ) y ≠ 0 := by
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      exact h2 (Subtype.ext (funext aux_sym_3246))
    obtain ⟨N, F, hF, aux_sym_8653⟩ := complex_eq_of_matrix_lem_11 M τ hτ b f₁.2
    obtain ⟨N', G, hG, h_step_37178⟩ := complex_eq_of_matrix_lem_11 M τ hτ b f₂.2
    have aux_sym_8200 : ∀ w, aux_sym_3667 M τ w b * F w * G w = 0 := by
      intro w
      by_cases hw : aux_sym_3667 M τ w b = 0
      · simp [hw]
      · have hfh : (f₁ : auxDef_10777 M τ b → ℂ) ⟨w, hw⟩ * (f₂ : auxDef_10777 M τ b → ℂ) ⟨w, hw⟩
            = 0 := by
          have := congrArg
            (fun k : matrixSubalgebraComplexDef M τ b => (k : auxDef_10777 M τ b → ℂ) ⟨w, hw⟩) h12
          simpa using this
        have e1 := aux_sym_8653 ⟨w, hw⟩
        have e2 := h_step_37178 ⟨w, hw⟩
        simp only at e1 e2
        rw [← e1, ← e2]
        calc _ = aux_sym_3667 M τ w b * aux_sym_3667 M τ w b ^ N * aux_sym_3667 M τ w b ^ N' *
              ((f₁ : auxDef_10777 M τ b → ℂ) ⟨w, hw⟩ * (f₂ : auxDef_10777 M τ b → ℂ) ⟨w, hw⟩) := by
              ring
          _ = 0 := by rw [hfh, mul_zero]
    have h_step_17485 : G y ≠ 0 := by
      rw [← h_step_37178 y]
      exact mul_ne_zero (pow_ne_zero _ y.2) hy
    have h_step_42453 : ∀ᶠ w in 𝓝 (y : Fin g → ℂ), G w ≠ 0 :=
      (hG y (Set.mem_univ _)).continuousAt.eventually_ne h_step_17485
    have aux_sym_6647 : (fun w => aux_sym_3667 M τ w b * F w) =ᶠ[𝓝 (y : Fin g → ℂ)] 0 := by
      filter_upwards [h_step_42453] with w hw
      exact (mul_eq_zero.mp (aux_sym_8200 w)).resolve_right hw
    have aux_sym_3246 := (hθ.mul hF).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) aux_sym_6647
    apply h1
    apply Subtype.ext
    funext z
    have hz : aux_sym_3667 M τ z b ≠ 0 := z.2
    have h0 := aux_sym_3246 (Set.mem_univ (z : Fin g → ℂ))
    simp only [Pi.zero_apply] at h0
    have h_step_9177 : F z = 0 := (mul_eq_zero.mp h0).resolve_left hz
    have e := aux_sym_8653 z
    rw [h_step_9177] at e
    simpa using (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hz)
  exact NoZeroDivisors.to_isDomain _

private theorem of_matrix_complex_lem_112 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ)
    (b : aux_sym_10374 g M) : IsOpen (auxDef_10777 M τ b) :=
  isOpen_ne_fun (f := fun z => aux_sym_3667 M τ z b) (g := fun _ => (0 : ℂ))
    (continuousOn_univ.mp (aux_lem_15788 g M τ hτ b).continuousOn) continuous_const

private theorem eq_of_matrix_complex_lem_90 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : aux_sym_10374 g M}
    (f : auxDef_10777 M τ b → ℂ) (z : auxDef_10777 M τ b) : matrixComplexDef_24 f z = f z := by
  simp [matrixComplexDef_24, z.2]

private theorem eq_of_matrix_complex_lem_197 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : aux_sym_10374 g M}
    (f f' : auxDef_10777 M τ b → ℂ) : matrixComplexDef_24 (f + f') = matrixComplexDef_24 f + matrixComplexDef_24 f' := by
  funext w
  simp only [matrixComplexDef_24, Pi.add_apply]
  split_ifs <;> simp

private theorem eq_of_matrix_complex_lem_15 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : aux_sym_10374 g M}
    (f f' : auxDef_10777 M τ b → ℂ) : matrixComplexDef_24 (f * f') = matrixComplexDef_24 f * matrixComplexDef_24 f' := by
  funext w
  simp only [matrixComplexDef_24, Pi.mul_apply]
  split_ifs <;> simp

private theorem eq_of_matrix_complex_lem_7 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : aux_sym_10374 g M}
    (r : ℂ) (f : auxDef_10777 M τ b → ℂ) : matrixComplexDef_24 (r • f) = r • matrixComplexDef_24 f := by
  funext w
  simp only [matrixComplexDef_24, Pi.smul_apply]
  split_ifs <;> simp

private theorem nhds_of_matrix_complex_lem_2 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    {b : aux_sym_10374 g M} (f : auxDef_10777 M τ b → ℂ) (F : (Fin g → ℂ) → ℂ)
    (hF : ∀ w (hw : w ∈ auxDef_10777 M τ b), f ⟨w, hw⟩ = F w) {z : Fin g → ℂ}
    (hz : z ∈ auxDef_10777 M τ b) : matrixComplexDef_24 f =ᶠ[𝓝 z] F := by
  filter_upwards [(of_matrix_complex_lem_112 M τ hτ b).mem_nhds hz] with w hw
  simp [matrixComplexDef_24, hw, hF w hw]

private theorem complex_analytic_of_matrix_lem_6 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    {b : aux_sym_10374 g M} {f : auxDef_10777 M τ b → ℂ} (hf : f ∈ matrixSubalgebraComplexDef M τ b)
    {z : Fin g → ℂ} (hz : z ∈ auxDef_10777 M τ b) : AnalyticAt ℂ (matrixComplexDef_24 f) z := by
  unfold matrixSubalgebraComplexDef at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    have hA : AnalyticAt ℂ (fun w => aux_sym_3667 M τ w c / aux_sym_3667 M τ w b) z :=
      ((aux_lem_15788 g M τ hτ c) z (Set.mem_univ z)).div
        ((aux_lem_15788 g M τ hτ b) z (Set.mem_univ z)) hz
    exact hA.congr (nhds_of_matrix_complex_lem_2 hτ _ _ (fun w hw => rfl) hz).symm
  | algebraMap r =>
    exact (analyticAt_const (v := r)).congr
      (nhds_of_matrix_complex_lem_2 hτ _ _ (fun w hw => by simp) hz).symm
  | add f f' _ _ hf hf' => rw [eq_of_matrix_complex_lem_197]; exact hf.add hf'
  | mul f f' _ _ hf hf' => rw [eq_of_matrix_complex_lem_15]; exact hf.mul hf'

private def matrixComplexDerivDef_32 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : aux_sym_10374 g M}
    (k : Fin g) (f : auxDef_10777 M τ b → ℂ) : auxDef_10777 M τ b → ℂ :=
  fun z => fderiv ℂ (matrixComplexDef_24 f) z (Pi.single k 1)

private theorem aeval_eval_of_mvpoly_lem_6 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {b : aux_sym_10374 g M} (P : MvPolynomial (aux_sym_10374 g M) ℂ) (z : auxDef_10777 M τ b) :
    aeval (matrixComplexDef_53 M τ b) P z =
      eval (fun a => aux_sym_3667 M τ z a / aux_sym_3667 M τ z b) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, matrixComplexDef_53]

private theorem mem_of_mvpoly_matrix_lem_2 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    {b : aux_sym_10374 g M}
    (hP : ∀ (c : aux_sym_10374 g M) (k : Fin g), ∃ P : MvPolynomial (aux_sym_10374 g M) ℂ,
      ∀ z, aux_sym_3667 M τ z b ≠ 0 →
        fderiv ℂ (fun w => aux_sym_3667 M τ w c / aux_sym_3667 M τ w b) z (Pi.single k 1) =
          eval (fun a => aux_sym_3667 M τ z a / aux_sym_3667 M τ z b) P)
    (k : Fin g) {f : auxDef_10777 M τ b → ℂ} (hf : f ∈ matrixSubalgebraComplexDef M τ b) :
    matrixComplexDerivDef_32 k f ∈ matrixSubalgebraComplexDef M τ b := by
  unfold matrixSubalgebraComplexDef at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨P, hPc⟩ := hP c k
    have h : matrixComplexDerivDef_32 k (matrixComplexDef_53 M τ b c) = aeval (matrixComplexDef_53 M τ b) P := by
      funext z
      rw [matrixComplexDerivDef_32, (nhds_of_matrix_complex_lem_2 hτ _
        (fun w => aux_sym_3667 M τ w c / aux_sym_3667 M τ w b) (fun w hw => rfl) z.2).fderiv_eq,
        hPc z z.2, aeval_eval_of_mvpoly_lem_6]
    rw [h, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  | algebraMap r =>
    have h : matrixComplexDerivDef_32 k (algebraMap ℂ (auxDef_10777 M τ b → ℂ) r) = 0 := by
      funext z
      rw [matrixComplexDerivDef_32, (nhds_of_matrix_complex_lem_2 hτ _ (fun _ => r) (fun w hw => by simp)
        z.2).fderiv_eq]
      simp
    rw [h]
    exact zero_mem _
  | add f f' hf hf' h_step_38259 h_step_55210 =>
    have h : matrixComplexDerivDef_32 k (f + f') = matrixComplexDerivDef_32 k f + matrixComplexDerivDef_32 k f' := by
      funext z
      simp only [matrixComplexDerivDef_32, Pi.add_apply, eq_of_matrix_complex_lem_197]
      rw [fderiv_add (complex_analytic_of_matrix_lem_6 hτ hf z.2).differentiableAt
        (complex_analytic_of_matrix_lem_6 hτ hf' z.2).differentiableAt]
      rfl
    rw [h]
    exact add_mem h_step_38259 h_step_55210
  | mul f f' hf hf' h_step_38259 h_step_55210 =>
    have h : matrixComplexDerivDef_32 k (f * f') = f * matrixComplexDerivDef_32 k f' + f' * matrixComplexDerivDef_32 k f := by
      funext z
      simp only [matrixComplexDerivDef_32, Pi.add_apply, Pi.mul_apply, eq_of_matrix_complex_lem_15]
      rw [fderiv_mul (complex_analytic_of_matrix_lem_6 hτ hf z.2).differentiableAt
        (complex_analytic_of_matrix_lem_6 hτ hf' z.2).differentiableAt]
      simp [eq_of_matrix_complex_lem_90]
    rw [h]
    exact add_mem (mul_mem hf h_step_55210) (mul_mem hf' h_step_38259)

private def derivationMvpolyMatrixDef_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ)
    (b : aux_sym_10374 g M)
    (hP : ∀ (c : aux_sym_10374 g M) (k : Fin g), ∃ P : MvPolynomial (aux_sym_10374 g M) ℂ,
      ∀ z, aux_sym_3667 M τ z b ≠ 0 →
        fderiv ℂ (fun w => aux_sym_3667 M τ w c / aux_sym_3667 M τ w b) z (Pi.single k 1) =
          eval (fun a => aux_sym_3667 M τ z a / aux_sym_3667 M τ z b) P)
    (k : Fin g) : Derivation ℂ (matrixSubalgebraComplexDef M τ b) (matrixSubalgebraComplexDef M τ b) :=
  Derivation.mk'
    { toFun := fun f => ⟨matrixComplexDerivDef_32 k f, mem_of_mvpoly_matrix_lem_2 hτ hP k f.2⟩
      map_add' := fun f f' => by
        ext z
        change fderiv ℂ (matrixComplexDef_24 (f + f' : auxDef_10777 M τ b → ℂ)) z (Pi.single k 1) = _
        rw [eq_of_matrix_complex_lem_197, fderiv_add (complex_analytic_of_matrix_lem_6 hτ f.2 z.2).differentiableAt
          (complex_analytic_of_matrix_lem_6 hτ f'.2 z.2).differentiableAt]
        rfl
      map_smul' := fun r f => by
        ext z
        change fderiv ℂ (matrixComplexDef_24 (r • f : auxDef_10777 M τ b → ℂ)) z (Pi.single k 1) = _
        rw [eq_of_matrix_complex_lem_7,
          fderiv_const_smul (complex_analytic_of_matrix_lem_6 hτ f.2 z.2).differentiableAt]
        rfl }
    fun f f' => by
      ext z
      change fderiv ℂ (matrixComplexDef_24 (f * f' : auxDef_10777 M τ b → ℂ)) z (Pi.single k 1) = _
      rw [eq_of_matrix_complex_lem_15, fderiv_mul (complex_analytic_of_matrix_lem_6 hτ f.2 z.2).differentiableAt
        (complex_analytic_of_matrix_lem_6 hτ f'.2 z.2).differentiableAt]
      simp [eq_of_matrix_complex_lem_90, matrixComplexDerivDef_32]

private theorem complex_deriv_of_mvpoly_lem_16 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ)
    (b : aux_sym_10374 g M)
    (hP : ∀ (c : aux_sym_10374 g M) (k : Fin g), ∃ P : MvPolynomial (aux_sym_10374 g M) ℂ,
      ∀ z, aux_sym_3667 M τ z b ≠ 0 →
        fderiv ℂ (fun w => aux_sym_3667 M τ w c / aux_sym_3667 M τ w b) z (Pi.single k 1) =
          eval (fun a => aux_sym_3667 M τ z a / aux_sym_3667 M τ z b) P)
    (k : Fin g) (c : aux_sym_10374 g M) (z : auxDef_10777 M τ b) :
    ((derivationMvpolyMatrixDef_3 M τ hτ b hP k
      ⟨matrixComplexDef_53 M τ b c, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : matrixSubalgebraComplexDef M τ b) :
        auxDef_10777 M τ b → ℂ) z =
      fderiv ℂ (fun w => aux_sym_3667 M τ w c / aux_sym_3667 M τ w b) z (Pi.single k 1) := by
  change fderiv ℂ (matrixComplexDef_24 (matrixComplexDef_53 M τ b c)) z (Pi.single k 1) = _
  rw [(nhds_of_matrix_complex_lem_2 hτ _
    (fun w => aux_sym_3667 M τ w c / aux_sym_3667 M τ w b) (fun w hw => rfl) z.2).fderiv_eq]

private theorem mvpoly_ideal_mem_lem_13 {n : Type*} (c : n → ℂ) (P : MvPolynomial n ℂ) :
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

private theorem ideal_local_ring_of_mvpoly_lem {C : Type*} [CommRing C] [Algebra ℂ C] {n : Type*}
    (p : Ideal C) [p.IsPrime] (x : n → C) (c : n → ℂ)
    (hxc : ∀ j, x j - algebraMap ℂ C (c j) ∈ p) (u : C) (hu : u ∉ p)
    (het : (MvPolynomial.aeval (fun i ↦ algebraMap C (Localization.Away u) (x i)) :
        MvPolynomial n ℂ →ₐ[ℂ] Localization.Away u).toRingHom.Etale) :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) =
      Ideal.span (Set.range fun j =>
        algebraMap C (Localization.AtPrime p) (x j - algebraMap ℂ C (c j))) := by
  classical
  let aux_sym_1305 : MvPolynomial n ℂ →+* C := (MvPolynomial.aeval x).toRingHom
  have aux_sym_706 : ∀ j, aux_sym_1305 (X j - MvPolynomial.C (c j)) = x j - algebraMap ℂ C (c j) := by
    intro j; simp [aux_sym_1305]
  set J : Ideal (MvPolynomial n ℂ) :=
    Ideal.span (Set.range fun j => (X j - MvPolynomial.C (c j) : MvPolynomial n ℂ)) with aux_sym_5952
  have h_step_53014 : J ≤ p.comap aux_sym_1305 := Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    change aux_sym_1305 _ ∈ p
    rw [aux_sym_706]; exact hxc j)
  have h_step_43330 : p.comap aux_sym_1305 = J := by
    refine le_antisymm (fun P hP => ?_) h_step_53014
    have h1 := mvpoly_ideal_mem_lem_13 c P
    have h2 : MvPolynomial.C (eval c P) ∈ p.comap aux_sym_1305 := by
      have := sub_mem hP (h_step_53014 h1); simpa using this
    have h3 : eval c P = 0 := by
      by_contra aux_sym_8036
      apply (inferInstance : p.IsPrime).ne_top
      have h4 : aux_sym_1305 (MvPolynomial.C (eval c P)) ∈ p := h2
      rw [show aux_sym_1305 (MvPolynomial.C (eval c P)) = algebraMap ℂ C (eval c P) by simp [aux_sym_1305]]
        at h4
      exact Ideal.eq_top_of_isUnit_mem _ h4 ((IsUnit.mk0 _ aux_sym_8036).map _)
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
  have aux_sym_3593 : algebraMap (MvPolynomial n ℂ) S = (algebraMap C S).comp aux_sym_1305 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change algebraMap L S (fL (MvPolynomial.C a)) = algebraMap C S (aux_sym_1305 (MvPolynomial.C a))
      simp only [fL, aux_sym_1305, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply ℂ C L, ← IsScalarTower.algebraMap_apply C L S]
    · intro i
      change algebraMap L S (fL (X i)) = algebraMap C S (aux_sym_1305 (X i))
      simp only [fL, aux_sym_1305, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rw [← IsScalarTower.algebraMap_apply C L S]
  have : (p.comap aux_sym_1305).IsPrime := Ideal.comap_isPrime aux_sym_1305 p
  let aux_sym_10910 := Localization.AtPrime (p.comap aux_sym_1305)
  let φ : aux_sym_10910 →+* S := Localization.localRingHom (p.comap aux_sym_1305) p aux_sym_1305 rfl
  let : Algebra aux_sym_10910 S := φ.toAlgebra
  have : IsLocalHom (algebraMap aux_sym_10910 S) := Localization.isLocalHom_localRingHom (p.comap aux_sym_1305) p aux_sym_1305 rfl
  have : IsScalarTower (MvPolynomial n ℂ) aux_sym_10910 S := IsScalarTower.of_algebraMap_eq (fun P => by
    change algebraMap _ S P = φ (algebraMap _ aux_sym_10910 P)
    rw [Localization.localRingHom_to_map, aux_sym_3593]; rfl)
  have : Algebra.FormallyUnramified aux_sym_10910 S :=
    Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial n ℂ) aux_sym_10910 S
  have : Algebra.EssFiniteType aux_sym_10910 S := Algebra.EssFiniteType.of_comp (MvPolynomial n ℂ) aux_sym_10910 S
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := aux_sym_10910) (S := S)
  change IsLocalRing.maximalIdeal S = _
  rw [← hmax, ← IsLocalization.AtPrime.map_eq_maximalIdeal (p.comap aux_sym_1305) aux_sym_10910, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq, h_step_43330, aux_sym_5952, Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun j => ?_))
  simp only [Function.comp_apply, aux_sym_3593, RingHom.comp_apply, aux_sym_706]
  rfl

private theorem of_mvpoly_matrix_lem_14 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ)
    (b : aux_sym_10374 g M)
    (hP : ∀ (c : aux_sym_10374 g M) (k : Fin g), ∃ P : MvPolynomial (aux_sym_10374 g M) ℂ,
      ∀ z, aux_sym_3667 M τ z b ≠ 0 →
        fderiv ℂ (fun w => aux_sym_3667 M τ w c / aux_sym_3667 M τ w b) z (Pi.single k 1) =
          eval (fun a => aux_sym_3667 M τ z a / aux_sym_3667 M τ z b) P)
    (aux_sym_6778 : Algebra.trdeg ℂ (matrixSubalgebraComplexDef M τ b) ≤ Fintype.card (Fin g))
    (z₀ : auxDef_10777 M τ b) (I : Fin g → aux_sym_10374 g M)
    (aux_sym_5952 : matrixDetComplexDef_63 M τ b I z₀ ≠ 0) : matrixIdealLocalRingDef M τ b z₀ I := by
  classical
  have := of_matrix_complex_lem_87 M τ hτ b z₀
  let φ : matrixSubalgebraComplexDef M τ b →ₐ[ℂ] FractionRing (matrixSubalgebraComplexDef M τ b) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let D := derivationMvpolyMatrixDef_3 M τ hτ b hP
  let x : Fin g → matrixSubalgebraComplexDef M τ b := fun j =>
    ⟨matrixComplexDef_53 M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩
  let t : matrixSubalgebraComplexDef M τ b := (Matrix.of fun a j => D a (x j)).det
  let ev : matrixSubalgebraComplexDef M τ b →+* ℂ :=
    (Pi.evalRingHom (fun _ : auxDef_10777 M τ b => ℂ) z₀).comp (matrixSubalgebraComplexDef M τ b).val.toRingHom
  have aux_sym_9449 : ev t = matrixDetComplexDef_63 M τ b I z₀ := by
    rw [RingHom.map_det, matrixDetComplexDef_63, ← Matrix.det_transpose]
    congr 1
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact complex_deriv_of_mvpoly_lem_16 M τ hτ b hP k (I j) z₀
  have ht : t ≠ 0 := fun h => aux_sym_5952 (by rw [← aux_sym_9449, h, map_zero])
  let d : Fin g → Derivation ℂ (FractionRing (matrixSubalgebraComplexDef M τ b))
      (FractionRing (matrixSubalgebraComplexDef M τ b)) :=
    fun a => aux_sym_5167.AuxStruct51.Derivation.auxDef_9798 (D a)
  have hd : ∀ a y, d a (φ y) = φ (D a y) := fun a y =>
    aux_sym_5167.AuxStruct51.Derivation.derivation_alg_hom_eq_lem_6 (D a) y
  let s : Set (matrixSubalgebraComplexDef M τ b) := Subtype.val ⁻¹' Set.range (matrixComplexDef_53 M τ b)
  have hfin : s.Finite := (Set.finite_range _).preimage Subtype.val_injective.injOn
  have hgen : Algebra.adjoin ℂ s = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  have hφt : φ t ≠ 0 := fun h => ht (hφ (by rw [h, map_zero]))
  have h_step_51011 : ∀ y, φ y ∈ Algebra.adjoin ℂ (insert (φ t)⁻¹ (φ '' s)) := by
    intro y
    refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
    rw [← AlgHom.map_adjoin, hgen]
    exact ⟨y, Algebra.mem_top, rfl⟩
  have aux_sym_6395 : (φ t)⁻¹ * (Matrix.of fun a j => d a (φ (x j))).det = 1 := by
    have : (Matrix.of fun a j => d a (φ (x j))) =
        (φ : matrixSubalgebraComplexDef M τ b →+* FractionRing (matrixSubalgebraComplexDef M τ b)).mapMatrix
          (Matrix.of fun a j => D a (x j)) := by
      ext a j
      simp [hd]
    rw [this, ← RingHom.map_det]
    exact inv_mul_cancel₀ hφt
  obtain ⟨a, ha, het⟩ := AuxNs5190.mvpoly_localization_ne_zero_of_derivation_lem_3 (K := ℂ) φ hφ s hfin
    hgen t (φ t)⁻¹ (mul_inv_cancel₀ hφt) x d (φ t)⁻¹
    (Algebra.subset_adjoin (Set.mem_insert _ _)) aux_sym_6395 (fun y _ a => by rw [hd]; exact h_step_51011 _) aux_sym_6778
  refine ideal_local_ring_of_mvpoly_lem (matrixIdealRingHomDef M τ b z₀) x
    (fun j => matrixComplexDef_53 M τ b (I j) z₀) (fun j => ?_) _ ?_ het
  · change ev _ = 0
    simp [ev, x]
  · change ev _ ≠ 0
    rw [map_mul, aux_sym_9449]
    simpa [ev] using mul_ne_zero ha aux_sym_5952

theorem aux_lem_17519 : matrixComplexDef_133 := by
  intro h_step_10585 h_step_19766 g
  obtain ⟨M₁, hM₁, hD⟩ := h_step_10585 g
  obtain ⟨M₂, hM₂, hT⟩ := h_step_19766 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ hτ b z₀ I aux_sym_5952 => ?_⟩
  exact of_mvpoly_matrix_lem_14 M τ hτ b (hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ b)
    (hT M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ b) z₀ I aux_sym_5952

end aux_sym_5167.aux_sym_6953
