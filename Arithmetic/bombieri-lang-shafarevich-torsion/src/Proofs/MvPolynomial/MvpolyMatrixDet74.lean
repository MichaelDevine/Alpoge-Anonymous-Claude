import Proofs.MvPolynomial.MvpolyPolyMatrixEq10
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleNeZero
import Proofs.General.AuxLemmas164
import Proofs.General.AuxLemmas527
import Proofs.Matrix.MatrixComplex12

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_956
open aux_sym_5167.aux_sym_6953 Matrix Complex MvPolynomial

variable {g : ℕ}

theorem aux_lem_9936 : auxDef_12687 := by
  intro g
  obtain ⟨c, hc, h⟩ := aux_lem_10562 g
  refine ⟨c, hc, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ, h1, h2, h3, h4⟩ := h τ hτ
  exact ⟨⟨γ, hγ⟩, (aux_lem_33507 g γ hγ τ hτ).2.1, h1,
    fun i j => (h2 i j).trans (min_le_left _ _), h3, h4⟩

theorem aux_lem_12911 : complexFinsetEvalDef_3 :=
  aux_lem_16906 (aux_lem_32743 aux_lem_33507 aux_lem_10562)

theorem eq_of_complex_lem_96 (τ : aux_sym_3628 g) {Δ : aux_sym_3628 g} (hΔ : Δ.IsSymm) (s : ℂ) :
    matrixComplexSumDef_16 τ (s • matrixComplexDef_112 Δ) = τ + s • Δ := by
  have := eq_of_matrix_complex_lem_151 hΔ
  rw [matrixComplexSumDef_14] at this
  rw [matrixComplexSumDef_16]
  conv_rhs => rw [← this, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_assoc]

theorem complex_deriv_lem_190 (M : ℕ) {τ : aux_sym_3628 g} (hτ : AuxNs1421 τ) (c : aux_sym_10374 g M) :
    DifferentiableAt ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) 0 := by
  obtain ⟨ε, hε, -, h⟩ := aux_lem_23042 g M τ hτ
  exact ((h c).contDiffAt (Metric.ball_mem_nhds _ hε)).differentiableAt one_ne_zero

theorem complex_deriv_eq_lem_38 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ} (hF : DifferentiableAt ℂ F 0)
    (v : E) : deriv (fun s : ℂ => F (s • v)) 0 = fderiv ℂ F 0 v := by
  have h1 : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have h2 : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • v) := by rw [zero_smul]; exact hF.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv

section Level
variable {M : ℕ} [NeZero M]

theorem matrix_complex_mem_lem_6 (i : aux_sym_6119 g M) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => aux_sym_9136 M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ aux_sym_5808 g} := by
  intro τ₀ h₀
  have h1 : DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => matrixComplexDef_112 (Matrix.of τ - Matrix.of τ₀)) τ₀ := by
    refine differentiableAt_pi.2 fun p => ?_
    by_cases hp : p.1.1 = p.1.2
    · simp only [matrixComplexDef_112, if_pos hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
    · simp only [matrixComplexDef_112, if_neg hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
  have h2 : DifferentiableAt ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 (Matrix.of τ₀) t) (aux_sym_78 i))
      (matrixComplexDef_112 (Matrix.of τ₀ - Matrix.of τ₀)) := by
    have : matrixComplexDef_112 (Matrix.of τ₀ - Matrix.of τ₀) = 0 := by
      ext p; simp [matrixComplexDef_112]
    rw [this]; exact complex_deriv_lem_190 M h₀ _
  have e : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ aux_sym_5808 g}, aux_sym_9136 M (Matrix.of τ) i = aux_sym_165 i *
      matrixComplexDef_138 M (matrixComplexSumDef_16 (Matrix.of τ₀) (matrixComplexDef_112 (Matrix.of τ - Matrix.of τ₀))) (aux_sym_78 i) := by
    intro τ hτ
    have := eq_of_complex_lem_96 (Matrix.of τ₀) (hτ.1.sub h₀.1) 1
    rw [one_smul, one_smul, add_sub_cancel] at this
    rw [this, aux_eq_lem_4366]
  exact ((h2.comp τ₀ h1).const_mul (aux_sym_165 i)).differentiableWithinAt.congr e (e τ₀ h₀)

theorem det_complex_eq_lem_7 (h2 : 2 ∣ M) (γ : aux_sym_5458 g) : ∃ (π : aux_sym_6119 g M ≃ aux_sym_6119 g M) (ζ : aux_sym_6119 g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ (∀ T ∈ aux_sym_1465 g M, T.map π.toEmbedding ∈ aux_sym_1465 g M) ∧ ∀ τ ∈ aux_sym_5808 g, ∃ s : ℂ,
      s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
        ∀ i, aux_sym_9136 M (aux_sym_47 γ.1 τ) (π i) = s * ζ i * aux_sym_9136 M τ i := by
  obtain ⟨σ, ζ, hζ, hT, h⟩ := aux_lem_23628 aux_lem_33507 g M h2
    (Nat.pos_of_ne_zero (NeZero.ne M)) γ.1 γ.2
  refine ⟨(aux_sym_78.trans σ.symm).trans aux_sym_78.symm, fun i => aux_sym_165 (aux_sym_78.symm (σ.symm (aux_sym_78 i))) * ζ (σ.symm (aux_sym_78 i)) / aux_sym_165 i,
    fun i => by rw [div_pow, mul_pow, aux_eq_lem_2796, aux_eq_lem_2796, hζ]; simp, fun T hT' => ?_, fun τ hτ => ?_⟩
  · have hb := ((Set.toFinite {T : Finset (aux_sym_10374 g M) | finsetDef_323 M T}).injOn_iff_bijOn_of_mapsTo
      (f := Finset.map σ.toEmbedding) fun T h => hT T h).1 (Finset.map_injective _).injOn
    obtain ⟨T', h1, e⟩ := hb.2.2 ((iff_of_finset_lem_30 T).1 (iff_of_finset_lem_5.1 hT'))
    have e' : T.map ((aux_sym_78.trans σ.symm).trans aux_sym_78.symm).toEmbedding = T'.map aux_sym_78.symm.toEmbedding := by
      ext c
      have := Finset.ext_iff.1 e (σ (aux_sym_78 c))
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply, Equiv.symm_symm]
      exact this.symm
    rw [e']
    exact iff_of_finset_lem_5.2 (eq_of_finset_lem_272 T' h1).1
  · obtain ⟨s, hs, e⟩ := h τ hτ
    refine ⟨s, ?_, fun i => ?_⟩
    · rw [show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul, hs]; rfl
    · have := e (σ.symm (aux_sym_78 i))
      rw [σ.apply_symm_apply] at this
      have ho := aux_ne_zero_lem_576 i
      rw [aux_eq_lem_4366, aux_eq_lem_4366]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [show aux_sym_47 γ.1 τ = matrixComplexDef_22 γ.1 τ from rfl, this]
      field_simp

theorem prod_ne_zero_lem_13 (h4 : 4 ∣ M) (τ : aux_sym_3628 g) (hτ : τ ∈ aux_sym_5808 g) : ∃ T ∈ aux_sym_1465 g M, ∏ i ∈ T, aux_sym_9136 M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := aux_lem_4083 g M (Nat.pos_of_ne_zero (NeZero.ne M)) h4 τ hτ
  refine ⟨_, iff_of_finset_lem_5.2 (eq_of_finset_lem_272 T hT).1, ?_⟩
  rw [prod_eq, (eq_of_finset_lem_272 T hT).2, aux_eq_lem_8482]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => aux_ne_zero_lem_576 i) h

theorem eq_zero_of_complex_deriv_lem_3 (aux_sym_5952 : ∀ τ : aux_sym_3628 g, AuxNs1421 τ → ∃ f : Frame g M, auxDef_8630 M τ f ≠ 0) (τ : aux_sym_3628 g)
    (hτ : τ ∈ aux_sym_5808 g) (Δ : aux_sym_3628 g) (s : ℂ) (hΔ : Δ.IsSymm)
    (h : ∀ i, deriv (fun t : ℂ => aux_sym_9136 M (τ + t • Δ) i) 0 = s * aux_sym_9136 M τ i) : Δ = 0 := by
  classical
  obtain ⟨f, hf⟩ := aux_sym_5952 τ hτ
  have key : ∀ c : aux_sym_10374 g M, matrixComplexDef_138 M τ c * -s +
      ∑ p, matrixComplexDerivDef_16 M τ c p * (2 * Real.pi * I * matrixComplexDef_112 Δ p) = 0 := by
    intro c
    obtain ⟨i, rfl⟩ := aux_sym_78.surjective c
    have h1 := h i
    simp only [aux_eq_lem_4366, deriv_const_mul_field', ← eq_of_complex_lem_96 τ hΔ] at h1
    rw [complex_deriv_eq_lem_38 (complex_deriv_lem_190 M hτ (aux_sym_78 i))] at h1
    have h2 : ∀ p, matrixComplexDerivDef_16 M τ (aux_sym_78 i) p * (2 * Real.pi * I) =
        fderiv ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) (aux_sym_78 i)) 0 (Pi.single p 1) := by
      intro p
      rw [matrixComplexDerivDef_16, div_mul_cancel₀ _ two_pi_I_ne_zero, ← complex_deriv_eq_lem_38 (complex_deriv_lem_190 M hτ (aux_sym_78 i))]
      have : ∀ t : ℂ, matrixComplexSumDef_16 τ (t • (Pi.single p 1 : auxDef_8359 g → ℂ)) = τ + t • matrixComplexDef_129 p := by
        intro t
        simp [matrixComplexSumDef_16, Pi.single_apply]
      simp only [this]
    have h3 : matrixComplexDef_112 Δ = ∑ p, matrixComplexDef_112 Δ p • (Pi.single p 1 : auxDef_8359 g → ℂ) := by
      ext p; simp [Pi.single_apply]
    rw [h3, map_sum] at h1
    simp only [map_smul, smul_eq_mul, ← h2] at h1
    refine mul_left_cancel₀ (aux_ne_zero_lem_576 i) ?_
    rw [mul_add, show ∑ p, matrixComplexDerivDef_16 M τ (aux_sym_78 i) p * (2 * Real.pi * I * matrixComplexDef_112 Δ p) =
      ∑ p, matrixComplexDef_112 Δ p * (matrixComplexDerivDef_16 M τ (aux_sym_78 i) p * (2 * Real.pi * I)) from
        Finset.sum_congr rfl fun p _ => by ring, h1]
    ring
  have aux_sym_6589 := Matrix.eq_zero_of_mulVec_eq_zero hf
    (v := fun o : Option (auxDef_8359 g) => o.elim (-s) fun p => 2 * Real.pi * I * matrixComplexDef_112 Δ p)
    (funext fun r => by
      rw [mulVec, dotProduct, Fintype.sum_option]
      exact key (f r))
  have h0 : matrixComplexDef_112 Δ = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun aux_sym_6589 (some p))).resolve_left two_pi_I_ne_zero
  rw [← eq_of_matrix_complex_lem_151 hΔ, h0]
  simp [matrixComplexSumDef_14]

omit [NeZero M] in
theorem aux_mem_lem_2286 {γ : aux_sym_5458 g} (h : γ ∈ aux_sym_472 g M) : ∀ τ ∈ aux_sym_5808 g, aux_sym_5591 (aux_sym_9136 M τ) (aux_sym_9136 M (aux_sym_47 γ.1 τ)) := by
  have hS := aux_lem_29930 g
  have hM := aux_lem_18577 g
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by
      rw [show aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ from aux_lem_9224 g τ, one_smul]⟩
  | mul γ δ _ _ h1 h2 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h2 τ hτ
    obtain ⟨r, hr, e'⟩ := h1 (aux_sym_47 δ.1 τ) (hS _ _ δ.2 hτ).2
    exact ⟨r * s, mul_ne_zero hr hs, by
      rw [show aux_sym_47 (γ * δ).1 τ = aux_sym_47 γ.1 (aux_sym_47 δ.1 τ) from (hM _ _ _ γ.2 δ.2 hτ).1, e', e, smul_smul]⟩
  | inv γ _ h1 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h1 (aux_sym_47 γ⁻¹.1 τ) (hS _ _ γ⁻¹.2 hτ).2
    rw [← show aux_sym_47 (γ * γ⁻¹).1 τ = aux_sym_47 γ.1 (aux_sym_47 γ⁻¹.1 τ) from (hM _ _ _ γ.2 γ⁻¹.2 hτ).1, mul_inv_cancel,
      show aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ from aux_lem_9224 g τ] at e
    exact ⟨s⁻¹, inv_ne_zero hs, by rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

end Level

theorem aux_lem_1099 : auxDef_5870 := by
  intro g c hc
  obtain ⟨M₁, h₁⟩ := aux_lem_10447 g c hc
  obtain ⟨M₂, p₂, h₂⟩ := aux_lem_12911 g
  obtain ⟨M₃, p₃, h₃⟩ := aux_lem_13032 g
  obtain ⟨M₄, p₄, h₄⟩ := aux_lem_29428 g 2 le_rfl
  obtain ⟨M₅, p₅, h₅⟩ := aux_lem_27656 g
  refine ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄ * M₅, by positivity, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have aux_sym_5663 : 4 ∣ M := dvd_trans ⟨(M₁ + 1) * M₂ * M₃ * M₄ * M₅, by ring⟩ hd
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ aux_sym_5663
  replace h₁ := h₁ M (Nat.le_of_succ_le (Nat.le_of_dvd hM
    (dvd_trans (⟨4 * M₂ * M₃ * M₄ * M₅, by ring⟩ : M₁ + 1 ∣ _) hd)))
  replace h₂ := h₂ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₃ * M₄ * M₅, by ring⟩ hd)
  replace h₃ := h₃ M hM (dvd_trans ⟨2 * (M₁ + 1) * M₂ * M₄ * M₅, by ring⟩ hd)
  replace h₄ := h₄ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₅, by ring⟩ hd) d2
  replace h₅ := h₅ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄, by ring⟩ hd)
  refine ⟨aux_sym_5663, matrix_complex_mem_lem_6, fun T hT => card_eq_of_finset_lem_4 (iff_of_finset_lem_5.1 hT), det_complex_eq_lem_7 d2, prod_ne_zero_lem_13 aux_sym_5663, ?_, ?_, ?_, ?_,
    eq_zero_of_complex_deriv_lem_3 h₅⟩
  · obtain ⟨C, δ, hδ, h⟩ := h₁
    refine ⟨C, δ, hδ, fun τ ⟨hτ, r1, r2, aux_sym_1252, aux_sym_8663⟩ => ?_⟩
    obtain ⟨⟨c', aux_sym_5336⟩, aux_sym_5555, aux_sym_3657⟩ := h τ hτ
      ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), aux_sym_1252, aux_sym_8663⟩
    refine ⟨⟨aux_sym_78.symm c', ?_⟩, fun i => ?_, fun T hT => ?_⟩
    · rwa [aux_eq_lem_4366, norm_mul, norm_eq_lem_98, one_mul, Equiv.apply_symm_apply]
    · rw [aux_eq_lem_4366, norm_mul, norm_eq_lem_98, one_mul]; exact aux_sym_5555 _
    · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => norm_eq_lem_98 i, one_mul, aux_eq_lem_8482]
      exact aux_sym_3657 _ ((iff_of_finset_lem_30 T).1 (iff_of_finset_lem_5.1 hT))
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (toAuxStruct76 x) (fun P h_step_1237 => by
        show eval (toAuxStruct76 x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, aux_sym_1855⟩ := AuxNs394.eval_of_mvpoly_linear_map_lem (homogeneousComponent_isHomogeneous k P) (toAuxStruct76 (g := g) (M := M))
        refine (aux_sym_1855 x).trans (hP k Q hQ fun τ hτ => (aux_sym_1855 _).symm.trans ?_)
        show eval (toAuxStruct76 (aux_sym_9136 M τ)) _ = 0
        rw [aux_eq_lem_8482]
        exact eval_of_mvpoly_lem_14 P _ (fun s => h_step_1237 _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (iff_of_finset_lem_30 T).1 (iff_of_finset_lem_5.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • aux_sym_9136 M τ := complex_injective_lem_2 (by rw [map_smul, aux_eq_lem_8482]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [card_eq_of_finset_lem_4 (iff_of_finset_lem_5.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, h_step_54949⟩ := (aux_iff_lem_698 τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, h_step_54949⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (aux_iff_lem_698 _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', h_step_51736, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (h_step_51736 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := aux_lem_1897 AuxNs6580.aux_lem_19046 g M τ c hM d2 hτ
    have aux_sym_5336 := e1 0 c'
    have aux_sym_5555 := e2 0 c
    rw [mulVec_zero] at aux_sym_5336 aux_sym_5555
    have aux_sym_3657 : κ * matrixComplexDef_138 M τ c' = h 0 * ε c' * matrixComplexDef_138 M τ c' := by
      rw [← e] at aux_sym_5336
      exact (congrFun h_step_54949 c').symm.trans aux_sym_5336
    have aux_sym_9236 : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn aux_sym_3657, mul_div_cancel_left₀ _ (h0 0)]
    rw [aux_sym_9236] at aux_sym_5555
    exact aux_sym_5555
  · intro γ hγ
    obtain ⟨τ, hτ, h_step_31574⟩ := aux_lem_32277 g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (aux_sym_47 γ.1 τ) hτ (aux_lem_29930 g _ _ γ.2 hτ).2
      ((aux_iff_lem_698 _ _).1 (aux_mem_lem_2286 hγ τ hτ))
    let d : aux_sym_5458 g := ⟨δ, hδ⟩
    have hM' := aux_lem_18577 g
    have hfix : matrixComplexDef_3 (d⁻¹ * γ).1 τ = τ := by
      rw [show matrixComplexDef_3 (d⁻¹ * γ).1 τ = matrixComplexDef_3 d⁻¹.1 (aux_sym_47 γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show matrixComplexDef_3 (d⁻¹ * d).1 τ = matrixComplexDef_3 d⁻¹.1 (matrixComplexDef_3 δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact aux_lem_9224 g τ
    have h_step_34342 : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases h_step_31574 _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [h_step_34342, h1, mul_one]; exact hcg
    · right; rw [h_step_34342, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem aux_lem_6098 : auxDef_369 := aux_lem_33465 aux_lem_1099

theorem aux_lem_8631 (hA : AuxNs76) : auxDef_2083 := aux_lem_27721 aux_lem_1099 aux_lem_9936 hA

end aux_sym_9078.aux_sym_956
