module
public import Proofs.MvPolynomial.MvpolyMatrixDet32

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

private def mvpolyMatrixComplexDef_44 (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (auxDef_1708 g M) k →
    (∀ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      matrixComplexExpDef_24 g L (ρ * k) (fun τ => aeval (matrixComplexProdDef_2 σ ζ τ) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → aeval (aux_sym_2204 M τ) G = 0

private abbrev complexDef_467 (g M : ℕ) : Type :=
  {p : (aux_sym_10374 g M ≃ aux_sym_10374 g M) × (aux_sym_10374 g M → ℂ) //
    ∀ c, p.2 c ^ (8 * M ^ 2) = 1}

private theorem eq_of_matrix_complex_lem_58 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexProdDef_2 (Equiv.refl (aux_sym_10374 g M)) (fun _ => 1) τ = aux_sym_2204 M τ := by
  funext x
  cases x <;> simp [matrixComplexProdDef_2, aux_sym_2204]

private theorem of_matrix_complex_lem_29 {g L : ℕ} {t t' : ℝ}
    {F : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : t' ≤ t) (hF : matrixComplexExpDef_24 g L t F) :
    matrixComplexExpDef_24 g L t' F := by
  obtain ⟨a, ha, hs⟩ := hF
  exact ⟨a, fun T hT => ⟨(ha T hT).1, h.trans (ha T hT).2⟩, hs⟩

private theorem of_mvpoly_complex_lem {g M k : ℕ}
    {G : MvPolynomial (aux_sym_10374 g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : aux_sym_10374 g M → aux_sym_10374 g M ⊕ Frame g M) G).IsWeightedHomogeneous
      (auxDef_1708 g M) k := by
  rw [← G.support_sum_monomial_coeff, map_sum]
  simp_rw [rename_monomial]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
  simp [auxDef_1708]

private theorem aux_lem_13502 {g M L : ℕ} {ρ : ℝ} (h : mvpolyMatrixComplexDef_44 g M L ρ) :
    mvpolyMatrixComplexDef_31 g M L ρ := by
  intro k G hk hG aux_sym_4200 τ hτ
  have e : ∀ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
      (fun τ => aeval (matrixComplexProdDef_2 σ ζ τ)
        (rename (Sum.inl : aux_sym_10374 g M → aux_sym_10374 g M ⊕ Frame g M) G)) =
        fun τ => eval (fun c => ζ c * matrixComplexDef_138 M τ (σ c)) G := by
    intro σ ζ
    funext τ
    rw [aeval_rename]
    rfl
  have aux_sym_6589 := h k _ hk (of_mvpoly_complex_lem hG)
    (fun σ ζ hζ => by rw [e σ ζ]; exact aux_sym_4200 σ ζ hζ) τ hτ
  rw [aeval_rename] at aux_sym_6589
  exact aux_sym_6589

private theorem aux_lem_30048 {M L : ℕ} : mvpolyMatrixComplexDef_44 0 M L 1 := by
  intro k G hk _ aux_sym_4200 τ hτ
  obtain ⟨a, ha, hsum⟩ := aux_sym_4200 (Equiv.refl _) (fun _ => 1) (fun _ => one_pow _)
  have hz : ∀ T, a T = 0 := by
    intro T
    by_contra hT
    have ht := (ha T hT).2
    simp only [sumDef_26, Finset.univ_eq_empty, Finset.sum_empty, Int.cast_zero,
      one_mul] at ht
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h0 : HasSum (fun T : auxDef_8359 0 → ℤ => a T *
      exp (2 * Real.pi * I * (∑ p : auxDef_8359 0, (T p : ℂ) * τ p.1.1 p.1.2) / L)) 0 := by
    simp [hz]
  have aux_sym_6589 : aeval (matrixComplexProdDef_2 (Equiv.refl _) (fun _ => 1) τ) G = 0 := (hsum τ hτ).unique h0
  rwa [eq_of_matrix_complex_lem_58] at aux_sym_6589

private theorem aux_lem_13878 {g M : ℕ} (hM : 0 < M) : Finite (complexDef_467 g M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  let e : complexDef_467 g M → (aux_sym_10374 g M ≃ aux_sym_10374 g M) ×
      (aux_sym_10374 g M → (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset) :=
    fun p => (p.1.1, fun c => ⟨p.1.2 c, by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]; exact p.2 c⟩)
  refine Finite.of_injective e ?_
  rintro ⟨⟨σ, ζ⟩, hζ⟩ ⟨⟨σ', ζ'⟩, hζ'⟩ h_step_12015
  simp only [e, Prod.mk.injEq] at h_step_12015
  obtain ⟨h1, h2⟩ := h_step_12015
  subst h1
  have : ζ = ζ' := funext fun c => congrArg Subtype.val (congrFun h2 c)
  subst this
  rfl

private theorem det_complex_of_matrix_lem_10 (h_step_16885 : matrixDetComplexDef_61) (hI : matrixDetComplexDef_76) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) {h : ℂ}
    (hh : h ^ 2 = (matrixComplexDef_19 γ τ).det) {k : ℕ} {x y : ℂ} (hxy : x = h ^ k * y) :
    ‖x‖ * ((matrixComplexDef_22 γ τ).map Complex.im).det ^ ((k : ℝ) / 4) =
      ‖y‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4) := by
  have hd : (matrixComplexDef_19 γ τ).det ≠ 0 :=
    (h_step_16885 g γ hγ τ hτ).1.ne_zero
  have aux_sym_8602 : h ≠ 0 := by
    rintro rfl
    exact hd (by rw [← hh]; ring)
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr aux_sym_8602
  have hnd : ‖(matrixComplexDef_19 γ τ).det‖ = ‖h‖ ^ 2 := by rw [← hh, norm_pow]
  have hY : 0 ≤ (τ.map Complex.im).det := hτ.2.det_pos.le
  have aux_sym_5406 : ((‖h‖ ^ 2) ^ 2) ^ ((k : ℝ) / 4) = ‖h‖ ^ k := by
    rw [← pow_mul, ← Real.rpow_natCast (‖h‖) (2 * 2), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (‖h‖) k]
    congr 1
    push_cast
    ring
  rw [hI g γ hγ τ hτ, hnd, hxy, norm_mul, norm_pow, Real.div_rpow hY (by positivity), aux_sym_5406]
  field_simp

private theorem aux_exists_lem_432 (h_step_9608 : mvpolyMatrixDetDef_24) (h_step_45494 : mvpolyComplexContinuousDef_3)
    (h_step_16885 : matrixDetComplexDef_61) (hI : matrixDetComplexDef_76) (hR : matrixComplexDef_142)
    (hMax : matrixDetComplexDef_19)
    (h_step_49374 : matrixComplexDef_33) (h_step_34044 : mvpolyMatrixComplexDef_15) {g M L : ℕ} (hM2 : 2 ∣ M)
    (aux_sym_7333 : 0 < M) (h_step_14704 : 0 < L) {ρ' : ℝ} (h_step_30039 : mvpolyMatrixComplexDef_31 g M L ρ') :
    ∃ ρ, mvpolyMatrixComplexDef_44 (g + 1) M L ρ := by
  obtain ⟨aux_sym_6104, hs⟩ := h_step_34044 g M L hM2 aux_sym_7333 h_step_14704 ρ' h_step_30039
  obtain ⟨c, hc, h_step_23599⟩ := hR (g + 1)
  obtain ⟨ρ₀, h₀⟩ := h_step_49374 (g + 1) L c h_step_14704 hc
  refine ⟨max aux_sym_6104 ρ₀, fun k G hk hG aux_sym_4200 τ hτ => ?_⟩
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_34485 : ∀ (σ : aux_sym_10374 (g + 1) M ≃ aux_sym_10374 (g + 1) M)
      (ζ : aux_sym_10374 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      matrixComplexExpDef_24 (g + 1) L (aux_sym_6104 * k) (fun τ => aeval (matrixComplexProdDef_2 σ ζ τ) G) :=
    fun σ ζ hζ => of_matrix_complex_lem_29
      (mul_le_mul_of_nonneg_right (le_max_left _ _) aux_sym_6142) (aux_sym_4200 σ ζ hζ)
  have := aux_lem_13878 (g := g + 1) aux_sym_7333
  let j₀ : complexDef_467 (g + 1) M := ⟨(Equiv.refl _, fun _ => 1), fun _ => one_pow _⟩
  have : Nonempty (complexDef_467 (g + 1) M) := ⟨j₀⟩
  let F : complexDef_467 (g + 1) M → Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ :=
    fun i τ => aeval (matrixComplexProdDef_2 i.1.1 i.1.2 τ) G
  obtain ⟨i, τ₀, h_step_13602, h_step_16572, hmax⟩ := hMax (g + 1) c ((k : ℝ) / 4) (complexDef_467 (g + 1) M) F hc
    (by positivity) h_step_23599 (fun i => h_step_45494 _ _ _ _ _)
    (fun γ hγ i => by
      obtain ⟨σ', ζ', hζ', hT⟩ := h_step_9608 (g + 1) M hM2 aux_sym_7333 γ hγ i.1.1 i.1.2 i.2
      refine ⟨⟨(σ', ζ'), hζ'⟩, fun τ hτ => ?_⟩
      obtain ⟨h, hh, hG'⟩ := hT τ hτ
      exact det_complex_of_matrix_lem_10 h_step_16885 hI hγ hτ hh (hG' k G hG))
    (fun ε hε => by
      obtain ⟨R, hR'⟩ := hs c hc k G hk hG h_step_34485 ε hε
      exact ⟨R, fun i τ hτ h_step_50949 h_step_30274 => hR' i.1.1 i.1.2 i.2 τ hτ h_step_50949 h_step_30274⟩)
  have aux_sym_6647 : F i τ₀ = 0 :=
    h₀ k (F i) τ₀ hk (of_matrix_complex_lem_29
      (mul_le_mul_of_nonneg_right (le_max_right _ _) aux_sym_6142) (aux_sym_4200 i.1.1 i.1.2 i.2)) h_step_13602 h_step_16572
      (fun τ hτ => hmax i τ hτ)
  have hle := hmax j₀ τ hτ
  rw [aux_sym_6647, norm_zero, zero_mul] at hle
  have hpos : 0 < (τ.map Complex.im).det ^ ((k : ℝ) / 4) :=
    Real.rpow_pos_of_pos hτ.2.det_pos _
  have hn : ‖F j₀ τ‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (F j₀ τ)]) (norm_nonneg _)
  have aux_sym_6589 := norm_eq_zero.mp hn
  simpa [F, j₀, eq_of_matrix_complex_lem_58] using aux_sym_6589

theorem aux_lem_13981 : auxDef_4136 := by
  intro h_step_9608 h_step_45494 h_step_16885 hI hR hMax h_step_49374 h_step_34044 g M hM2 aux_sym_7333 L h_step_14704
  have key : ∀ g : ℕ, ∃ ρ, mvpolyMatrixComplexDef_44 g M L ρ := by
    intro g
    induction g with
    | zero => exact ⟨1, aux_lem_30048⟩
    | succ g ih =>
      obtain ⟨ρ', h'⟩ := ih
      exact aux_exists_lem_432 h_step_9608 h_step_45494 h_step_16885 hI hR hMax h_step_49374 h_step_34044 hM2 aux_sym_7333 h_step_14704
        (aux_lem_13502 h')
  obtain ⟨ρ, hρ⟩ := key g
  exact ⟨ρ, fun k G hk hG aux_sym_4200 => hρ k G hk hG aux_sym_4200⟩

end aux_sym_5167.aux_sym_6953
