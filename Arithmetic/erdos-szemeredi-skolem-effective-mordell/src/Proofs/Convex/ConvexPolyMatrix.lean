module
public import Proofs.Matrix.MatrixDetComplex35
public import Proofs.Matrix.MatrixDetComplexEq33
public import Proofs.General.AuxLemmas164
public import Proofs.Measure.MeasureIntegrableIntegralLe

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma exp_of_matrix_complex_lem_13 {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (s : ℂ)
    (hs : ∀ w, matrixComplexExpDef_12 τ' 0 0 (P *ᵥ w) * exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) =
      s * matrixComplexExpDef_12 τ 0 0 w)
    (m₁ m₂ x y : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    matrixComplexExpDef_12 τ' x y 0 =
      exp (Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂)) * s * matrixComplexExpDef_12 τ m₁ m₂ 0 := by
  set w := τ *ᵥ m₁ + m₂ with hw
  have aux_sym_5336 := exp_of_matrix_complex_lem_7 hτ' x y 0
  have aux_sym_5555 := exp_of_matrix_complex_lem_7 hτ m₁ m₂ 0
  simp only [zero_add] at aux_sym_5336 aux_sym_5555
  rw [hx] at aux_sym_5336
  rw [← hw] at aux_sym_5555
  have h_step_12413 : matrixComplexExpDef_12 τ' 0 0 (P *ᵥ w) =
      s * matrixComplexExpDef_12 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
    rw [← hs w, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [aux_sym_5336, aux_sym_5555, h_step_12413]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ w - x ⬝ᵥ y := by
    rw [show τ' *ᵥ x = P *ᵥ w - y by rw [← hx]; abel, dotProduct_sub]
  have aux_sym_7370 : x ⬝ᵥ P *ᵥ w = m₁ ⬝ᵥ w - w ⬝ᵥ N *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ w) w]
  have aux_sym_9301 : m₁ ⬝ᵥ w = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by
    rw [hw, dotProduct_add]
  have E : Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
      Real.pi * I * (w ⬝ᵥ N *ᵥ w) = Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂) +
        (Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ m₂)) := by
    rw [S1, aux_sym_7370, aux_sym_9301]; ring
  calc exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y)) *
        (s * matrixComplexExpDef_12 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)))
      = exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
          Real.pi * I * (w ⬝ᵥ N *ᵥ w)) * s * matrixComplexExpDef_12 τ 0 0 w := by
        simp only [Complex.exp_add]; ring
    _ = _ := by rw [E, Complex.exp_add]; ring

private abbrev auxDef_8435 (u : Fin g → ℤ) : Fin g → ℂ := fun j => ((u j : ℤ) : ℂ) / 2

private lemma complex_eq_lem_339 {w : Fin g → ℤ} (hw : ∀ i, 2 ∣ w i) :
    complexDef_594 (fun i => w i / 2) = fun i => ((w i : ℤ) : ℂ) / 2 := by
  ext i
  obtain ⟨k, hk⟩ := hw i
  simp only [complexDef_594, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma matrix_complex_ne_zero_lem_5 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : AuxNs5772 2 γ) (u v : Fin g → ℤ) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ s : ℂ,
      matrixComplexExpDef_5 γ τ s →
        matrixComplexExpDef_12 (matrixComplexDef_3 γ τ) (auxDef_8435 u) (auxDef_8435 v) 0 =
          ε * s * matrixComplexExpDef_12 τ (auxDef_8435 u) (auxDef_8435 v) 0 := by
  set aux_sym_8442 := matrixComplexDef_197 γ.toBlocks₁₁ with h_step_30459
  set aux_sym_7990 := matrixComplexDef_197 γ.toBlocks₁₂ with hBc
  set aux_sym_2428 := matrixComplexDef_197 γ.toBlocks₂₁ with h_step_10688
  set Dc := matrixComplexDef_197 γ.toBlocks₂₂ with h_step_3241
  have hm : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      matrixComplexDef_197 (X - 1) = matrixComplexDef_197 X - 1 := fun X => by
    ext a b
    by_cases h : a = b <;> simp [matrixComplexDef_197, h]
  have aux_sym_398 : ∀ (X : Matrix (Fin g) (Fin g) ℤ), (∀ i j, 2 ∣ X i j) → ∀ (p : Fin g → ℤ) i,
      2 ∣ (X *ᵥ p) i := fun X hX p i => by
    simp only [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (hX i j).mul_right _
  have hD : ∀ i j, 2 ∣ (γ.toBlocks₂₂ - 1) i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inr j)
    simpa [toBlocks₂₂, Matrix.one_apply, Matrix.sub_apply] using this
  have hA : ∀ i j, 2 ∣ (γ.toBlocks₁₁ - 1) i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inl j)
    simpa [toBlocks₁₁, Matrix.one_apply, Matrix.sub_apply] using this
  have hC : ∀ i j, 2 ∣ γ.toBlocks₂₁ i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inl j)
    simpa [toBlocks₂₁] using this
  have hB : ∀ i j, 2 ∣ γ.toBlocks₁₂ i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inr j)
    simpa [toBlocks₁₂] using this
  set aux_sym_4640 : Fin g → ℤ := (γ.toBlocks₂₂ - 1) *ᵥ u - γ.toBlocks₂₁ *ᵥ v with hkv
  set lv : Fin g → ℤ := (γ.toBlocks₁₁ - 1) *ᵥ v - γ.toBlocks₁₂ *ᵥ u with hlv
  have aux_sym_969 : ∀ i, 2 ∣ aux_sym_4640 i := fun i => by
    rw [hkv, Pi.sub_apply]; exact dvd_sub (aux_sym_398 _ hD u i) (aux_sym_398 _ hC v i)
  have aux_sym_7560 : ∀ i, 2 ∣ lv i := fun i => by
    rw [hlv, Pi.sub_apply]; exact dvd_sub (aux_sym_398 _ hA v i) (aux_sym_398 _ hB u i)
  set k : Fin g → ℤ := fun i => aux_sym_4640 i / 2
  set l : Fin g → ℤ := fun i => lv i / 2
  set x : Fin g → ℂ := auxDef_8435 u + complexDef_594 k with h_step_5469
  set y : Fin g → ℂ := auxDef_8435 v + complexDef_594 l with h_step_11123
  have hcast : ∀ (X : Matrix (Fin g) (Fin g) ℤ) (p : Fin g → ℤ),
      (fun i => (((X *ᵥ p) i : ℤ) : ℂ) / 2) = matrixComplexDef_197 X *ᵥ auxDef_8435 p := by
    intro X p; ext i
    simp only [mulVec, dotProduct, matrixComplexDef_197, Matrix.map_apply, auxDef_8435]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hxe : x = Dc *ᵥ auxDef_8435 u - aux_sym_2428 *ᵥ auxDef_8435 v := by
    rw [h_step_5469, complex_eq_lem_339 aux_sym_969]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₂₂ - 1) u) i
    have h2' := congrFun (hcast γ.toBlocks₂₁ v) i
    simp only [hkv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, h_step_3241, h_step_10688]
    simp only [Pi.sub_apply, auxDef_8435]
    ring
  have h_step_25185 : y = aux_sym_8442 *ᵥ auxDef_8435 v - aux_sym_7990 *ᵥ auxDef_8435 u := by
    rw [h_step_11123, complex_eq_lem_339 aux_sym_7560]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₁₁ - 1) v) i
    have h2' := congrFun (hcast γ.toBlocks₁₂ u) i
    simp only [hlv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, h_step_30459, hBc]
    simp only [Pi.sub_apply, auxDef_8435]
    ring
  refine ⟨exp (-(2 * Real.pi * I * (x ⬝ᵥ complexDef_594 l))) *
    exp (Real.pi * I * (x ⬝ᵥ y - auxDef_8435 u ⬝ᵥ auxDef_8435 v)), by
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), fun τ hτ s hs => ?_⟩
  obtain ⟨h_step_16678, -, hP₁, hP₂, hQ, hN⟩ := det_eq_of_matrix_complex_lem_8 aux_lem_33507 hγ hτ
  have hs' : ∀ w, matrixComplexExpDef_12 (matrixComplexDef_22 γ τ) 0 0 ((matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ w) *
      exp (-(Real.pi * I * (w ⬝ᵥ (aux_sym_2428ᵀ * (matrixComplexDef_19 γ τ)⁻¹ᵀ) *ᵥ w))) =
        s * matrixComplexExpDef_12 τ 0 0 w := fun w => hs w
  change matrixComplexExpDef_12 (matrixComplexDef_22 γ τ) (auxDef_8435 u) (auxDef_8435 v) 0 = _
  generalize (matrixComplexDef_19 γ τ)⁻¹ᵀ = P at hs' hP₁ hP₂ hQ hN
  generalize matrixComplexDef_22 γ τ = τ' at hs' hP₁ hP₂ h_step_16678 ⊢
  have h_step_29835 : Pᵀ * aux_sym_2428 = aux_sym_2428ᵀ * P := by
    have := hN.eq
    rw [transpose_mul, transpose_transpose] at this
    exact this
  have h_step_40429 : Pᵀ * Dc + Pᵀ * aux_sym_2428 * τ = 1 := by
    have := congrArg transpose hQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq,
      Matrix.mul_add, ← Matrix.mul_assoc] at this
    exact this
  have h_step_49761 : Pᵀ * Dc = 1 - aux_sym_2428ᵀ * P * τ := by
    rw [← h_step_40429, ← h_step_29835]; abel
  have hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ auxDef_8435 u + auxDef_8435 v) := by
    rw [hxe, h_step_25185, mulVec_add, mulVec_mulVec, hP₂, hP₁]
    simp only [mulVec_sub, sub_mulVec, mulVec_mulVec]
    abel
  have hy : Pᵀ *ᵥ x = auxDef_8435 u - (aux_sym_2428ᵀ * P) *ᵥ (τ *ᵥ auxDef_8435 u + auxDef_8435 v) := by
    rw [hxe, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_step_49761, h_step_29835]
    simp only [sub_mulVec, one_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have key := exp_of_matrix_complex_lem_13 hτ.1 h_step_16678.1 s hs' _ _ x y hx hy
  have hshift : matrixComplexExpDef_12 τ' x y 0 =
      exp (2 * Real.pi * I * (x ⬝ᵥ complexDef_594 l)) * matrixComplexExpDef_12 τ' (auxDef_8435 u) (auxDef_8435 v) 0 := by
    rw [h_step_11123, exp_of_matrix_complex_lem_11, h_step_5469, eq_of_matrix_complex_lem_79]
  have hfin : matrixComplexExpDef_12 τ' (auxDef_8435 u) (auxDef_8435 v) 0 =
      exp (-(2 * Real.pi * I * (x ⬝ᵥ complexDef_594 l))) * matrixComplexExpDef_12 τ' x y 0 := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hfin, key]
  ring

private lemma eq_of_matrix_complex_lem_274 (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g 2) :
    matrixComplexDef_138 2 τ c = matrixComplexExpDef_12 τ (auxDef_8435 fun j => ((c.1 j : ℕ) : ℤ))
      (auxDef_8435 fun j => ((c.2 j : ℕ) : ℤ)) 0 := by
  unfold matrixComplexDef_138
  rw [eq_of_matrix_complex_lem_252]
  congr 1 <;> ext j <;> simp [complexDef_611, auxDef_8435]

private lemma mem_of_matrix_complex_lem_9 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    τ ∈ matrixComplexDef_18 g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]; ext i j; simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma convex_matrix_lem : Convex ℝ {τ : Matrix (Fin g) (Fin g) ℂ | AuxNs1421 τ} := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul a).add (hy.1.smul b), ?_⟩
  have aux_sym_5060 : (a • x + b • y).map Complex.im = a • x.map Complex.im + b • y.map Complex.im := by
    ext i j; simp
  rw [aux_sym_5060]
  rcases ha.lt_or_eq with ha' | ha'
  · exact (hx.2.smul ha').add_posSemidef (hy.2.posSemidef.smul hb)
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy.2

private lemma matrix_complex_lem_28 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (matrixComplexDef_3 γ) {τ : Matrix (Fin g) (Fin g) ℂ | AuxNs1421 τ} := by
  intro τ hτ
  have aux_sym_6395 : IsUnit (matrixComplexDef_27 γ τ).det := (aux_lem_33507 g γ hγ τ hτ).1
  have hden : Continuous (matrixComplexDef_27 γ) := by
    unfold matrixComplexDef_27
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (matrixComplexDef_27 γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (matrixComplexDef_27 γ τ).det := by
      have := NormedRing.inverse_continuousAt aux_sym_6395.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have hnum : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ =>
      (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have : ContinuousAt (matrixComplexDef_3 γ) τ := by
    unfold matrixComplexDef_3
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt

theorem aux_lem_30053 : matrixDetComplexDef_54 := by
  classical
  intro g γ hγ h2
  obtain ⟨σ, ζ, -, aux_sym_3024⟩ :=
    aux_lem_13831 aux_lem_33507 g 2 (dvd_refl 2) two_pos γ hγ
  choose ε hε0 hε using fun c : aux_sym_10374 g 2 => matrix_complex_ne_zero_lem_5 hγ h2
    (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ))
  have hθ : ∀ τ, AuxNs1421 τ → ∀ s, matrixComplexExpDef_5 γ τ s → ∀ c,
      matrixComplexDef_138 2 (matrixComplexDef_3 γ τ) c = ε c * s * matrixComplexDef_138 2 τ c := by
    intro τ hτ s hs c
    rw [eq_of_matrix_complex_lem_274, eq_of_matrix_complex_lem_274]
    exact hε c τ hτ s hs
  have aux_sym_6395 : ∀ τ, AuxNs1421 τ → (matrixComplexDef_27 γ τ).det ≠ 0 := fun τ hτ =>
    (aux_lem_33507 g γ hγ τ hτ).1.ne_zero
  set T : Matrix (aux_sym_10374 g 2) (aux_sym_10374 g 2) ℂ :=
    fun c d => if d = σ c then ζ c / ε c else 0 with hT
  set S : Set ℂ := ((T.charpoly.roots.map fun r => r ^ 2).toFinset : Set ℂ) with hS
  have h_step_39743 : S.Finite := Finset.finite_toSet _
  have aux_sym_1515 : ∀ τ, AuxNs1421 τ → ∀ s, matrixComplexExpDef_5 γ τ s →
      s ^ 2 / (matrixComplexDef_27 γ τ).det ∈ S := by
    intro τ hτ s hs
    obtain ⟨h, h_step_269, hrel⟩ := aux_sym_3024 τ hτ
    have hd := aux_sym_6395 τ hτ
    have h_step_5803 : h ^ 2 = (matrixComplexDef_27 γ τ).det := h_step_269
    have aux_sym_8602 : h ≠ 0 := by
      rintro rfl
      exact hd (by rw [← h_step_5803]; ring)
    set V : aux_sym_10374 g 2 → ℂ := fun c => matrixComplexDef_138 2 τ c with hV
    obtain ⟨c₀, hc₀⟩ := aux_lem_33120 g 2 (dvd_refl 2) two_pos τ hτ
    have hV0 : V ≠ 0 := fun h0 => hc₀ (congrFun h0 c₀)
    have h_step_24441 : T *ᵥ V = (s / h) • V := by
      ext c
      have e1 := hθ τ hτ s hs c
      have e2 := hrel c
      have e : ε c * s * V c = h * ζ c * V (σ c) := by
        rw [hV]; rw [← e1]; exact e2
      simp only [mulVec, dotProduct, hT, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (hε0 c) aux_sym_8602]
      linear_combination -e
    have aux_sym_5181 : (Matrix.scalar _ (s / h) - T) *ᵥ V = 0 := by
      have aux_sym_9897 : (Matrix.scalar (aux_sym_10374 g 2) (s / h)) *ᵥ V = (s / h) • V := by
        ext c; simp [Matrix.scalar_apply, mulVec_diagonal]
      rw [sub_mulVec, aux_sym_9897, h_step_24441, sub_self]
    have h_step_5008 : (Matrix.scalar _ (s / h) - T).det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).1 ⟨V, hV0, aux_sym_5181⟩
    have aux_sym_5102 : s / h ∈ T.charpoly.roots := by
      rw [Polynomial.mem_roots (T.charpoly_monic.ne_zero), Polynomial.IsRoot, eval_charpoly]
      exact h_step_5008
    have : s ^ 2 / (matrixComplexDef_27 γ τ).det = (s / h) ^ 2 := by
      rw [← h_step_5803]; field_simp
    rw [this, hS]
    simp only [Finset.coe_sort_coe, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_coe]
    exact ⟨s / h, aux_sym_5102, rfl⟩
  have huniq : ∀ τ, AuxNs1421 τ → ∀ s s', matrixComplexExpDef_5 γ τ s → matrixComplexExpDef_5 γ τ s' →
      s = s' := by
    intro τ hτ s s' hs hs'
    obtain ⟨c₀, hc₀⟩ := aux_lem_33120 g 2 (dvd_refl 2) two_pos τ hτ
    have e := (hθ τ hτ s hs c₀).symm.trans (hθ τ hτ s' hs' c₀)
    exact mul_left_cancel₀ (hε0 c₀) (mul_right_cancel₀ hc₀ e)
  set F : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if hτ : AuxNs1421 τ then
    (complex_ne_zero_of_matrix_lem_7 hγ h2 hτ).choose ^ 2 / (matrixComplexDef_27 γ τ).det else 0 with h_step_29193
  have hF : ∀ τ (hτ : AuxNs1421 τ) s, matrixComplexExpDef_5 γ τ s →
      F τ = s ^ 2 / (matrixComplexDef_27 γ τ).det := by
    intro τ hτ s hs
    rw [h_step_29193]
    simp only [dif_pos hτ]
    rw [huniq τ hτ _ s (complex_ne_zero_of_matrix_lem_7 hγ h2 hτ).choose_spec.2 hs]
  have hdc : Continuous fun τ => (matrixComplexDef_27 γ τ).det := by
    unfold matrixComplexDef_27
    exact ((continuous_const.matrix_mul continuous_id).add continuous_const).matrix_det
  have hcont : ContinuousOn F {τ | AuxNs1421 τ} := by
    intro τ₀ h_step_13602
    obtain ⟨c₀, hc₀⟩ := aux_lem_33120 g 2 (dvd_refl 2) two_pos τ₀ h_step_13602
    have h_step_5732 : ContinuousOn (fun τ => matrixComplexDef_138 2 τ c₀) {τ | AuxNs1421 τ} :=
      ((aux_lem_12940 g 2).1 c₀).2.mono fun τ hτ => mem_of_matrix_complex_lem_9 hτ
    have h_step_46402 : ContinuousOn (fun τ => matrixComplexDef_138 2 (matrixComplexDef_3 γ τ) c₀) {τ | AuxNs1421 τ} :=
      ((aux_lem_12940 g 2).1 c₀).2.comp (matrix_complex_lem_28 hγ)
        fun τ hτ => mem_of_matrix_complex_lem_9 (aux_lem_33507 g γ hγ τ hτ).2.1
    set G : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ =>
      (matrixComplexDef_138 2 (matrixComplexDef_3 γ τ) c₀ / (ε c₀ * matrixComplexDef_138 2 τ c₀)) ^ 2 /
        (matrixComplexDef_27 γ τ).det with h_step_15761
    have hG : ContinuousWithinAt G {τ | AuxNs1421 τ} τ₀ :=
      (((h_step_46402 τ₀ h_step_13602).div (continuousWithinAt_const.mul (h_step_5732 τ₀ h_step_13602))
        (mul_ne_zero (hε0 c₀) hc₀)).pow 2).div hdc.continuousWithinAt (aux_sym_6395 τ₀ h_step_13602)
    have hFG : ∀ τ, AuxNs1421 τ → matrixComplexDef_138 2 τ c₀ ≠ 0 → F τ = G τ := by
      intro τ hτ aux_sym_8036
      obtain ⟨s, -, hs⟩ := complex_ne_zero_of_matrix_lem_7 hγ h2 hτ
      rw [hF τ hτ s hs, h_step_15761]
      simp only
      rw [hθ τ hτ s hs c₀]
      have hq : ε c₀ * s * matrixComplexDef_138 2 τ c₀ / (ε c₀ * matrixComplexDef_138 2 τ c₀) = s := by
        rw [div_eq_iff (mul_ne_zero (hε0 c₀) aux_sym_8036)]; ring
      rw [hq]
    have aux_sym_8036 : ∀ᶠ τ in nhdsWithin τ₀ {τ | AuxNs1421 τ}, matrixComplexDef_138 2 τ c₀ ≠ 0 :=
      (h_step_5732 τ₀ h_step_13602).eventually (isOpen_compl_singleton.mem_nhds hc₀)
    have aux_sym_398 : F =ᶠ[nhdsWithin τ₀ {τ | AuxNs1421 τ}] G := by
      filter_upwards [self_mem_nhdsWithin, aux_sym_8036] with τ hτ h_step_8896
      exact hFG τ hτ h_step_8896
    exact hG.congr_of_eventuallyEq aux_sym_398 (hFG τ₀ h_step_13602 hc₀)
  have h_step_29174 : AuxNs1421 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
    refine ⟨Matrix.isSymm_one.smul I, ?_⟩
    have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1]
    exact Matrix.PosDef.one
  have hmaps : Set.MapsTo F {τ | AuxNs1421 τ} S := fun τ hτ => by
    obtain ⟨s, -, hs⟩ := complex_ne_zero_of_matrix_lem_7 hγ h2 hτ
    rw [hF τ hτ s hs]
    exact aux_sym_1515 τ hτ s hs
  refine ⟨F (I • 1), fun τ hτ s hs => ?_⟩
  have hc := convex_matrix_lem.isPreconnected.constant_of_mapsTo h_step_39743.isDiscrete hcont hmaps hτ h_step_29174
  rw [← hc, hF τ hτ s hs, div_mul_cancel₀ _ (aux_sym_6395 τ hτ)]

end aux_sym_5167.aux_sym_6953

