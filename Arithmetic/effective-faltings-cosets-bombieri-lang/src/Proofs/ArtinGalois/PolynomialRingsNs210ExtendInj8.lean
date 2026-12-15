module

public import Proofs.ArtinGalois.PolynomialRingsNs210LawsMvpolyPoly154

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting.PolynomialRingsNs210

open MvPolynomial Encodable Arithmetic2.V.EffectiveForm

section Extend

variable {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}

abbrev injDef_8 (s : ℕ) : Fin a ⊕ Fin n ⊕ Fin s → Fin a ⊕ Fin n ⊕ Fin (s + 1) :=
  Sum.map id (Sum.map id Fin.castSucc)

omit [CharZero K] in
lemma mvpoly_poly_inj_exists_lem_4 (s : ℕ) : Function.Injective (injDef_8 (a := a) (n := n) s) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.map_injective.2
    ⟨Function.injective_id, Fin.castSucc_injective s⟩⟩

lemma artin_galois_mem_of_mvpoly_poly_lem_100 (C : SchemesCurvesNs632 y n) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ)
    (hf : aeval (Sum.elim y C.x) f ≠ 0) :
    ∃ C' : SchemesCurvesNs632 y n, (∀ i, ∃ i', C'.x i' = C.x i) ∧
      (∃ i', C'.x i' = aeval (Sum.elim y C.x) f) ∧
      ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, C.x i ∈ O) → ∀ i, C'.x i ∈ O := by
  classical
  set e := injDef_8 (a := a) (n := n) C.s
  set v := aeval (Sum.elim y C.x) f
  let x' : Fin n ⊕ Fin (C.s + 1) → K :=
    Sum.elim (C.x ∘ Sum.inl) (Fin.lastCases v (C.x ∘ Sum.inr))
  have hx' : Sum.elim y x' ∘ e = Sum.elim y C.x := by
    funext i
    rcases i with i | i | i <;> simp [e, x']
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ p : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      aeval (Sum.elim y x') (rename e p) = aeval (Sum.elim y C.x) p := fun p => by
    rw [aeval_rename, hx']
  let ρ' : Fin (C.s + 1) → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin (C.s + 1)) ℤ :=
    Fin.lastCases (X (Sum.inr (Sum.inr (Fin.last C.s))) - rename e f) fun i => rename e (C.ρ i)
  have h_step_hyp_61628 : ∀ p : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      pderiv (Sum.inr (Sum.inr (Fin.last C.s))) (rename e p) = 0 := by
    intro p
    refine pderiv_eq_zero_of_notMem_vars fun h => ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename e p h)
    rcases i with i | i | i <;> simp [e] at hi
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j : Fin (C.s + 1) => pderiv (Sum.inr (Sum.inr j)) (ρ' i)).det =
      rename e (Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).det := by
    rw [Matrix.det_succ_column _ (Fin.last C.s), Fin.sum_univ_castSucc]
    simp only [Matrix.of_apply, ρ', Fin.lastCases_castSucc, Fin.lastCases_last, h_step_hyp_61628,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, map_sub, pderiv_X, Pi.single_eq_same,
      sub_zero, mul_one, Fin.succAbove_last]
    rw [show ((Fin.last C.s : ℕ) + (Fin.last C.s : ℕ)) = 2 * C.s by simp; ring, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul]
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_castSucc,
      AlgHom.mapMatrix_apply, Matrix.map_apply]
    exact pderiv_rename (R := ℤ) (mvpoly_poly_inj_exists_lem_4 (a := a) (n := n) C.s)
      (Sum.inr (Sum.inr j)) (C.ρ i)
  refine ⟨⟨C.s + 1, x', ρ', rename e C.inv, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rcases i with i | i
    · exact C.ne (Sum.inl i)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [x'] using hf
      · simpa [x'] using C.ne (Sum.inr i)
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ρ', Fin.lastCases_last, map_sub, aeval_X, matrix_linear_eq_of_mvpoly_poly_lem_12]
      simp [x', v]
    · simp only [ρ', Fin.lastCases_castSucc, matrix_linear_eq_of_mvpoly_poly_lem_12]
      exact C.root i
  · rw [diff_det_eq_of_matrix_lem_6, ← map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact C.unit
  · rw [eq_top_iff, ← C.top]
    refine IntermediateField.adjoin.mono ℚ _ _ ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨e i, congrFun hx' i⟩
  · intro i
    rcases i with i | i
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr i.castSucc, by simp [x']⟩
  · exact ⟨Sum.inr (Fin.last C.s), by simp [x', v]⟩
  · intro O hO hC i
    rcases i with i | i
    · exact hC (Sum.inl i)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · have core_arithmetic_eq_lem_7230 : ∀ i, Sum.elim y C.x i ∈ O := by
          rintro (i | i)
          · exact hO _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
          · exact hC i
        have key : ∀ p : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
            aeval (Sum.elim y C.x) p ∈ O := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C z => simp [intCast_mem]
          | add p q hp hq => rw [map_add]; exact add_mem hp hq
          | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (core_arithmetic_eq_lem_7230 i)
        simpa [x', v] using key f
      · simpa [x'] using hC (Sum.inr i)

end Extend

section h_step_hyp_20898

variable {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}

def ArtinGaloisExtendNs (C C' : SchemesCurvesNs632 y n) : Prop :=
  (∀ i, ∃ i', C'.x i' = C.x i) ∧
    ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, C.x i ∈ O) → ∀ i, C'.x i ∈ O

lemma artin_galois_eq_lem_6636 (C : SchemesCurvesNs632 y n) : ArtinGaloisExtendNs C C :=
  ⟨fun i => ⟨i, rfl⟩, fun _ _ h => h⟩

lemma ArtinGaloisExtendNs.trans {C₁ C₂ C₃ : SchemesCurvesNs632 y n} (h₁ : ArtinGaloisExtendNs C₁ C₂)
    (h₂ : ArtinGaloisExtendNs C₂ C₃) : ArtinGaloisExtendNs C₁ C₃ := by
  refine ⟨fun i => ?_, fun O hO h => h₂.2 O hO (h₁.2 O hO h)⟩
  obtain ⟨i', hi'⟩ := h₁.1 i
  obtain ⟨i'', hi''⟩ := h₂.1 i'
  exact ⟨i'', hi''.trans hi'⟩

lemma ArtinGaloisExtendNs.witt_poly_coeff_eq_lem_2 {C C' : SchemesCurvesNs632 y n} (h : ArtinGaloisExtendNs C C')
    (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ) :
    ∃ f' : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C'.s) ℤ,
      aeval (Sum.elim y C'.x) f' = aeval (Sum.elim y C.x) f := by
  choose σ hσ using h.1
  refine ⟨rename (Sum.map id σ) f, ?_⟩
  have : Sum.elim y C'.x ∘ Sum.map id σ = Sum.elim y C.x := by
    funext i
    rcases i with i | i
    · rfl
    · exact hσ i
  rw [aeval_rename, this]

lemma artin_galois_exists_of_mvpoly_poly_lem_24 (C : SchemesCurvesNs632 y n) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ)
    (hf : aeval (Sum.elim y C.x) f ≠ 0) :
    ∃ C' : SchemesCurvesNs632 y n, ArtinGaloisExtendNs C C' ∧ ∃ i', C'.x i' = aeval (Sum.elim y C.x) f := by
  obtain ⟨C', h1, h2, h3⟩ := artin_galois_mem_of_mvpoly_poly_lem_100 C f hf
  exact ⟨C', ⟨h1, h3⟩, h2⟩

lemma artin_galois_exists_lem_698 (C : SchemesCurvesNs632 y n) (ω : K) :
    ∃ C' : SchemesCurvesNs632 y n, ArtinGaloisExtendNs C C' ∧ ∃ i j k, C'.x j * ω = C'.x i - C'.x k := by
  have hω : ω ∈ gen (Sum.elim y C.x) := C.top ▸ IntermediateField.mem_top
  obtain ⟨s, r, hs, hsr⟩ := core_arithmetic_ne_zero_lem_692 (Sum.elim y C.x) hω
  obtain ⟨c, hc, h_le_hyp_2100⟩ : ∃ c : ℤ, (c : K) ≠ 0 ∧ aeval (Sum.elim y C.x) r + c ≠ 0 := by
    by_cases h : aeval (Sum.elim y C.x) r + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => ?_⟩
      have : (2 : K) = 1 := by
        push_cast at h2
        linear_combination h2 - h
      norm_num at this
    · exact ⟨1, by norm_num, by push_cast; exact h⟩
  have hrc : aeval (Sum.elim y C.x) (r + MvPolynomial.C c) ≠ 0 := by simpa using h_le_hyp_2100
  obtain ⟨C₁, h₁, i₁, hi₁⟩ := artin_galois_exists_of_mvpoly_poly_lem_24 C s hs
  obtain ⟨f₂, hf₂⟩ := h₁.witt_poly_coeff_eq_lem_2 (r + MvPolynomial.C c)
  obtain ⟨C₂, h₂, i₂, hi₂⟩ := artin_galois_exists_of_mvpoly_poly_lem_24 C₁ f₂ (by rw [hf₂]; exact hrc)
  obtain ⟨C₃, h₃, i₃, hi₃⟩ := artin_galois_exists_of_mvpoly_poly_lem_24 C₂ (MvPolynomial.C c) (by simpa using hc)
  obtain ⟨j, hj⟩ := (h₂.trans h₃).1 i₁
  obtain ⟨i, hi⟩ := h₃.1 i₂
  refine ⟨C₃, h₁.trans (h₂.trans h₃), i, j, i₃, ?_⟩
  rw [hj, hi, hi₁, hi₂, hi₃, hf₂, hsr]
  simp

lemma artin_galois_exists_lem_526 (C : SchemesCurvesNs632 y n) {T : ℕ} (w : Fin T → K) :
    ∃ C' : SchemesCurvesNs632 y n, ArtinGaloisExtendNs C C' ∧
      ∀ t, ∃ i j k, C'.x j * w t = C'.x i - C'.x k := by
  induction T with
  | zero => exact ⟨C, artin_galois_eq_lem_6636 C, fun t => t.elim0⟩
  | succ T ih =>
    obtain ⟨C₁, h₁, ht₁⟩ := ih (w ∘ Fin.castSucc)
    obtain ⟨C₂, h₂, i, j, k, h_step_hyp_29314⟩ := artin_galois_exists_lem_698 C₁ (w (Fin.last T))
    refine ⟨C₂, h₁.trans h₂, fun t => ?_⟩
    refine Fin.lastCases ⟨i, j, k, h_step_hyp_29314⟩ (fun t => ?_) t
    obtain ⟨i₀, j₀, k₀, h₀⟩ := ht₁ t
    obtain ⟨i', hi'⟩ := h₂.1 i₀
    obtain ⟨j', hj'⟩ := h₂.1 j₀
    obtain ⟨k', hk'⟩ := h₂.1 k₀
    exact ⟨i', j', k', by rw [hi', hj', hk']; exact h₀⟩

end h_step_hyp_20898

end Arithmetic2.V.SchemeSetting.PolynomialRingsNs210
