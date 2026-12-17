import Proofs.Matrix.MatrixTraceSubmodule5

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

open Kronecker

section
variable {R : Type} [CommRing R]

theorem aux_lem_29827 (a b : aux_decl_822 g R) (Y : AuxNs196 g R) : aux_sym_387 (a * b) Y = aux_sym_387 a (aux_sym_387 b Y) := by
  ext i j
  simp only [aux_sym_387, of_apply, mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem aux_eq_lem_597 (P Q Y : AuxNs196 g R) : aux_sym_387 (P ⊗ₖ Q) Y = P * Y * Qᵀ := by
  ext i j
  simp only [aux_sym_387, of_apply, mul_apply, kroneckerMap_apply, transpose_apply, Finset.sum_mul,
    Fintype.sum_prod_type, mul_right_comm _ (Q _ _)]
  exact Finset.sum_comm

theorem aux_eq_lem_10370 (v : aux_decl_822 g R) (p q : aux_sym_6975 g × aux_sym_6975 g) : aux_sym_387 v (single q.1 q.2 1) p.1 p.2 = v p q := by
  simp only [aux_sym_387, of_apply]
  rw [Finset.sum_eq_single q (fun r _ h => by
    rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]) (by simp),
    single_apply_same, mul_one]

theorem eq_of_trace_lem {a b : aux_decl_822 g R} (h : ∀ Y Z : AuxNs196 g R, (Yᵀ * aux_sym_387 a Z).trace = (Zᵀ * aux_sym_387 b Y).trace) :
    a = bᵀ := Matrix.ext fun p q => by
  have := h (single p.1 p.2 1) (single q.1 q.2 1)
  rwa [transpose_single, transpose_single, trace_single_mul, trace_single_mul, one_smul, one_smul,
    aux_eq_lem_10370, aux_eq_lem_10370] at this

end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem aux_eq_lem_13430 (A B : Matrix κ κ ℤ) : matrixDef_73 (A * B) = matrixDef_73 A * matrixDef_73 B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem aux_decl_110 {P : Matrix κ κ ℝ} (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  rw [← trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2
    (show toLin' P ∘ₗ toLin' P = toLin' P by rw [← toLin'_mul, h])).trace]
  exact_mod_cast (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le

theorem matrix_trace_le_lem (s1 : AuxNs238) (aux_sym_4813 : aux_sym_7618) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), aux_sym_7418 c Q χ → 0 < ν → (matrixDef_73 A)ᵀ * Q = ε • (Q * matrixDef_73 A) →
    ε * (matrixDef_73 A * matrixDef_73 A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := aux_sym_4813 κ c hc
  obtain ⟨_, -, H'⟩ := s1 κ c hc
  refine ⟨C, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem aux_sym_352 (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (aux_sym_4813 : aux_sym_7618) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), aux_sym_7418 c Q χ → aux_sym_7418 c Q' χ' → 0 < ν → Q * matrixDef_73 B' = (Q' * matrixDef_73 B)ᵀ →
    2 * (matrixDef_73 B' * matrixDef_73 B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := matrix_trace_le_lem (κ := κ ⊕ κ) s1 aux_sym_4813 hc
  refine ⟨C, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : matrixDef_73 (fromBlocks 0 B' B 0) = fromBlocks 0 (matrixDef_73 B') (matrixDef_73 B) 0 := by
    simp [matrixDef_73, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((aux_sym_7098 κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (matrixDef_73 B), two_mul] using h2

end

theorem wt (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (aux_sym_9858 : aux_sym_448) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧ ∀ τ : aux_sym_3628 g,
    AuxNs143 c τ → ∃ χ, aux_sym_7418 c' (aux_sym_9137 τ ⊗ₖ (aux_sym_9137 τ)⁻¹) χ := by
  obtain ⟨a, ha, H⟩ := aux_sym_9858 g c hc
  obtain ⟨b, hb, H'⟩ := s1 (aux_sym_6975 g) a ha
  have := lt_min ha hb
  exact ⟨_, pow_pos this 2, fun τ h => ⟨_, ((aux_sym_7098 _ _ _ _ _ this ((aux_sym_7098 _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((aux_sym_7098 _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem aux_eq_lem_446 (γ : aux_sym_5458 g) : matrixDef_73 γ⁻¹.1 * matrixDef_73 γ.1 = 1 := by
  rw [← aux_eq_lem_13430, aux_lem_84]
  exact Matrix.map_one _ (by simp) (by simp)

theorem aux_eq_lem_16387 (h2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    aux_sym_822 (aux_sym_47 γ.1 τ) = matrixDef_73 γ.1 * aux_sym_822 τ * matrixDef_73 γ⁻¹.1 := by
  rw [(h2 g).1, (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.1, aux_eq_lem_6066, inv_eq_left_inv (aux_eq_lem_446 γ)]

theorem aux_lem_25237 (γ : aux_sym_5458 g) {W : AuxNs196 g ℝ} (h : aux_sym_2941 W) : aux_sym_2941 (matrixDef_73 γ.1 * W * matrixDef_73 γ⁻¹.1) := by
  have k : ∀ γ : aux_sym_5458 g, (matrixDef_73 γ.1)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * matrixDef_73 γ⁻¹.1 := fun γ => by
    have : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * γ⁻¹.1 := by
      rw [SymplecticGroup.coe_inv]
      simp [← mul_assoc, J_squared]
    have := congrArg matrixDef_73 this
    rwa [aux_eq_lem_13430, aux_eq_lem_13430, ← aux_eq_lem_6066 (J _ _), aux_sym_9508, aux_eq_lem_7760] at this
  have aux_sym_5336 := k γ⁻¹
  rw [inv_inv] at aux_sym_5336
  rw [aux_sym_2941] at h ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) (matrixDef_73 γ⁻¹.1)ᵀ * (h * matrixDef_73 γ⁻¹.1 + Wᵀ * k γ) -
    aux_sym_5336 * (W * matrixDef_73 γ⁻¹.1)

theorem aux_decl_76 (h1 : AuxNs382) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {W : AuxNs196 g ℝ} (hW : aux_sym_2941 W) (Y : AuxNs196 g ℝ) :
    (Yᵀ * (aux_sym_9137 τ * W * (aux_sym_9137 τ)⁻¹ᵀ)).trace = (aux_sym_822 τ * W * aux_sym_822 τ * Y).trace := by
  obtain ⟨aux_sym_7167, aux_sym_4350, -⟩ := (h1 g).1 τ h
  have w := J_squared (Fin g) ℝ
  have w' : ∀ x : AuxNs196 g ℝ, x * J (Fin g) ℝ * J (Fin g) ℝ = -x := fun x => by
    rw [mul_assoc, w, mul_neg_one]
  have k : ∀ A : AuxNs196 g ℝ, aux_sym_2941 A → Aᵀ = J (Fin g) ℝ * A * J (Fin g) ℝ := fun A (h : _ = _) => by
    linear_combination (norm := noncomm_ring) Aᵀ * w - h * J (Fin g) ℝ
  rw [← trace_transpose (_ * Y), transpose_mul, inv_eq_right_inv (B := -(aux_sym_822 τ * J (Fin g) ℝ)) (by
    rw [aux_sym_9137]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * aux_sym_7167 * J (Fin g) ℝ - w), aux_sym_9137]
  simp only [transpose_mul, transpose_neg, J_transpose, k _ aux_sym_4350, k _ hW, ← mul_assoc, mul_neg, neg_mul,
    neg_neg, w, w', one_mul]

theorem aux_lem_7011 (h1 : AuxNs382) (h2 : AuxNs459) (h_step_14148 : aux_sym_6390) (h5 : aux_sym_3740) (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (aux_sym_9858 : aux_sym_448) (aux_sym_4813 : aux_sym_7618)
    (h_step_25632 : AuxNs6806) : auxDef_8364 := fun g c hc => by
  obtain ⟨c', hc', w⟩ := wt (g := g) s1 aux_sym_7098 aux_sym_9858 hc
  obtain ⟨C, H⟩ := aux_sym_352 (κ := aux_sym_6975 g × aux_sym_6975 g) s1 aux_sym_7098 aux_sym_4813 hc'
  refine ⟨C * (2 * (Fintype.card (aux_sym_6975 g × aux_sym_6975 g) + 1)),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  obtain ⟨χ, aux_sym_3055⟩ := w τ r
  obtain ⟨χ', aux_sym_2416⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, -⟩ : (∀ Y, aux_sym_387 (matrixDef_73 v) Y ∈ aux_sym_4713 𝔷) ∧ (∀ Y ∈ aux_sym_4713 𝔷, aux_sym_387 (matrixDef_73 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (aux_sym_387 (matrixDef_73 v) Y * Z).trace = (Y * aux_sym_387 (matrixDef_73 v) Z).trace) ∧ _ := q D v p
  have aux_sym_1531 : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have aux_sym_6806 : ∀ P Q : AuxNs196 g ℤ, matrixDef_73 (P ⊗ₖ Qᵀ) = matrixDef_73 P ⊗ₖ (matrixDef_73 Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have aux_sym_7635 := aux_eq_lem_446 γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (aux_sym_6975 g × aux_sym_6975 g) + 1) * D ^ 2) aux_sym_3055 aux_sym_2416 (by positivity) (eq_of_trace_lem fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← aux_eq_lem_10370 (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), aux_lem_29827, aux_eq_lem_597, transpose_transpose, ← mul_assoc C] at this
  · simp only [aux_eq_lem_13430, aux_sym_6806, aux_lem_29827, aux_eq_lem_597, transpose_transpose]
    rw [aux_decl_76 h1 r.1 (aux_lem_26271 hz.2.1 (aux_sym_1323 _)), aux_decl_76 h1 r'.1 (aux_lem_25237 γ (aux_lem_26271 hz.2.1 (aux_sym_1323 _))), aux_eq_lem_16387 h2 γ hw.1]
    have k : ∀ W ∈ aux_sym_4713 𝔷, (aux_sym_822 τ' - aux_sym_822 τ) * W = W * (aux_sym_822 τ' - aux_sym_822 τ) := fun W hW => aux_lem_21089 (fun B hB =>
      (aux_lem_21089 (fun A hA => by rw [← aux_eq_lem_4133, ← aux_eq_lem_4133, hc A hA B hB]) hw.2).symm) hW
    have aux_sym_5336 : ∀ W ∈ aux_sym_4713 𝔷, aux_sym_822 τ' * W * aux_sym_822 τ' = aux_sym_822 τ * W * aux_sym_822 τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - aux_sym_822 τ' * k W hW +
        k W hW * aux_sym_822 τ' - k _ (aux_mem_lem_1057 hz hW)
    have aux_sym_5555 : ∀ Y Z, D * (aux_sym_822 τ * aux_sym_387 (matrixDef_73 v) Y * aux_sym_822 τ * Z).trace =
        (aux_sym_822 τ * aux_sym_387 (matrixDef_73 v) Y * (aux_sym_822 τ * aux_sym_387 (matrixDef_73 v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← aux_sym_4257, aux_sym_1492 _ (q0 _ (aux_sym_1323 Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ aux_sym_1531.ne' ?_
    rw [aux_sym_5555, trace_mul_comm, ← aux_sym_5555, ← aux_sym_5336 _ (aux_sym_1323 Y), ← mul_assoc _ _ (matrixDef_73 γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * matrixDef_73 γ⁻¹.1 * matrixDef_73 γ.1 = x from fun x => by
      rw [mul_assoc, aux_sym_7635, mul_one]]
  · have e : matrixDef_73 v * matrixDef_73 v = (D : ℝ) • matrixDef_73 v := Matrix.ext fun p q => by
      rw [← aux_eq_lem_10370 (matrixDef_73 v * matrixDef_73 v), aux_lem_29827, aux_sym_1492 _ (aux_sym_1323 _), Matrix.smul_apply, aux_eq_lem_10370, Matrix.smul_apply]
    have := aux_decl_110 (P := (D : ℝ)⁻¹ • matrixDef_73 v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ aux_sym_1531.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ aux_sym_1531] at this
    rw [aux_eq_lem_13430, aux_eq_lem_13430, aux_sym_6806, aux_sym_6806, mul_assoc (matrixDef_73 v), ← mul_assoc _ _ (matrixDef_73 v), ← mul_kronecker_mul,
      ← transpose_mul, aux_sym_7635, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this aux_sym_1531.le]

end aux_sym_9078.aux_sym_7320.T
