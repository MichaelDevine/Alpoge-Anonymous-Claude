import Proofs.Matrix.MatrixDetComplex80
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078
open aux_sym_2832.aux_sym_2594 (aux_sym_2926 Ext)
open aux_sym_2832.aux_sym_6390 (aux_sym_4484 aux_sym_10749 matrixLinearMapDef_14 aux_sym_1352 aux_decl_329 AuxNs2290 aux_sym_4033)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem aux_lem_839 : auxDef_2421 := by
  rintro ⟨fr, -, -, ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, -⟩, -, ⟨-, aux_sym_8407, -⟩, -⟩ aux_sym_629 aux_sym_10405 - g₀ g₁ r
  have aux_sym_4960 := fun {g} {T : aux_sym_3628 (g + r)} h => ((aux_sym_9946 g r).1 T h).2.1
  have sg : ∀ T₀ ∈ aux_sym_10858 g₀ r, ∀ T₁ ∈ aux_sym_10858 g₁ r, aux_sym_1749 (aux_sym_358 T₀) (aux_sym_358 T₁) ∈ aux_sym_5808 (g₀ + g₁) := fun T₀ h₀ T₁ h₁ =>
    aux_eq_lem_2875 T₀ T₁ ▸ (((aux_sym_629 g₀ r g₁ r).1 T₀ T₁).1.2 ⟨h₀, h₁⟩).2
  refine ⟨fun T₀ h₀ T₁ h₁ => ?_, fun T hT h => ?_⟩
  · obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := (aux_sym_9946 _ r).2.1 _ (sg T₀ h₀ T₁ h₁)
      (aux_decl_62 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * aux_sym_4028 T₀ + aux_decl_62 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * aux_sym_4028 T₁) _ ((aux_sym_4960 h₀).add (aux_sym_4960 h₁))
    rw [← aux_lem_20248 h₀ h₁] at a1 a2 a3 aux_sym_6438 aux_sym_6135
    have aux_sym_1912 := (congrArg aux_sym_822 a2).trans (aux_eq_lem_14566 (τ₀ := aux_sym_358 T₀) (τ₁ := aux_sym_358 T₁) h₀.2 h₁.2)
    refine ⟨a1, aux_sym_1912, a3, aux_sym_6438, ?_, fun S hS => ?_, fun M o c => ?_, fun β D hβ hD => ?_⟩
    · have r1 : ∀ {m n : Type} (A B : Matrix m n ℝ), aux_sym_267 (A + B) = aux_sym_267 A + aux_sym_267 B := fun A B => by ext; simp [aux_sym_267]
      have r2 : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : AuxNs196 a ℝ), aux_sym_267 (up f A) = up f (aux_sym_267 A) := fun f => aux_eq_lem_6579 ofRealHom
      have aux_sym_1252 : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : aux_sym_2832.aux_sym_8656 a r ℝ), aux_sym_267 (aux_decl_62 ℝ f * A) = aux_decl_62 ℂ f * aux_sym_267 A := fun f A =>
        (Matrix.map_mul (f := ofRealHom)).trans (by rw [eq_of_ring_hom_lem_86]; rfl)
      have aux_sym_8663 : aux_sym_2832.toC (aux_sym_237 (g₀ + g₁) r) = aux_sym_241 1 0 0 0 := (aux_eq_lem_12282 _ _ _ _ (Rat.castHom ℂ).toAddMonoidHom).trans (by simp)
      rw [(aux_sym_3185 _ r _ a1).2.2.1, (aux_sym_3185 _ r _ h₀).2.2.1, (aux_sym_3185 _ r _ h₁).2.2.1, aux_sym_1912, a3, aux_sym_6438, of_matrix_lem_258, aux_lem_19878, aux_eq_lem_14500, aux_eq_lem_14500, aux_sym_8663,
        aux_sym_6390.aux_sym_7463 (m1 := m1), aux_sym_6390.aux_sym_7385 (m1 := m1), aux_sym_6390.aux_lem_32800 (m1 := m1)]
      simp only [r1, r2, aux_sym_1252]
      congr 1
      · simp
      · simp
      · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
      · module
    · obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (aux_sym_9946 _ r).2.1 (aux_sym_358 T₀) h₀.2 (aux_sym_4028 T₀) _ ((aux_sym_4960 h₀).add hS)
      obtain ⟨d1, d2, d3, aux_sym_5663, -⟩ := (aux_sym_9946 _ r).2.1 (aux_sym_358 T₁) h₁.2 (aux_sym_4028 T₁) _ ((aux_sym_4960 h₁).add hS.neg)
      rw [((aux_sym_9946 _ r).1 _ h₀).2.2.2, ((aux_sym_9946 _ r).1 _ h₁).2.2.2, aux_lem_20248 c1 d1, c2, aux_sym_10146, aux_sym_10046, d2, d3, aux_sym_5663, aux_lem_20248 h₀ h₁,
        add_add_add_comm, add_neg_cancel, add_zero]
    · rw [(((aux_sym_8407 _ r).1 _ a1).2.2.2 M _).1, (((aux_sym_8407 _ r).1 _ h₀).2.2.2 M _).1, (((aux_sym_8407 _ r).1 _ h₁).2.2.2 M _).1, a2, aux_sym_6438,
        ← (congrArg _ a3).trans (aux_lem_185 _ _).1, ← (congrArg _ a3).trans (aux_lem_185 _ _).2, eq_of_matrix_lem_60, eq_of_matrix_lem_60, mul_mul_mul_comm,
        ← B.aux_lem_32162, add_mulVec, dotProduct_add, add_div, aux_sym_347, aux_sym_347, aux_sym_347, aux_sym_117, aux_sym_117, aux_sym_117, aux_sym_1749, aux_sym_10405 _ _ (aux_sym_358 T₀) h₀.2 (aux_sym_358 T₁) h₁.2,
        mul_mul_mul_comm (ex _), ← B.aux_lem_32162, B.aux_eq_lem_14182, B.aux_eq_lem_14182, B.aux_eq_lem_14182]
      congr 3
      simp [dotProduct, mulVec, Fin.sum_univ_add, B.aux_sym_173, B.aux_decl_363]
      ring
    · obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((aux_sym_1112 g₁ r).1 ℚ).1 β).1 hβ
      have s1 := aux_mem_lem_1083 (a := g₀) hγ
      obtain ⟨c0, aux_sym_4544, -⟩ := ((fr.hL2 g₁).2.2.2 γ hγ).2 (aux_sym_358 T₁) h₁.2
      have aux_sym_6327 := ((aux_sym_9946 _ r).2.1 (aux_sym_358 T₁) h₁.2 (aux_sym_4028 T₁) _ (aux_sym_4960 h₁)).2.2.2.2 γ hγ b c hc
      rw [((aux_sym_9946 _ r).1 _ h₁).1] at aux_sym_6327
      obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (aux_sym_9946 _ r).2.1 _ c0 (toR γ * aux_sym_4028 T₁ + aux_sym_4062 b) _ ((aux_sym_4960 h₁).add (((hc.map (Rat.cast : ℚ → ℝ)).add
        ((aux_sym_6390.aux_lem_19593 (m1 := m1) (v := aux_sym_4062 b) (v' := toR γ * aux_sym_4028 T₁)).smul (2 : ℝ)⁻¹)).map ofReal))
      refine ⟨aux_sym_175 (aux_sym_1504 g₀ γ) (aux_decl_62 ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) c,
        (((aux_sym_1112 _ r).1 ℚ).1 _).2 ⟨_, s1, _, c, hc, rfl⟩, ?_, ?_⟩
      · obtain ⟨aux_sym_1531, X, x1, aux_sym_9368⟩ := iff_of_matrix_lem_14.1 hD
        obtain ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := (iff_of_matrix_lem_11 x1).1 aux_sym_9368
        have aux_sym_7635 : aux_sym_4484 1 (aux_decl_62 ℚ (Fin.natAdd g₀ : Fin g₁ → _)) := aux_sym_6390.matrix_lem_126.sub' _ _
        have i0 : aux_sym_4484 1 (aux_decl_62 ℚ (Fin.castAdd g₁ : Fin g₀ → _)) := aux_sym_6390.matrix_lem_126.sub' _ _
        have aux_sym_7014 := (((i0.mul aux_sym_6390.matrix_lem_126).mul i0.aux_sym_79).smul D).add ((aux_sym_7635.mul aux_sym_2778).mul aux_sym_7635.aux_sym_79)
        have aux_sym_619 := aux_sym_7635.mul y2
        have aux_sym_2634 := h_step_28263.mul aux_sym_7635.aux_sym_79
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at aux_sym_7014
        rw [Matrix.mul_smul] at aux_sym_619
        rw [Matrix.smul_mul] at aux_sym_2634
        refine iff_of_matrix_lem_14.2 ⟨aux_sym_1531, X + (_ + (_ + _)), x1.trans (Nat.le_add_right _ _), (iff_of_matrix_lem_11 (x1.trans (Nat.le_add_right _ _))).2
          ⟨aux_sym_7014.mono (le_add_left (Nat.le_add_right _ _)), aux_sym_619.mono (le_add_left (le_add_left (Nat.le_add_right _ _))),
            Eq.mp (congrArg (fun A => aux_sym_4484 _ ((D : ℚ) • A)) ?_) (aux_sym_2634.mono (le_add_left (le_add_left (Nat.le_add_left _ _)))),
            Eq.mp (congrArg (fun A => aux_sym_4484 _ ((D : ℚ) • (c - (2 : ℚ)⁻¹ • A))) ?_) (aux_sym_9215.mono (Nat.le_add_right _ _))⟩⟩
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), aux_eq_lem_11360, aux_sym_1504, up, up]
          simp only [Matrix.mul_assoc, (aux_lem_185 _ _).2, Matrix.neg_mul]
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), aux_eq_lem_11360]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc _ᵀ (aux_decl_62 _ _), aux_eq_lem_5963 (Fin.natAdd_injective g₁ g₀), Matrix.one_mul]
      · have t1 : toR (aux_sym_1504 g₀ γ) = up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ) :=
          (Matrix.map_add _ (map_add (Rat.castHom ℝ)) _ _).trans (by
            rw [aux_eq_lem_6579, aux_eq_lem_6579, Matrix.map_one _ (map_zero _) (map_one _)]; rfl)
        have t2 : aux_sym_4062 (aux_decl_62 ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) = aux_decl_62 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * (0 : aux_sym_2832.aux_sym_8656 g₀ r ℝ) + aux_decl_62 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * aux_sym_4062 b :=
          (Matrix.map_mul (f := Rat.castHom ℝ)).trans (by rw [eq_of_ring_hom_lem_86, Matrix.mul_zero, zero_add]; rfl)
        have aux_sym_9222 : IsUnit (toR γ).det := (Rat.castHom ℝ).map_det γ ▸ (SymplecticGroup.symplectic_det hγ).map (Rat.castHom ℝ)
        obtain ⟨d0, aux_sym_6133, -⟩ := ((fr.hL2 _).2.2.2 _ s1).2 _ (sg T₀ h₀ T₁ h₁)
        have d1 := sg T₀ h₀ _ c1
        rw [aux_sym_6135 _ s1 _ c hc, aux_sym_6327]
        erw [aux_lem_20248 h₀ c1, c2, aux_sym_10146, aux_sym_10046]
        rw [c2] at d1
        rw [t1, t2, of_matrix_lem_258, aux_lem_19878, aux_sym_6390.aux_eq_zero_lem_2029, (fr.aux_sym_9303 _).2.1 d0 d1 (by
          rw [aux_sym_6133, aux_eq_lem_14566 (τ₀ := aux_sym_358 T₀) (τ₁ := aux_sym_358 T₁) h₀.2 h₁.2, aux_eq_lem_14566 (τ₀ := aux_sym_358 T₀) h₀.2 c0, aux_sym_4544, t1,
            inv_eq_right_inv (B := up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ)⁻¹) (by
              rw [aux_lem_25796, mul_nonsing_inv _ aux_sym_9222, mul_one, aux_eq_lem_5795]), aux_lem_25796, aux_lem_25796, one_mul, mul_one])]
        congr 1
        · simp only [Matrix.mul_add, Matrix.mul_zero, Matrix.one_mul]; abel
        · rw [zero_add, add_assoc]; rfl
  · have e0 := of_matrix_lem_23 (R := ℝ) (a := g₀) (b := g₁) 0 0 0 0 1 0 0 1
    rw [fromBlocks_zero, fromBlocks_one, aux_lem_32589, zero_add, show aux_sym_1749 (0 : Matrix (Fin g₀) (Fin g₀) ℝ)
      (0 : Matrix (Fin g₁) (Fin g₁) ℝ) = 0 by simp [aux_sym_1749]] at e0
    rw [← e0, aux_sym_822, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h
    have u : IsUnit ((aux_sym_358 T).map im).det := hT.2.2.det_pos.ne'.isUnit
    have aux_sym_5336 : (aux_sym_358 T).map im * aux_sym_1749 0 1 = aux_sym_1749 0 1 * (aux_sym_358 T).map im := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * aux_sym_1749 0 1) u, mul_assoc _ (aux_sym_1749 0 1), ← h.2.2.1, mul_nonsing_inv_cancel_left _ _ u]
    have aux_sym_5555 : (aux_sym_358 T).map re * aux_sym_1749 0 1 = aux_sym_1749 0 1 * (aux_sym_358 T).map re := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * aux_sym_1749 0 1) u, mul_assoc _ (aux_sym_1749 0 1), ← h.2.2.1, ← mul_assoc, h.1, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ u]
    have aux_sym_3657 : ∀ x y, aux_sym_358 T (Fin.castAdd g₁ x) (Fin.natAdd g₀ y) = 0 := fun x y => Complex.ext
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, aux_sym_1749, Matrix.one_apply] using congrFun₂ aux_sym_5555 (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, aux_sym_1749, Matrix.one_apply] using congrFun₂ aux_sym_5336 (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
    have aux_sym_9236 : ∀ x y, aux_sym_358 T (Fin.natAdd g₀ y) (Fin.castAdd g₁ x) = 0 := fun x y => (hT.2.1.apply _ _).trans (aux_sym_3657 x y)
    obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (aux_sym_9946 _ r).2.1 ((aux_sym_358 T).submatrix (Fin.castAdd g₁) (Fin.castAdd g₁))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.castAdd_injective _ _)⟩ ((aux_decl_62 ℝ (Fin.castAdd g₁ : Fin g₀ → _))ᵀ * aux_sym_4028 T) _ (aux_sym_4960 hT)
    obtain ⟨d1, d2, d3, aux_sym_5663, -⟩ := (aux_sym_9946 _ r).2.1 ((aux_sym_358 T).submatrix (Fin.natAdd g₀) (Fin.natAdd g₀))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.natAdd_injective _ _)⟩ ((aux_decl_62 ℝ (Fin.natAdd g₀ : Fin g₁ → _))ᵀ * aux_sym_4028 T) 0 isSymm_zero
    refine ⟨_, c1, _, d1, ?_⟩
    rw [aux_lem_20248 c1 d1, c2, aux_sym_10146, aux_sym_10046, d2, d3, aux_sym_5663, ← split, add_zero, show aux_sym_1749 _ _ = aux_sym_358 T from
      eq_of_matrix_lem_806 (by rintro (x | x) (y | y) <;> simp [aux_sym_1749, aux_sym_3657, aux_sym_9236]), ((aux_sym_9946 _ r).1 _ hT).1]

end aux_sym_2832.aux_sym_6662
