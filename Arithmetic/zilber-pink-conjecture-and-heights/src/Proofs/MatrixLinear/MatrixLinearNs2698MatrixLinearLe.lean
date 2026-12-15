import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGaloisNs1188
set_option autoImplicit false

namespace OptimalSubvarieties.MatrixLinearNs2698
open Matrix Module Submodule

section
variable {F : Type} [Field F]

theorem matrix_linear_le_of_finrank_lin_indep_lem {ι : Type} {ρ : ℕ} (v : ι → Fin ρ → F) (S : Set ι) (m : ℕ) (P : Fin m → ι)
    (hP : LinearIndependent F (v ∘ P)) :
    ∀ k : ℕ, m + k ≤ finrank F (span F (Set.range (v ∘ P) ∪ v '' S)) →
      ∃ I : Fin (m + k) → ι, LinearIndependent F (v ∘ I) ∧ (∀ j : Fin m, I (Fin.castAdd k j) = P j) ∧
        ∀ j : Fin (m + k), m ≤ (j : ℕ) → I j ∈ S := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨P, hP, fun j => rfl, fun j hj => absurd j.2 (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨I, hI, hIP, hIS⟩ := ih (by omega)
    have hex : ∃ i ∈ S, v i ∉ span F (Set.range (v ∘ I)) := by
      by_contra hno
      push_neg at hno
      have hle : span F (Set.range (v ∘ P) ∪ v '' S) ≤ span F (Set.range (v ∘ I)) := by
        rw [Submodule.span_le]
        rintro _ (⟨j, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact subset_span ⟨Fin.castAdd k j, by simp [hIP]⟩
        · exact hno i hi
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hI, Fintype.card_fin] at h1
      omega
    obtain ⟨i, hiS, hi⟩ := hex
    refine ⟨Fin.snoc I i, ?_, ?_, ?_⟩
    · rw [Fin.comp_snoc]
      exact linearIndependent_fin_snoc.mpr ⟨hI, hi⟩
    · intro j
      have : (Fin.castAdd (k + 1) j : Fin (m + k + 1)) = Fin.castSucc (Fin.castAdd k j) := Fin.ext rfl
      rw [this, Fin.snoc_castSucc, hIP]
    · show ∀ j : Fin (m + k + 1), m ≤ (j : ℕ) → Fin.snoc (α := fun _ => ι) I i j ∈ S
      intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [Fin.snoc_last]
        exact hiS
      · intro hj'
        simp only [Fin.snoc_castSucc]
        exact hIS j' (by simpa using hj')

theorem det_eq_of_matrix_lem_208 {ρ : ℕ} (M : Matrix (Fin ρ) (Fin ρ) F) (hM : M.det ≠ 0) (w : Fin ρ → F) (j : Fin ρ) :
    (w ᵥ* M⁻¹) j = (M.updateRow j w).det / M.det := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hw : w = ∑ i, (w ᵥ* M⁻¹) i • M i := by
    rw [← vecMul_eq_sum, vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  have h := det_updateRow_sum M j (w ᵥ* M⁻¹)
  rw [← hw] at h
  rw [h, smul_eq_mul, mul_div_assoc, div_self hM, mul_one]

end

theorem finrank_eq_lem_110 : OptimalSubvarieties.MatrixLinearNs1842.MatrixDetStruct24 := by
  intro F _ k₀ ρ a α β _ _ Ω l h_step_hyp_61992 core_arithmetic_eq_lem_7230 hρ log_height_finrank_le_lem_62
  classical
  have h_le_hyp_11972 : finrank F (span F (Set.range Ω)) = a := by
    have h := rank_eq_finrank_span_row (Matrix.of Ω)
    rw [h_step_hyp_61992] at h
    exact h.symm
  have h_finrank_hyp_54 : finrank F (span F (Set.range (Sum.elim Ω l))) = ρ := by
    have h := rank_eq_finrank_span_row (Matrix.of (Sum.elim Ω l))
    rw [core_arithmetic_eq_lem_7230] at h
    exact h.symm
  have h_step_hyp_53030 : a ≤ ρ := by
    rw [← h_step_hyp_61992]
    exact (Matrix.rank_le_card_width (Matrix.of Ω)).trans_eq (Fintype.card_fin ρ)
  obtain ⟨I₁, hI₁, -, h_step_hyp_41534⟩ := matrix_linear_le_of_finrank_lin_indep_lem (Sum.elim Ω l) (Set.range Sum.inl) 0
    (Fin.elim0 : Fin 0 → α ⊕ β) linearIndependent_empty_type a (by
      have h : Set.range (Sum.elim Ω l ∘ (Fin.elim0 : Fin 0 → α ⊕ β)) ∪ Sum.elim Ω l '' Set.range Sum.inl
          = Set.range Ω := by
        rw [Set.range_eq_empty, Set.empty_union, ← Set.range_comp, Sum.elim_comp_inl]
      rw [h, h_le_hyp_11972]
      omega)
  have h_submodule_mem_hyp_14 : span F (Set.range (Sum.elim Ω l ∘ I₁)) = span F (Set.range Ω) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨b, hb⟩ := h_step_hyp_41534 j (Nat.zero_le _)
      exact subset_span ⟨b, by simp [← hb]⟩
    · rw [finrank_span_eq_card hI₁, Fintype.card_fin, h_le_hyp_11972]
      omega
  obtain ⟨I₂, hI₂, h_step_hyp_11868, h_step_hyp_17162⟩ := matrix_linear_le_of_finrank_lin_indep_lem (Sum.elim Ω l) (Set.range Sum.inr) (0 + a) I₁ hI₁ (ρ - a) (by
      have hle : span F (Set.range (Sum.elim Ω l)) ≤
          span F (Set.range (Sum.elim Ω l ∘ I₁) ∪ Sum.elim Ω l '' Set.range Sum.inr) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        cases x with
        | inl b =>
          have hb : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
            rw [h_submodule_mem_hyp_14]
            exact subset_span ⟨b, rfl⟩
          exact span_mono Set.subset_union_left hb
        | inr b => exact subset_span (Or.inr ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩)
      have h := Submodule.finrank_mono hle
      rw [h_finrank_hyp_54] at h
      omega)
  have hc : ρ = 0 + a + (ρ - a) := by omega
  obtain ⟨I, hI⟩ : ∃ I : Fin ρ → α ⊕ β, ∀ j, I j = I₂ (Fin.cast hc j) := ⟨fun j => I₂ (Fin.cast hc j), fun _ => rfl⟩
  have hcc : ∀ x : Fin (0 + a + (ρ - a)), Fin.cast hc (Fin.cast hc.symm x) = x := fun x => Fin.ext rfl
  have hpat : ∀ j : Fin ρ, ((I j).isLeft = true ↔ (j : ℕ) < a) := by
    intro j
    by_cases hj : (j : ℕ) < a
    · have h : Fin.cast hc j = Fin.castAdd (ρ - a) (⟨j, by omega⟩ : Fin (0 + a)) := Fin.ext rfl
      obtain ⟨b, hb⟩ := h_step_hyp_41534 ⟨j, by omega⟩ (Nat.zero_le _)
      rw [hI, h, h_step_hyp_11868, ← hb]
      simp [hj]
    · obtain ⟨b, hb⟩ := h_step_hyp_17162 (Fin.cast hc j) (by simp; omega)
      rw [hI, ← hb]
      simp [hj]
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : Matrix (Fin ρ) (Fin ρ) F, M = Matrix.of fun j => Sum.elim Ω l (I j) := ⟨_, rfl⟩
  have artin_galois_le_lem_3434 : ∀ j, M j = Sum.elim Ω l (I j) := by
    intro j
    rw [h_step_hyp_22732]
    rfl
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := by
    have hind : LinearIndependent F (fun j => M j) := by
      have h : (fun j => M j) = (Sum.elim Ω l ∘ I₂) ∘ Fin.cast hc := by
        funext j
        simp [artin_galois_le_lem_3434, hI]
      rw [h]
      exact hI₂.comp _ (fun x y hxy => by simpa using hxy)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit).mp hind)).ne_zero
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6
  rcases Nat.lt_or_ge a ρ with hlt | IsSumExistsPred28
  · left
    let a₀ : Fin ρ := ⟨a, hlt⟩
    have h_step_hyp_480 : M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = Pi.single a₀ 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    refine ⟨M⁻¹ *ᵥ Pi.single a₀ 1, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, mulVec_zero] at h_step_hyp_480
      have h := congrFun h_step_hyp_480 a₀
      simp at h
    · intro b
      have hmem : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
        rw [h_submodule_mem_hyp_14]
        exact subset_span ⟨b, rfl⟩
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        have hj : (Sum.elim Ω l ∘ I₁) j = M (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) := by
          rw [artin_galois_le_lem_3434, hI, hcc, h_step_hyp_11868]
          rfl
        rw [hj]
        show (M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1)) (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) = 0
        rw [h_step_hyp_480]
        apply Pi.single_eq_of_ne
        intro h
        have h' := congrArg Fin.val h
        simp [a₀] at h'
        have := j.2
        omega
      · simp
      · intro x y _ _ hx hy
        rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx
        rw [smul_dotProduct, hx, smul_zero]
    · intro b
      rw [dotProduct_mulVec, dotProduct_single, mul_one, det_eq_of_matrix_lem_208 M diff_det_eq_of_matrix_lem_6]
      have mvpoly_poly_ideal_exists_lem_42 : M.updateRow a₀ (l b) = Matrix.of fun j => Sum.elim Ω l (Function.update I a₀ (Sum.inr b) j) := by
        ext j c
        by_cases h : j = a₀
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, artin_galois_le_lem_3434]
      rw [mvpoly_poly_ideal_exists_lem_42, h_step_hyp_22732]
      apply log_height_finrank_le_lem_62
      intro j
      refine ⟨?_, hpat j⟩
      by_cases h : j = a₀
      · subst h
        simp [a₀]
      · rw [Function.update_of_ne h]
        exact hpat j
  · right
    have hL : ∀ j, ∃ b, I j = Sum.inl b := by
      intro j
      have h := (hpat j).mpr (by omega)
      rcases h_step_hyp_16554 : I j with b | b
      · exact ⟨b, rfl⟩
      · rw [h_step_hyp_16554] at h
        simp at h
    choose I' hI' using hL
    have hM' : Matrix.of (fun j => Ω (I' j)) = M := by
      ext j c
      rw [artin_galois_le_lem_3434, hI']
      rfl
    refine ⟨M⁻¹, I', ?_, ?_⟩
    · rw [hM']
      exact mul_nonsing_inv _ hu
    · intro b j
      show (Ω b ᵥ* M⁻¹) j ∈ k₀
      rw [det_eq_of_matrix_lem_208 M diff_det_eq_of_matrix_lem_6]
      have mvpoly_poly_ideal_exists_lem_42 : M.updateRow j (Ω b) = Matrix.of fun j' => Sum.elim Ω l (Function.update I j (Sum.inl b) j') := by
        ext j' c
        by_cases h : j' = j
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, artin_galois_le_lem_3434]
      rw [mvpoly_poly_ideal_exists_lem_42, h_step_hyp_22732]
      apply log_height_finrank_le_lem_62
      intro j'
      refine ⟨?_, hpat j'⟩
      have : (j' : ℕ) < a := by have := j'.2; omega
      simp only [this, iff_true]
      by_cases h : j' = j
      · subst h
        simp
      · rw [Function.update_of_ne h]
        exact (hpat j').mpr this

end OptimalSubvarieties.MatrixLinearNs2698
