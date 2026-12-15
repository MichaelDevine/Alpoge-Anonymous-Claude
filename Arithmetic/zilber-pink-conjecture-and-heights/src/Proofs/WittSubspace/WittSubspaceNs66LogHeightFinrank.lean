import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceStruct86

namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial NumberField AbcStatement Height Arithmetic2.V.EffectiveForm Arithmetic2.One
open Fintype (card)

namespace WittSubspaceNs790

theorem log_height_finrank_le_lem_44 (q : ℚ) : ht q = logHeight₁ q := by
  simp [ht, Module.finrank_self]

theorem core_arithmetic_le_lem_5170 (h n : ℕ) : n ≤ tower h n := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

theorem matrix_supp_tot_deg_le_lem {σ F : Type} [CommRing F] {t : σ → F} {s : σ} (hs : t s = 0) : Exceptional 1 t := by
  refine ⟨X s, X_ne_zero s, ⟨(totalDegree_X s).le, ?_⟩, by simpa using hs⟩
  simp [support_X]

theorem witt_subspace_prop_of_matrix_lem_32 {σ ι : Type} [Fintype σ] [DecidableEq σ] {x : ι → ℚ} {V : Matrix σ ι ℚ} {G G' : ℝ}
    (h : IsInfPlaceFinPlaceFinrankExistsPred4 x V G) (hG : G' ≤ G) : IsInfPlaceFinPlaceFinrankExistsPred4 x V G' := by
  obtain ⟨S, o, o', h1, h2, h3⟩ := h
  exact ⟨S, o, o', h1, hG.trans h2, h3⟩

theorem witt_subspace_le_lem_58 (g : ℕ) :
    (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20) ≤ 2 ^ (48 * (g + 1)) := by
  have hP : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have h_le_hyp_8176 : (g + 1) ^ 4 ≤ (2 ^ (g + 1)) ^ 4 := Nat.pow_le_pow_left hP.le 4
  have hg : 2 ^ g ≤ 2 ^ (g + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ g)
  have h_step_hyp_23492 : 2 ^ (g + 1) ≤ (2 ^ (g + 1)) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h_norm_lt_hyp_22 : 2 ^ 16 ≤ (2 ^ (g + 1)) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  rw [mul_comm 48, pow_mul]
  generalize 2 ^ (g + 1) = P at *
  generalize hQ : P ^ 4 = Q at *
  have hP1 : 1 ≤ P := by omega
  calc (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20)
      ≤ P * (40000 * Q + P + 30 * P) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ P * (P ^ 16 * Q) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = P ^ 21 := by rw [← hQ]; ring
    _ ≤ P ^ 48 := Nat.pow_le_pow_right hP1 (by norm_num)

theorem witt_subspace_le_lem_484 (g : ℕ) :
    100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1) ≤ 20000 * (g + 1) ^ 4 := by
  have h1 : (g + 1 + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 :=
    calc (g + 1 + 1) ^ 2 ≤ (2 * (g + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (g + 1) ^ 2 := by ring
  calc 100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1)
      ≤ 100 * (g + 1) * (4 * (g + 1) ^ 2) * (50 * (g + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
    _ = 20000 * (g + 1) ^ 4 := by ring

theorem witt_subspace_le_lem_226 (h_eq_hyp_746 : IsCoreArithmeticLePred296) (a g : ℕ) (hga : g ≤ a) :
    (g + 1) ^ g * (coreArithmeticDef_1626 a)^[9] ((coreArithmeticDef_1626 a)^[9] (2 ^ 2 ^ g)) ≤ ((coreArithmeticDef_1626 a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) ∧
      4 ≤ ((coreArithmeticDef_1626 a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) := by
  obtain ⟨hF, -, hG⟩ := h_eq_hyp_746 a
  obtain ⟨hmono, deriv_coeff_nat_deg_le_lem_6, mvpoly_poly_tot_deg_le_lem_206, -⟩ := hG _ hF
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  have hg0 : 2 ^ g ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos hg2.le
  have h_le_hyp_11598 : 2 ≤ 2 ^ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  have hx : (g + 1) ^ g ≤ (coreArithmeticDef_1626 a)^[1] (2 ^ 2 ^ g) :=
    deriv_coeff_nat_deg_le_lem_6 0 _ _ _ (by simp only [Function.iterate_zero, id]; linarith) (by nlinarith)
  have h_le_hyp_6556 : (g + 1) ^ g ≤ (coreArithmeticDef_1626 a)^[18] (2 ^ 2 ^ g) := hx.trans (hmono 1 18 _ _ (by norm_num) le_rfl)
  have hxy : 1000 * ((g + 1) ^ g + (coreArithmeticDef_1626 a)^[18] (2 ^ 2 ^ g) + (g + 1) ^ g * (coreArithmeticDef_1626 a)^[18] (2 ^ 2 ^ g) + 1) ≤
      (coreArithmeticDef_1626 a)^[19] (2 ^ 2 ^ g) := (mvpoly_poly_tot_deg_le_lem_206 18 _ _ _ h_le_hyp_6556 le_rfl).1
  have hN : 19 ≤ 9 ^ 9 * (3 * (g + 1) + 3) :=
    le_trans (by norm_num : 19 ≤ 9 ^ 9) (Nat.le_mul_of_pos_right _ (by omega))
  have hlast := hmono 19 _ _ (2 * 2 ^ 2 ^ g) hN (Nat.le_mul_of_pos_left _ two_pos)
  have h4 := hmono 0 (9 ^ 9 * (3 * (g + 1) + 3)) (2 * 2 ^ 2 ^ g) (2 * 2 ^ 2 ^ g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at h4
  refine ⟨?_, le_trans (by linarith) h4⟩
  have h_le_hyp_14388 : (g + 1) ^ g * (coreArithmeticDef_1626 a)^[18] (2 ^ 2 ^ g) ≤ (coreArithmeticDef_1626 a)^[19] (2 ^ 2 ^ g) := by
    refine le_trans ?_ hxy
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by norm_num))
    exact Nat.le_succ_of_le (Nat.le_add_left _ _)
  exact h_le_hyp_14388.trans hlast

theorem witt_subspace_le_lem_1204 {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (IsConvexMeasureExistsPred82 : 4 ≤ Z) :
    c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have hW : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  have norm_le_lem_26 : c ≤ 2 ^ Z := hc.trans Nat.lt_two_pow_self.le
  have h1 : 1 + 2 ^ Z ^ (2 * (g + 1) + 2) ≤ 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := by
    rw [pow_succ (2 : ℕ) (Z ^ (2 * (g + 1) + 2))]
    have := Nat.one_le_two_pow (n := Z ^ (2 * (g + 1) + 2))
    linarith
  have he : Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z := by
    rw [show 2 * g + 5 = (2 * (g + 1) + 2) + 1 by ring, pow_succ]
  calc c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z * 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := Nat.mul_le_mul norm_le_lem_26 h1
    _ = 2 ^ (Z + (Z ^ (2 * (g + 1) + 2) + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ Z ^ (2 * g + 5) := Nat.pow_le_pow_right two_pos (by rw [he]; nlinarith)

end WittSubspaceNs790

open WittSubspaceNs790 in
theorem witt_subspace_le_lem_1260 : WittSubspaceNs790 := by
  intro h_eq_hyp_746 h_step_hyp_6654 h_step_hyp_23118 h_step_hyp_43010 h_step_hyp_60552 h_step_hyp_834 h_step_hyp_52294 h_step_hyp_15054 g σ ν _ _ _ _ ρ hcard hρ x v hx
  beta_reduce
  have hE : 2 ^ (((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      tower 3 (10 ^ 15 * (g + 1) ^ 5) := h_step_hyp_52294 g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨h_eq_hyp_2230, h_step_hyp_1252⟩ := witt_subspace_le_lem_226 h_eq_hyp_746 _ g hga
  generalize IsConvexMeasureExistsPred82 : ((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE h_eq_hyp_2230 h_step_hyp_1252
  have h_le_hyp_1616 : 10 ^ 15 * (g + 1) ^ 5 ≤ tower 3 (10 ^ 15 * (g + 1) ^ 5) := core_arithmetic_le_lem_5170 _ _
  have hcs : card σ + card ν ≤ g := by rw [Fintype.card_sum] at hcard; exact hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  by_cases h0 : ∃ s, x (.inl s) = 0
  · left
    obtain ⟨s, hs⟩ := h0
    refine abelian_heights_prop_lem_178 (matrix_supp_tot_deg_le_lem (t := x ∘ .inl) (s := s) hs) ?_
    have : 1 ≤ (g + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    omega
  push Not at h0
  have h_ne_zero_hyp_280 : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  by_cases h_eq_hyp_6070 : ((2 ^ Z ^ (2 * (g + 1) + 2) : ℕ) : ℝ) ≤ ∑ l, logHeight₁ (x l)
  · by_cases core_arithmetic_eq_lem_7230 : ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_4 x v (a w) ≠ 0) → (∀ w, matrixDetDef_4 x v (b w) ≠ 0) →
        infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ)
    · exact Or.inr core_arithmetic_eq_lem_7230
    left
    push Not at core_arithmetic_eq_lem_7230
    obtain ⟨a, b, ha, hb, hlt⟩ := core_arithmetic_eq_lem_7230
    obtain ⟨ρ', x', v', f, h_le_hyp_10960, h_eq_hyp_8550, h_log_height_le_hyp_4, hxl, hH, hf⟩ := h_step_hyp_834 (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
    have h_eq_hyp_4060 := h_step_hyp_60552 σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
    have det_eq_lem_132 : ((card σ ^ 2 : ℕ) : ℝ) ≤ (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have h1 : card σ ^ 2 ≤ (g + 1) ^ 5 :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      exact_mod_cast h1.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans h_le_hyp_1616)
    have h_eq_hyp_1620 : (∑ l, logHeight₁ (x' l)) / ((g + 1 : ℕ) : ℝ) ≤
        infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b - (card σ : ℝ) ^ 2 := by
      rw [hH]
      have : (∑ l, logHeight₁ (x l)) / ((g + 1 : ℕ) : ℝ) = (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) := by
        push_cast; ring
      push_cast at det_eq_lem_132
      linarith
    have hV := h_step_hyp_15054 (2 ^ (20000 * (g + 1) ^ 4 + 1)) σ (card ν + 1) (g + 1) (g + 1) (2 ^ g) (20000 * (g + 1) ^ 4)
      (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (by omega) (by omega) (by omega) h_le_hyp_10960 (witt_subspace_le_lem_58 g) (witt_subspace_le_lem_484 g)
      le_rfl h_log_height_le_hyp_4 h_eq_hyp_8550 (by rw [IsConvexMeasureExistsPred82, hH]; exact h_eq_hyp_6070) (witt_subspace_prop_of_matrix_lem_32 h_eq_hyp_4060 (by exact_mod_cast h_eq_hyp_1620))
    rw [IsConvexMeasureExistsPred82, hxl] at hV
    refine abelian_heights_prop_lem_178 hV ((Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE)
  · right
    intro a b ha hb
    push Not at h_eq_hyp_6070
    have core_arithmetic_exists_lem_630 : CoreArithmeticNs24 (2 ^ (20000 * (g + 1) ^ 4 + 1)) (coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))
        (coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] := ⟨(h_eq_hyp_746 _).1, fun _ => le_rfl⟩
    have h_step_hyp_5246 := h_step_hyp_43010 _ _ _ core_arithmetic_exists_lem_630 (2 ^ 2 ^ g) σ ν ℚ ρ x v (hcard.trans hg0) hρ hx
    have h_step_hyp_5298 : ∀ β : σ → σ ⊕ ν, logHeight₁ (matrixDetDef_4 x v β) ≤
        (((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l)) := fun β => by
      have := h_step_hyp_23118 _ _ _ core_arithmetic_exists_lem_630 _ ℚ (σ ⊕ ν) x _ (h_step_hyp_5246.2.2 β)
      simpa only [log_height_finrank_le_lem_44] using this
    have h_step_hyp_24332 : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hfin := witt_subspace_le_lem_1204 g h_eq_hyp_2230 h_step_hyp_1252
    have hnum : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) *
        ((((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l))) ≤ (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have hc : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by exact_mod_cast h_step_hyp_24332
      have h_finite_hyp_198 : (((g + 1) ^ g * (coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
          ((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤
          (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := Nat.cast_le.mpr (hfin.trans hE)
      push_cast at h_finite_hyp_198 h_eq_hyp_6070 hc ⊢
      have h_step_hyp_33912 := h_eq_hyp_6070.le
      calc _ ≤ ((g : ℝ) + 1) ^ g * ((((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2))) := by
            refine mul_le_mul hc (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg (by linarith) _)
        _ ≤ _ := by linarith
    calc infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b ≤ ∑ β, logHeight₁ (matrixDetDef_4 x v β) :=
          h_step_hyp_6654 ℚ (σ → σ ⊕ ν) σ _ _ a b
      _ ≤ ∑ _β : σ → σ ⊕ ν, (((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l)) :=
          Finset.sum_le_sum fun β _ => h_step_hyp_5298 β
      _ = ((card (σ → σ ⊕ ν) : ℕ) : ℝ) * ((((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((coreArithmeticDef_1626 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := hnum
      _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
          have : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
            mul_nonneg (div_nonneg zero_le_one (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])) h_ne_zero_hyp_280
          linarith

end Arithmetic2.V.WittSubspaceNs66
