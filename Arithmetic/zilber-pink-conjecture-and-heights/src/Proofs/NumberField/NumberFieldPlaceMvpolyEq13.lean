import Proofs.NumberField.NumberFieldPlaceMvpoly51

namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One
open Fintype (card)

namespace AuxNs4605

theorem aux_eq_lem_8207 (q : ℚ) : ht q = logHeight₁ q := by
  simp [ht, Module.finrank_self]

theorem aux_le_lem_8039 (h n : ℕ) : n ≤ aux_sym_8097 h n := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : aux_sym_6190 e t) (he : e ≤ e') :
    aux_sym_6190 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

theorem aux_lem_19194 {σ F : Type} [CommRing F] {t : σ → F} {s : σ} (hs : t s = 0) : aux_sym_6190 1 t := by
  refine ⟨X s, X_ne_zero s, ⟨(totalDegree_X s).le, ?_⟩, by simpa using hs⟩
  simp [support_X]

theorem of_matrix_lem_269 {σ ι : Type} [Fintype σ] [DecidableEq σ] {x : ι → ℚ} {V : Matrix σ ι ℚ} {G G' : ℝ}
    (h : matrixDetLogDef x V G) (hG : G' ≤ G) : matrixDetLogDef x V G' := by
  obtain ⟨S, o, o', h1, h2, h3⟩ := h
  exact ⟨S, o, o', h1, hG.trans h2, h3⟩

theorem aux_le_lem_665 (g : ℕ) :
    (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20) ≤ 2 ^ (48 * (g + 1)) := by
  have hP : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have h_step_29335 : (g + 1) ^ 4 ≤ (2 ^ (g + 1)) ^ 4 := Nat.pow_le_pow_left hP.le 4
  have hg : 2 ^ g ≤ 2 ^ (g + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ g)
  have h_step_20804 : 2 ^ (g + 1) ≤ (2 ^ (g + 1)) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h_step_17156 : 2 ^ 16 ≤ (2 ^ (g + 1)) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  rw [mul_comm 48, pow_mul]
  generalize 2 ^ (g + 1) = P at *
  generalize hQ : P ^ 4 = Q at *
  have hP1 : 1 ≤ P := by omega
  calc (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20)
      ≤ P * (40000 * Q + P + 30 * P) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ P * (P ^ 16 * Q) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = P ^ 21 := by rw [← hQ]; ring
    _ ≤ P ^ 48 := Nat.pow_le_pow_right hP1 (by norm_num)

theorem aux_le_lem_3953 (g : ℕ) :
    100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1) ≤ 20000 * (g + 1) ^ 4 := by
  have h1 : (g + 1 + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 :=
    calc (g + 1 + 1) ^ 2 ≤ (2 * (g + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (g + 1) ^ 2 := by ring
  calc 100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1)
      ≤ 100 * (g + 1) * (4 * (g + 1) ^ 2) * (50 * (g + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
    _ = 20000 * (g + 1) ^ 4 := by ring

theorem aux_le_lem_1996 (h_step_4500 : auxDef_8382) (a g : ℕ) (hga : g ≤ a) :
    (g + 1) ^ g * (aux_sym_6031 a)^[9] ((aux_sym_6031 a)^[9] (2 ^ 2 ^ g)) ≤ ((aux_sym_6031 a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) ∧
      4 ≤ ((aux_sym_6031 a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) := by
  obtain ⟨hF, -, hG⟩ := h_step_4500 a
  obtain ⟨hmono, aux_sym_5406, aux_sym_8200, -⟩ := hG _ hF
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  have hg0 : 2 ^ g ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos hg2.le
  have h_step_41701 : 2 ≤ 2 ^ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  have hx : (g + 1) ^ g ≤ (aux_sym_6031 a)^[1] (2 ^ 2 ^ g) :=
    aux_sym_5406 0 _ _ _ (by simp only [Function.iterate_zero, id]; linarith) (by nlinarith)
  have h_step_23466 : (g + 1) ^ g ≤ (aux_sym_6031 a)^[18] (2 ^ 2 ^ g) := hx.trans (hmono 1 18 _ _ (by norm_num) le_rfl)
  have hxy : 1000 * ((g + 1) ^ g + (aux_sym_6031 a)^[18] (2 ^ 2 ^ g) + (g + 1) ^ g * (aux_sym_6031 a)^[18] (2 ^ 2 ^ g) + 1) ≤
      (aux_sym_6031 a)^[19] (2 ^ 2 ^ g) := (aux_sym_8200 18 _ _ _ h_step_23466 le_rfl).1
  have hN : 19 ≤ 9 ^ 9 * (3 * (g + 1) + 3) :=
    le_trans (by norm_num : 19 ≤ 9 ^ 9) (Nat.le_mul_of_pos_right _ (by omega))
  have hlast := hmono 19 _ _ (2 * 2 ^ 2 ^ g) hN (Nat.le_mul_of_pos_left _ two_pos)
  have h4 := hmono 0 (9 ^ 9 * (3 * (g + 1) + 3)) (2 * 2 ^ 2 ^ g) (2 * 2 ^ 2 ^ g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at h4
  refine ⟨?_, le_trans (by linarith) h4⟩
  have h_step_52047 : (g + 1) ^ g * (aux_sym_6031 a)^[18] (2 ^ 2 ^ g) ≤ (aux_sym_6031 a)^[19] (2 ^ 2 ^ g) := by
    refine le_trans ?_ hxy
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by norm_num))
    exact Nat.le_succ_of_le (Nat.le_add_left _ _)
  exact h_step_52047.trans hlast

theorem aux_le_lem_9561 {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (aux_sym_5944 : 4 ≤ Z) :
    c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have hW : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  have aux_sym_514 : c ≤ 2 ^ Z := hc.trans Nat.lt_two_pow_self.le
  have h1 : 1 + 2 ^ Z ^ (2 * (g + 1) + 2) ≤ 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := by
    rw [pow_succ (2 : ℕ) (Z ^ (2 * (g + 1) + 2))]
    have := Nat.one_le_two_pow (n := Z ^ (2 * (g + 1) + 2))
    linarith
  have he : Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z := by
    rw [show 2 * g + 5 = (2 * (g + 1) + 2) + 1 by ring, pow_succ]
  calc c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z * 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := Nat.mul_le_mul aux_sym_514 h1
    _ = 2 ^ (Z + (Z ^ (2 * (g + 1) + 2) + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ Z ^ (2 * g + 5) := Nat.pow_le_pow_right two_pos (by rw [he]; nlinarith)

end AuxNs4605

open AuxNs4605 in
theorem aux_lem_31146 : AuxNs4605 := by
  intro h_step_4500 h_step_5812 h_step_20468 h_step_37986 h_step_53597 h_step_686 h_step_46287 h_step_13289 g σ ν _ _ _ _ ρ hcard hρ x v hx
  beta_reduce
  have hE : 2 ^ (((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5) := h_step_46287 g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨h_step_12891, h_step_1067⟩ := aux_le_lem_1996 h_step_4500 _ g hga
  generalize aux_sym_5944 : ((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE h_step_12891 h_step_1067
  have h_step_6029 : 10 ^ 15 * (g + 1) ^ 5 ≤ aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5) := aux_le_lem_8039 _ _
  have hcs : card σ + card ν ≤ g := by rw [Fintype.card_sum] at hcard; exact hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  by_cases h0 : ∃ s, x (.inl s) = 0
  · left
    obtain ⟨s, hs⟩ := h0
    refine aux_lem_7501 (aux_lem_19194 (t := x ∘ .inl) (s := s) hs) ?_
    have : 1 ≤ (g + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    omega
  push Not at h0
  have h_step_8519 : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  by_cases h_step_34892 : ((2 ^ Z ^ (2 * (g + 1) + 2) : ℕ) : ℝ) ≤ ∑ l, logHeight₁ (x l)
  · by_cases aux_sym_3246 : ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, matrixDetDef_2 x v (b w) ≠ 0) →
        aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ)
    · exact Or.inr aux_sym_3246
    left
    push Not at aux_sym_3246
    obtain ⟨a, b, ha, hb, hlt⟩ := aux_sym_3246
    obtain ⟨ρ', x', v', f, h_step_39170, h_step_48908, h_step_13186, hxl, hH, hf⟩ := h_step_686 (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
    have h_step_22934 := h_step_53597 σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
    have aux_sym_4074 : ((card σ ^ 2 : ℕ) : ℝ) ≤ (aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have h1 : card σ ^ 2 ≤ (g + 1) ^ 5 :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      exact_mod_cast h1.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans h_step_6029)
    have h_step_9445 : (∑ l, logHeight₁ (x' l)) / ((g + 1 : ℕ) : ℝ) ≤
        aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b - (card σ : ℝ) ^ 2 := by
      rw [hH]
      have : (∑ l, logHeight₁ (x l)) / ((g + 1 : ℕ) : ℝ) = (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) := by
        push_cast; ring
      push_cast at aux_sym_4074
      linarith
    have hV := h_step_13289 (2 ^ (20000 * (g + 1) ^ 4 + 1)) σ (card ν + 1) (g + 1) (g + 1) (2 ^ g) (20000 * (g + 1) ^ 4)
      (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (by omega) (by omega) (by omega) h_step_39170 (aux_le_lem_665 g) (aux_le_lem_3953 g)
      le_rfl h_step_13186 h_step_48908 (by rw [aux_sym_5944, hH]; exact h_step_34892) (of_matrix_lem_269 h_step_22934 (by exact_mod_cast h_step_9445))
    rw [aux_sym_5944, hxl] at hV
    refine aux_lem_7501 hV ((Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE)
  · right
    intro a b ha hb
    push Not at h_step_34892
    have aux_sym_5024 : AuxNs57 (2 ^ (20000 * (g + 1) ^ 4 + 1)) (aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))
        (aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] := ⟨(h_step_4500 _).1, fun _ => le_rfl⟩
    have h_step_4604 := h_step_37986 _ _ _ aux_sym_5024 (2 ^ 2 ^ g) σ ν ℚ ρ x v (hcard.trans hg0) hρ hx
    have h_step_4656 : ∀ β : σ → σ ⊕ ν, logHeight₁ (matrixDetDef_2 x v β) ≤
        (((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l)) := fun β => by
      have := h_step_20468 _ _ _ aux_sym_5024 _ ℚ (σ ⊕ ν) x _ (h_step_4604.2.2 β)
      simpa only [aux_eq_lem_8207] using this
    have h_step_21567 : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hfin := aux_le_lem_9561 g h_step_12891 h_step_1067
    have hnum : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) *
        ((((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l))) ≤ (aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have hc : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by exact_mod_cast h_step_21567
      have h_step_47850 : (((g + 1) ^ g * (aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
          ((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤
          (aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := Nat.cast_le.mpr (hfin.trans hE)
      push_cast at h_step_47850 h_step_34892 hc ⊢
      have h_step_29876 := h_step_34892.le
      calc _ ≤ ((g : ℝ) + 1) ^ g * ((((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2))) := by
            refine mul_le_mul hc (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg (by linarith) _)
        _ ≤ _ := by linarith
    calc aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b ≤ ∑ β, logHeight₁ (matrixDetDef_2 x v β) :=
          h_step_5812 ℚ (σ → σ ⊕ ν) σ _ _ a b
      _ ≤ ∑ _β : σ → σ ⊕ ν, (((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l)) :=
          Finset.sum_le_sum fun β _ => h_step_4656 β
      _ = ((card (σ → σ ⊕ ν) : ℕ) : ℝ) * ((((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((aux_sym_6031 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := hnum
      _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
          have : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
            mul_nonneg (div_nonneg zero_le_one (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])) h_step_8519
          linarith

end aux_sym_5167.V.AuxNs391
