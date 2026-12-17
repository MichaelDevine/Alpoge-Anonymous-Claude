module
public import Proofs.NumberField.NumberFieldFinrankLog29
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly100
public import Proofs.General.AuxLeLemmas21

public section

namespace AuxNs3019.AuxNs4487

open Polynomial AuxNs3019.AuxNs1254 AuxNs3019.AuxNs6255 AuxNs3019.AuxNs2440 AuxNs3019.aux_sym_2892 aux_sym_5167.V.aux_sym_7037

theorem poly_lem_133 :
    AuxNs3128 (X ^ 2 - C X : ℚ[X][X]) ![((1 : ℚ), (1 : ℚ)), (4, 2)] := by
  have aux_sym_8921 : (X ^ 2 - C X : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  have h_step_32982 : ∀ x : ℚ, x ≠ 0 → polyDef_162 (X ^ 2 - C X : ℚ[X][X]) x := fun x hx => by
    have aux_sym_5060 : (X ^ 2 - C X : ℚ[X][X]).map (evalRingHom x) = X ^ 2 - C x := by simp
    rw [polyDef_162, aux_sym_5060, aux_sym_8921]
    exact ⟨natDegree_X_pow_sub_C, separable_X_pow_sub_C x (by norm_num) hx⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact ⟨by simp [evalEval_pow, evalEval_C], h_step_32982 _ (by norm_num)⟩
    · exact ⟨by simp [evalEval_pow, evalEval_C]; norm_num, h_step_32982 _ (by norm_num)⟩
  · fin_cases i <;> fin_cases j <;> simp_all [evalEval_pow, evalEval_C] <;> norm_num

theorem AuxNs6350.mono {N N' : ℕ} (h : AuxNs6350 N) (hN : N ≤ N') :
    AuxNs6350 N' := fun S hS hlt =>
  h S hS (lt_of_le_of_lt (by exact_mod_cast hN) hlt)

theorem AuxNs3486.mono {N N' : ℕ} (h : AuxNs3486 N) (hN : N ≤ N') :
    AuxNs3486 N' := fun S hS h₃ h₄ =>
  (h S hS h₃ h₄).trans (by exact_mod_cast hN)

structure AuxNs2372 : Prop where
  aux_sym_10485 : ∀ B m t R C : ℕ, B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 →
    numberFieldFinrankLogDef_108 (m ^ 2) 2 t R C → numberFieldMvpolyFinrankDef_19 B (m ^ 2) (2 * m) R (C + 10)
  fld_806 : ∀ B M n R C : ℕ, numberFieldMvpolyFinrankDef_19 B M n R C → numberFieldMvpolyFinrankDef_50 B n (auxDef_9669 M R C)
  fld_1173 : ∀ n d U : ℕ, numberFieldFinrankDef_66 (4 * (4 * n + 1) ^ 3) d U →
    numberFieldPolyFinrankDef_24 n d (auxDef_11596 n U)
  cluster : ∀ B n N N' : ℕ, numberFieldMvpolyFinrankDef_50 B n N → numberFieldPolyFinrankDef_24 n 2 N' →
    numberFieldFinrankAlgHomDef_8 B (N + 2 * n * (B + N') + 1)
  aux_sym_9164 : ∀ B : ℕ, polyDef_60 B → complexDef_556 (B + 2)
  aux_sym_3472 : ∀ B N : ℕ, numberFieldFinrankAlgHomDef_8 B N → complexDef_556 B → AuxNs6350 (B + N + 1)
  aux_sym_2811 : ∀ N : ℕ, AuxNs6350 N → AuxNs3486 (N + 7)

theorem AuxNs2372.aux_lem_11239 (h : AuxNs2372) {R C : ℕ → ℕ → ℕ} {U : ℕ → ℕ} {B : ℕ}
    (hE : ∀ M t, 0 < M → numberFieldFinrankLogDef_108 M 2 t (R M t) (C M t))
    (hU : ∀ c, numberFieldFinrankDef_66 c 2 (U c)) (hB : polyDef_60 B) :
    AuxNs6350 (auxDef_13558 R C U B) := by
  have hm : 10200 ≤ auxDef_4542 (B + 2) := Nat.le_add_left _ _
  have hlt : B + 2 < auxDef_4542 (B + 2) ^ 2 :=
    lt_of_lt_of_le (by simp [auxDef_4542]) (Nat.le_self_pow two_ne_zero _)
  exact h.aux_sym_3472 _ _ (h.cluster _ _ _ _ (h.fld_806 _ _ _ _ _ (h.aux_sym_10485 _ _ _ _ _ hlt hm
    (Nat.le_succ _) (hE _ _ (by omega)))) (h.fld_1173 _ _ _ (hU _))) (h.aux_sym_9164 B hB)

theorem aux_exists_lem_312 (h : auxDef_4572) (c d : ℕ) : ∃ U, numberFieldFinrankDef_66 c d U := by
  choose! U hU using fun g (hg : 2 ≤ g) => h g hg d
  refine ⟨∑ g ∈ Finset.range (c + 1), U g, fun F _ _ hF K _ _ hK h₂ hc => ?_⟩
  refine (hU _ h₂ F hF K hK rfl).trans ?_
  exact_mod_cast Finset.single_le_sum (f := U) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))

theorem AuxNs2372.aux_lem_19243 (h : AuxNs2372) (h_step_39849 : auxDef_6081)
    (h_step_38415 : ∀ M d t n C : ℕ, numberFieldMvpolyFinrankDef_113 M ((4 * M + 3) * (t + 1)) d t n C →
      numberFieldFinrankLogDef_108 M d t (n + M) (4 * M ^ 2 + C)) : AuxNs2440.auxDef_255 := by
  intro hP hH hU
  choose n C aux_sym_10309 using fun M t => h_step_39849 hP M ((4 * M + 3) * (t + 1)) 2 t
  choose U hU using fun c => aux_exists_lem_312 hU c 2
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  have key := h.aux_lem_11239 (fun M t _ => h_step_38415 M 2 t _ _ (aux_sym_10309 M t)) hU
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq
  exact ⟨⟨_, key⟩, ⟨_, h.aux_sym_2811 _ key⟩⟩

theorem aux_le_lem_5096 {G : ℕ → ℕ} (h : aux_sym_8606 G) : auxDef_4904 G + 7 ≤ G^[90] 0 := by
  have num : ∀ {i n : ℕ}, n ≤ 10 ^ 9 → 3 ≤ i → n ≤ G^[i] 0 := fun hn hi =>
    h.up (hn.trans (h.aux_le_lem_152 0)) hi
  have hB : G 7 + 2 ≤ G^[5] 0 := h.aux_sym_266 (h.aux_le_lem_6 (num (by norm_num) le_rfl))
    (num (by norm_num) (by norm_num))
  have hm : auxDef_4542 (G 7 + 2) ≤ G^[6] 0 := h.aux_sym_266 hB (num (by norm_num) (by norm_num))
  unfold auxDef_4904 auxDef_13558 auxDef_1098 auxDef_9669 auxDef_11596 auxDef_7811
    aux_sym_8316 auxDef_5056
  beta_reduce
  generalize auxDef_4542 (G 7 + 2) = m at hm
  generalize G 7 + 2 = B at hB
  repeat' first
    | (with_reducible apply h.up hm; omega) | (with_reducible apply h.up hB; omega)
    | (apply num <;> omega)
    | with_reducible first | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_6

theorem AuxNs2372.aux_lem_28524 (h : AuxNs2372) (h_step_38415 : auxDef_4005)
    (h_step_55524 : ∀ G : ℕ → ℕ, numberFieldPolyFinrankDef_11 G → polyDef_60 (G 7)) {G : ℕ → ℕ}
    (hG : Monotone G) (hF : auxDef_8823 G) (hD : numberFieldFinrankDef_15 G)
    (hP : numberFieldPolyFinrankDef_11 G) :
    AuxNs6350 (auxDef_4904 G) ∧ AuxNs3486 (auxDef_4904 G + 7) := by
  have key : AuxNs6350 (auxDef_4904 G) :=
    h.aux_lem_11239 (fun M t hM => h_step_38415 G M t hM hF)
      (fun c F _ _ hF K _ _ hK h₂ hc => (hD F K hK h₂).trans
        (by exact_mod_cast hG (by omega))) (h_step_55524 G hP)
  exact ⟨key, h.aux_sym_2811 _ key⟩

theorem AuxNs2372.aux_lem_482 (h : AuxNs2372) (h_step_38415 : auxDef_4005)
    (h_step_55524 : ∀ G : ℕ → ℕ, numberFieldPolyFinrankDef_11 G → polyDef_60 (G 7)) {G G' : ℕ → ℕ}
    (hL : Lift G G') (hF : auxDef_8823 G) (hD : numberFieldFinrankDef_15 G)
    (hP : numberFieldPolyFinrankDef_11 G) :
    AuxNs2440.AuxNs6350 (G' 0) ∧ AuxNs2440.AuxNs3486 (G' 0) := by
  obtain ⟨h₁, h₂⟩ := h.aux_lem_28524 h_step_38415 h_step_55524 hL.1.1 hF hD hP
  have hle := (hL.1.up (aux_le_lem_5096 hL.1) (by norm_num)).trans (hL.2 0)
  exact ⟨h₁.mono (by omega), h₂.mono hle⟩

theorem AuxNs2372.aux_lem_22870 (h : AuxNs2372) (h_step_38415 : auxDef_4005)
    (h_step_55524 : ∀ G : ℕ → ℕ, numberFieldPolyFinrankDef_11 G → polyDef_60 (G 7)) :
    AuxNs2440.auxDef_8742 := fun _ _ aux_sym_5952 hF hD hP =>
  h.aux_lem_482 h_step_38415 h_step_55524
    ⟨aux_sym_5952.1, fun b => (aux_sym_5952.1.aux_le_lem_5661 (aux_sym_5952.1.aux_le_lem_9459 99 b |>.trans' (by omega))).trans
      (aux_sym_5952.2 b)⟩ hF hD hP

end AuxNs3019.AuxNs4487
