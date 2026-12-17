module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly76

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs2153
open AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma aux_le_lem_7092 (hG : aux_sym_8606 G) (g : ℕ) :
    (1 + g + 2 * g * g) * (2 * g) ≤ G^[6] g := by
  have h1 : (1 + g + 2 * g * g) * (2 * g) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.lt_or_ge g 2 with hg | hg
    · interval_cases g <;> norm_num
    · calc (1 + g + 2 * g * g) * (2 * g) = 4 * g ^ 3 + 2 * g ^ 2 + 2 * g := by ring
        _ ≤ g ^ 4 + 8 * g ^ 3 + 24 * g ^ 2 + 32 * g + 16 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
        _ = (g + 2) ^ 4 := by ring
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G g ≤ G^[6] g := by
    simpa using (aux_lem_6251 G hG).2.2.2.1 1 6 g g (by norm_num) le_rfl
  exact h1.trans ((hG.2 g).trans h2)

omit [NumberField F] in
lemma of_poly_lem_16 {P : F[X][X]} {g : ℕ} (hP : auxDef_682 P g) :
    auxDef_682 (derivative P) g := by
  refine ⟨(natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hP.1), fun i => ?_⟩
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((i : F[X]) + 1).natDegree = 0 := by
    rw [← Nat.cast_succ]; exact natDegree_natCast _
  rw [this, add_zero]
  exact hP.2 _

lemma le_of_derivation_poly_lem_3 (hV : AuxNs1781) (hG : aux_sym_8606 G) {P : F[X][X]} {t y : K} {g : ℕ}
    (hM : AuxNs6188 P t y) (hP : auxDef_682 P g) {D : Derivation F K K} (hD : D t = 1) :
    {O : aux_decl_252 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨hfin, hrank⟩ := AuxNs6188.aux_lem_200 hM
  have aux_sym_6778 := hM.transcendental
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have h_step_14708 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have h_step_18547 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  obtain ⟨V, R, h_step_12408, h_step_51560, h_step_41774⟩ :=
    poly_aeval_ne_zero_lem_21 hM hP (of_poly_lem_16 hP) (ne_zero_of_poly_lem_20 hM)
  have h_step_16059 : auxDef_8561 t y (V * derivative P) = auxDef_8561 t y (C R) := by
    simpa [auxDef_8561, eval₂_mul, eval₂_C] using h_step_41774
  have hsub : {O : aux_decl_252 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ⊆
      ({O : aux_decl_252 F K | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (aux_sym_42 O t) = 0}) ∪
        {O | R.eval (aux_sym_42 O t) = 0} := by
    intro O hO
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hO ⊢
    by_cases h_step_38711 : t ∈ O.1
    swap
    · exact Or.inl (Or.inl h_step_38711)
    by_cases hl : P.leadingCoeff.eval (aux_sym_42 O t) = 0
    · exact Or.inl (Or.inr hl)
    have h_step_33697 : y ∈ O.1 := mem_of_poly_eval_lem hV hM h_step_38711 hl
    refine Or.inr ?_
    by_contra h_step_37551
    apply hO
    refine ⟨h_step_38711, h_step_33697, mem_of_derivation_poly_lem_4 hV hM hD h_step_38711 h_step_33697 fun hs => h_step_37551 ?_⟩
    have e1 := (eq_of_poly_lem_303 hV h_step_38711 h_step_33697 (V * derivative P)).2
    have e2 := (eq_of_poly_lem_303 hV h_step_38711 h_step_33697 (C R)).2
    have aux_sym_7858 := (eq_of_poly_lem_303 hV h_step_38711 h_step_33697 (derivative P)).2
    calc R.eval (aux_sym_42 O t) = (C R).evalEval (aux_sym_42 O t) (aux_sym_42 O y) := by rw [evalEval_C]
      _ = aux_sym_42 O (auxDef_8561 t y (C R)) := e2.symm
      _ = aux_sym_42 O (auxDef_8561 t y (V * derivative P)) := by rw [h_step_16059]
      _ = (V * derivative P).evalEval (aux_sym_42 O t) (aux_sym_42 O y) := e1
      _ = V.evalEval (aux_sym_42 O t) (aux_sym_42 O y) *
          (derivative P).evalEval (aux_sym_42 O t) (aux_sym_42 O y) := evalEval_mul _   _ _ _
      _ = 0 := by rw [← aux_sym_7858, hs, mul_zero]
  have hn : finrank F⟮t⟯ K ≤ g := by rw [hrank]; exact hP.1
  have h_step_40890 : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
      R.natDegree * (2 * finrank F⟮t⟯ K) ≤ G^[6] g := by
    refine le_trans ?_ (aux_le_lem_7092 hG g)
    have e : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
        R.natDegree * (2 * finrank F⟮t⟯ K) =
        (1 + P.leadingCoeff.natDegree + R.natDegree) * (2 * finrank F⟮t⟯ K) := by ring
    rw [e]
    exact Nat.mul_le_mul (add_le_add (add_le_add le_rfl h_step_18547) h_step_51560) (Nat.mul_le_mul_left 2 hn)
  have h1 := finrank_le_lem_20 hV aux_sym_6778 hfin
  have h2 := poly_finrank_eq_zero_lem hV aux_sym_6778 hfin h_step_14708
  have h3 := poly_finrank_eq_zero_lem hV aux_sym_6778 hfin h_step_12408
  refine (Set.encard_le_encard hsub).trans ?_
  refine (Set.encard_union_le _ _).trans ?_
  refine (add_le_add (Set.encard_union_le _ _) h3).trans ?_
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans ?_
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact ENat.natCast_le_natCast.mpr h_step_40890

lemma aux_eq_lem_8360 (hV : AuxNs1781) {O : aux_decl_252 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : aux_sym_42 O (x * z) = aux_sym_42 O x * aux_sym_42 O z := by
  obtain ⟨φ, hφ, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  simpa using h

lemma aux_le_lem_8720 (hG : aux_sym_8606 G) (g : ℕ) : 8 * (g + 1) ^ 3 ≤ G^[6] g := by
  have hmono : G^[2] g ≤ G^[6] g := (aux_lem_6251 G hG).2.2.2.1 2 6 g g (by norm_num) le_rfl
  have h2 : G^[2] g = G (G g) := rfl
  have h_step_35702 := hG.2 (G g)
  have h_step_2695 := hG.2 g
  have aux_sym_6294 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
  have h4 : g + 4 ≤ G g + 2 := by omega
  have e1 : (g + 4) ^ 4 ≤ (g + 4) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (g + 4) ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h4 _
  have aux_sym_7858 : 8 * (g + 1) ^ 3 ≤ (g + 4) ^ 4 := by nlinarith [sq_nonneg (g + 1), sq_nonneg (g + 4)]
  omega

lemma eq_zero_of_poly_lem_33 (hV : AuxNs1781) (hG : aux_sym_8606 G) {P : F[X][X]} {t y : K} {g : ℕ}
    {H : ℝ} (hM : AuxNs6188 P t y) (hP : auxDef_682 P g) (h_step_31056 : aux_decl_136 P ≤ H) {a : K}
    (ha : aux_sym_96 F t y g H a) (ha0 : a ≠ 0) :
    {O : aux_decl_252 F K | aux_sym_42 O a = 0 ∨
      G^[6] g * (1 + H + ht (aux_sym_42 O t) + ht (aux_sym_42 O y)) < ht (aux_sym_42 O a)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨A, B, hB0, aux_sym_1012, h_step_14542, h_step_17840, h_step_4549, hrep⟩ := ha
  have hH : 0 ≤ H := (coeff_le_of_poly_lem_8 P 0 0).1.trans h_step_31056
  obtain ⟨hfin, hrank⟩ := AuxNs6188.aux_lem_200 hM
  have hng : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have aux_sym_6778 := hM.transcendental
  have hBt : aeval t B ≠ 0 := fun h => aux_sym_6778 ⟨B, hB0, h⟩
  have hCB : auxDef_8561 t y (C B) = aeval t B := by simp [auxDef_8561]
  have h_step_30158 : aeval t B * a = auxDef_8561 t y A := hrep
  have h_step_37854 : auxDef_8561 t y A ≠ 0 := by rw [← h_step_30158]; exact mul_ne_zero hBt ha0
  obtain ⟨V, R, h_step_12408, h_step_29834, h_step_41774⟩ := poly_aeval_ne_zero_lem_21 hM hP aux_sym_1012 h_step_37854
  have aux_sym_8794 : auxDef_8561 t y (C R) = aeval t R := by simp [auxDef_8561]
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have h_step_14708 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have h_step_21940 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have hA : AuxNs5898 A g H := ⟨aux_sym_1012, h_step_17840⟩
  have hBs : AuxNs5898 (C B) g H := of_poly_coeff_lem_33 h_step_14542 h_step_4549 hH
  have h_step_7795 := aux_le_lem_8720 hG g
  have hsub : {O : aux_decl_252 F K | aux_sym_42 O a = 0 ∨
      G^[6] g * (1 + H + ht (aux_sym_42 O t) + ht (aux_sym_42 O y)) < ht (aux_sym_42 O a)} ⊆
      ({O | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (aux_sym_42 O t) = 0}) ∪
      ({O | B.eval (aux_sym_42 O t) = 0} ∪ {O | R.eval (aux_sym_42 O t) = 0}) := by
    intro O hO
    by_cases h_step_38711 : t ∈ O.1
    swap
    · exact Or.inl (Or.inl h_step_38711)
    by_cases hlc : P.leadingCoeff.eval (aux_sym_42 O t) = 0
    · exact Or.inl (Or.inr hlc)
    by_cases h_step_28211 : B.eval (aux_sym_42 O t) = 0
    · exact Or.inr (Or.inl h_step_28211)
    by_cases h_step_37551 : R.eval (aux_sym_42 O t) = 0
    · exact Or.inr (Or.inr h_step_37551)
    exfalso
    have h_step_33697 := mem_of_poly_eval_lem hV hM h_step_38711 hlc
    obtain ⟨h_step_16159, hAv⟩ := eq_of_poly_lem_303 hV h_step_38711 h_step_33697 A
    obtain ⟨h_step_48952, h_step_48211⟩ := eq_of_poly_lem_303 hV h_step_38711 h_step_33697 (C B)
    obtain ⟨h_step_34579, -⟩ := eq_of_poly_lem_303 hV h_step_38711 h_step_33697 V
    obtain ⟨-, h_step_21695⟩ := eq_of_poly_lem_303 hV h_step_38711 h_step_33697 (C R)
    rw [hCB, evalEval_C] at h_step_48211
    rw [hCB] at h_step_48952
    rw [aux_sym_8794, evalEval_C] at h_step_21695
    have h_step_34215 : A.evalEval (aux_sym_42 O t) (aux_sym_42 O y) ≠ 0 := by
      intro h0
      apply h_step_37551
      rw [← h_step_21695, ← h_step_41774, aux_eq_lem_8360 hV h_step_34579 h_step_16159, hAv, h0, mul_zero]
    obtain ⟨h_step_15239, h_step_5048⟩ := aux_lem_11335 hV h_step_48952 (by rw [h_step_48211]; exact h_step_28211)
    have h_step_31754 : a = (aeval t B)⁻¹ * auxDef_8561 t y A := by
      rw [← h_step_30158, ← mul_assoc, inv_mul_cancel₀ hBt, one_mul]
    have hva : aux_sym_42 O a = (B.eval (aux_sym_42 O t))⁻¹ * A.evalEval (aux_sym_42 O t) (aux_sym_42 O y) := by
      rw [h_step_31754, aux_eq_lem_8360 hV h_step_15239 h_step_16159, h_step_5048, h_step_48211, hAv]
    rcases hO with h0 | hhi
    · rw [hva] at h0
      exact mul_ne_zero (inv_ne_zero h_step_28211) h_step_34215 h0
    · rw [hva] at hhi
      have hx := aux_le_lem_3525 (aux_sym_42 O t)
      have hz := aux_le_lem_3525 (aux_sym_42 O y)
      have e1 := aux_le_lem_773 (B.eval (aux_sym_42 O t))⁻¹ (A.evalEval (aux_sym_42 O t) (aux_sym_42 O y))
      rw [aux_eq_lem_10371] at e1
      have e2 := log_le_of_poly_lem_2 hBs (aux_sym_42 O t) (aux_sym_42 O y)
      rw [evalEval_C] at e2
      have aux_sym_7858 := log_le_of_poly_lem_2 hA (aux_sym_42 O t) (aux_sym_42 O y)
      have aux_sym_5417 : Real.log (g + 1) ≤ g := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity)
        linarith
      set c : ℝ := ((G^[6] g : ℕ) : ℝ) with hc
      have h_step_30277 : (8 * (g + 1) ^ 3 : ℝ) ≤ c := by rw [hc]; exact_mod_cast h_step_7795
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      have aux_sym_5336 : (4 * g : ℝ) ≤ c := by nlinarith
      have aux_sym_5555 : (2 * (g + 1) ^ 2 : ℝ) ≤ c := by nlinarith
      have aux_sym_3657 : (2 * (g + 1) ^ 2 * g : ℝ) ≤ c := by nlinarith
      have aux_sym_1112 := mul_le_mul_of_nonneg_right aux_sym_5555 hH
      have aux_sym_9946 := mul_le_mul_of_nonneg_right aux_sym_3657 hx
      have aux_sym_3185 := mul_le_mul_of_nonneg_right aux_sym_3657 hz
      nlinarith
  have h1 := finrank_le_lem_20 hV aux_sym_6778 hfin
  have h2 := poly_finrank_eq_zero_lem hV aux_sym_6778 hfin h_step_14708
  have h3 := poly_finrank_eq_zero_lem hV aux_sym_6778 hfin hB0
  have h4 := poly_finrank_eq_zero_lem hV aux_sym_6778 hfin h_step_12408
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans
    ((add_le_add ((Set.encard_union_le _ _).trans (add_le_add h1 h2))
      ((Set.encard_union_le _ _).trans (add_le_add h3 h4))).trans ?_))
  norm_cast
  set n := finrank F⟮t⟯ K
  have f2 : P.leadingCoeff.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul h_step_21940 (by omega)
  have aux_sym_2616 : B.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul h_step_14542 (by omega)
  have aux_sym_9157 : R.natDegree * (2 * n) ≤ 2 * g * g * (2 * g) := Nat.mul_le_mul h_step_29834 (by omega)
  have aux_sym_3991 : 2 * g + g * (2 * g) + (g * (2 * g) + 2 * g * g * (2 * g)) ≤ 8 * (g + 1) ^ 3 := by
    nlinarith [sq_nonneg g]
  omega

end AuxNs3019.AuxNs6255.AuxNs2153
