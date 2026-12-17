module
public import Proofs.Matrix.MatrixDetLinIndep6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix aux_sym_5167.One aux_sym_5167.V.aux_sym_6479

namespace AuxNs2165

theorem of_option_lem_37 {ι ι' : Type} {w : Option Nat.Primes} {ε : ℝ} {x u : ι' → ℚ} (j : ι → ι')
    (h : AuxNs3116 w ε x u) : AuxNs3116 w ε (x ∘ j) (u ∘ j) := by
  cases w with
  | none => exact fun l => h (j l)
  | some q =>
    obtain ⟨c, hc, hl⟩ := h
    exact ⟨c, hc, fun l => hl (j l)⟩

theorem eq_of_option_lem_23 (aux_sym_8186 : aux_sym_66.AuxNs1230) (w : Option Nat.Primes) (a b : ℚ) :
    aux_sym_5179 w (a * b) = aux_sym_5179 w a * aux_sym_5179 w b := by
  rw [← aux_sym_8186.1, ← aux_sym_8186.1, ← aux_sym_8186.1, map_mul]

theorem lt_of_option_lem_10 (aux_sym_8186 : aux_sym_66.AuxNs1230) (w : Option Nat.Primes) {a : ℚ} (ha : a ≠ 0) : 0 < aux_sym_5179 w a := by
  rw [← aux_sym_8186.1]
  exact (aux_sym_66.aux_sym_195 w).pos ha

theorem eq_of_option_lem_5 (w : Option Nat.Primes) : aux_sym_5179 w 1 = 1 := by
  cases w <;> simp [aux_sym_5179]

theorem of_matrix_det_lem_19 (aux_sym_8186 : aux_sym_66.AuxNs1230) {ι ι' κ κ' β β' : Type} [Fintype κ] [Fintype κ'] [Fintype β]
    [Fintype β'] [DecidableEq β] [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ)
    (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ) (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ)
    (R : Matrix β' β' ℚ) (e : β' ≃ β) {G G' : ℝ} (hG : G' ≤ G) (hV : V'.submatrix id j = P * V)
    (hU : U'.submatrix id j = Q * V + R * U.submatrix e id) (hR : R.det ≠ 0) (h : AuxNs6593 (x' ∘ j) V U G) :
    AuxNs6593 x' V' U' G' := by
  obtain ⟨o, ho, h_step_41509, hC⟩ := h
  obtain ⟨hfin, hsum, -⟩ := aux_sym_8186.2.2 R.det hR
  refine ⟨fun w => o w + Real.log (aux_sym_5179 w R.det), (ho.union hfin).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho hfin, hsum, add_zero]
    linarith
  intro w C' C hball
  have hM : (C' * V' + C * U').submatrix id j = (C' * P + C * Q) * V + (C * R) * U.submatrix e id := by
    have h1 : (C' * V' + C * U').submatrix id j = C' * V'.submatrix id j + C * U'.submatrix id j := rfl
    rw [h1, hV, hU]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hE : (C * R).submatrix e.symm e.symm * U = ((C * R) * U.submatrix e id).submatrix e.symm id := by
    rw [← submatrix_mul_equiv (C * R) (U.submatrix e id) e.symm e.symm id]
    congr 1
    ext b l
    simp
  have key : ∀ b, AuxNs3116 w 1 (x' ∘ j)
      (((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b) := by
    intro b
    have hb := of_option_lem_37 j (hball (e.symm b))
    have aux_sym_10077 : ((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b =
        (C' * V' + C * U') (e.symm b) ∘ j := by
      rw [hE]
      change (((C' * P + C * Q) * V + (C * R) * U.submatrix e id).submatrix e.symm id) b = _
      rw [← hM]
      rfl
    rw [aux_sym_10077]
    exact hb
  have aux_sym_6395 := hC w _ _ key
  rw [det_submatrix_equiv_self, det_mul, eq_of_option_lem_23 aux_sym_8186] at aux_sym_6395
  have hpos := lt_of_option_lem_10 aux_sym_8186 w hR
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact aux_sym_6395

theorem iff_of_matrix_lem_28 {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ) :
    AuxNs6593 x V (matrixDef_95 ι) G ↔ G ≤ 0 := by
  constructor
  · rintro ⟨o, ho, hG, hC⟩
    have hle : ∀ w, o w ≤ 0 := fun w => by
      have h1 := hC w 0 1 (fun a => a.elim)
      rw [det_isEmpty, eq_of_option_lem_5, Real.one_le_exp_iff] at h1
      linarith
    rw [finsum_eq_sum_of_support_subset o ho.coe_toFinset.symm.subset] at hG
    exact hG.trans (Finset.sum_nonpos fun w _ => hle w)
  · intro hG
    refine ⟨0, by simp, by simpa using hG, fun w C' C _ => ?_⟩
    rw [det_isEmpty, eq_of_option_lem_5]
    simp

theorem of_matrix_lem_199 {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ)
    (h : AuxNs6593 x (matrixDef_95 ι) V G) : matrixDetLogDef x V G := by
  obtain ⟨o, ho, hG, hC⟩ := h
  have hfin : (Function.support fun q : Nat.Primes => o (some q)).Finite :=
    ho.preimage (Option.some_injective _).injOn
  have aux_sym_5417 : ∀ q : Nat.Primes, 0 < Real.log (q : ℕ) := fun q =>
    Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hrows : ∀ (C : Matrix κ κ ℚ) a, ((0 : Matrix κ Empty ℚ) * matrixDef_95 ι + C * V) a = (C * V) a := by
    intro C a
    simp
  refine ⟨hfin.toFinset, fun q => o (some q) / Real.log (q : ℕ), o none, fun q hq => ?_, ?_,
    fun C aux_sym_9176 => ⟨fun q hq => ?_, fun hq => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
    simp [hq]
  · rw [finsum_option hfin] at hG
    rw [Finset.sum_congr rfl fun q _ => div_mul_cancel₀ _ (aux_sym_5417 q).ne',
      ← finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.symm.subset]
    linarith
  · have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h1 := hC (some q) 0 C fun a => by rw [hrows]; exact hq a
    change ((padicNorm q C.det : ℚ) : ℝ) ≤ _ at h1
    rw [padicNorm.eq_zpow_of_nonzero aux_sym_9176, Rat.cast_zpow, Rat.cast_natCast] at h1
    have aux_sym_2439 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h2 := Real.log_le_log (zpow_pos aux_sym_2439 _) h1
    rw [Real.log_zpow, Real.log_exp] at h2
    rw [div_le_iff₀ (aux_sym_5417 q)]
    push_cast at h2
    linarith
  · have h1 := hC none 0 C fun a l => by
      rw [hrows]
      change |(((C * V) a l / x l : ℚ) : ℝ)| ≤ 1
      exact_mod_cast hq a l
    change |((C.det : ℚ) : ℝ)| ≤ _ at h1
    have hpos : 0 < |((C.det : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast aux_sym_9176)
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_exp] at h2
    linarith

end AuxNs2165

open AuxNs2165 in
theorem aux_sym_9962 : AuxNs2165 := by
  intro aux_sym_8186
  refine ⟨?_, fun ι κ _ _ x V G => ⟨iff_of_matrix_lem_28 x V G, of_matrix_lem_199 x V G⟩⟩
  intro ι ι' κ κ' β β' _ _ _ _ _ _ x' j V U V' U' P Q R e G G' hG hV hU hR h
  exact of_matrix_det_lem_19 aux_sym_8186 x' j V U V' U' P Q R e hG hV hU hR h

end aux_sym_5167.V.AuxNs1303
