import Proofs.NumberField.NumberFieldLogEnnreal

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs3322

theorem aux_lem_12051 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (e : ℕ) : A.B.toAuxStruct53.AuxNs457 (E.aux_decl_973 e) :=
  (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2

theorem aux_lem_1375 (F : Type) [Field F] (e : ℕ) : aux_sym_9362 F (AuxNs4651.ev 0 e) = aux_sym_8762 ((0 : F), 1) e := by
  ext k i
  simp [aux_sym_8762]

theorem aux_eq_lem_15180 (F : Type) [Field F] (e : ℕ) : aux_sym_9362 F (AuxNs4651.aux_decl_1022 e) = auxDef_4167 (1 : F) 0 e := by
  ext i j
  simp [auxDef_4167]

theorem aux_lem_1089 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (h₀ : E.aux_sym_10349 (0, 1)) (e : ℕ) :
    E.aux_decl_973 (e + 1) ⊓ (⊥ : A.M.Sub Unit).aux_sym_254 (aux_sym_9362 A.F (AuxNs4651.ev 0 (e + 1))) =
      (E.aux_decl_973 e).map (aux_sym_9362 A.F (AuxNs4651.aux_decl_1022 e)) := by
  have off : E.aux_sym_10349 (0, -1) := ⟨by simp, fun v => by simpa [AuxStruct29.aux_sym_378] using h₀.2 v⟩
  rw [aux_lem_1375, aux_eq_lem_15180, aux_eq_lem_10214 (by simp), neg_zero, ← E.aux_eq_lem_15587 off e, AuxStruct26.Sub.aux_eq_lem_36,
    inf_comm]

theorem aux_lem_23776 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (h₀ : E.aux_sym_10349 (0, 1)) (e : ℕ) :
    (E.aux_decl_973 (e + 1)).map (aux_sym_9362 A.F (AuxNs4651.ev 0 (e + 1))) = (E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e) := by
  have hidx : E.aux_sym_204 ((E.aux_sym_5734 : ℝ) - e) = e + 1 := by
    show ((E.aux_sym_5734 : ℤ) - ⌈(E.aux_sym_5734 : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.aux_sym_5734 : ℝ) - e⌉ = (E.aux_sym_5734 : ℤ) - e := by
      rw [show (E.aux_sym_5734 : ℝ) - e = (((E.aux_sym_5734 : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.aux_eq_lem_9223 h₀, hidx, aux_lem_1375]

end AuxNs3322

open AuxNs3322 in
theorem aux_lem_33182 : ∀ (_ : auxDef_4492) (_ : AuxNs3333), AuxNs3322 := by
  intro h_step_30335 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1))).toReal * Real.log ℓ ≤
      A.B.aux_sym_358 (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (AuxNs4651.ev 0 (e + 1)) _ (aux_lem_12051 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := h_step_30335 A _ (aux_lem_12051 A E (e + 1))
  have h₂ := hMul A _ (aux_lem_12051 A E e)
  rw [aux_lem_1089 A E h₀, aux_lem_23776 A E h₀] at h₁
  have h₄ : aux_sym_9945 (e + 1 + 1) ≤ aux_sym_9945 (2 * e + 2) := aux_lem_27594 (by omega)
  have h₅ : aux_sym_9945 (2 * e + 1) ≤ aux_sym_9945 (2 * e + 2) := aux_lem_27594 (by omega)
  unfold AuxStruct6.aux_sym_377
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
