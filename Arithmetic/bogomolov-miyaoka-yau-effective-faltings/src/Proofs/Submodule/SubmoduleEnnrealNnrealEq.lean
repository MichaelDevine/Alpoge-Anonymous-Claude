import Proofs.NumberField.NumberFieldMatrixFinrank17

open aux_sym_4249
open scoped ENNReal

namespace aux_sym_5167.aux_sym_10058

private theorem aux_eq_lem_13540 {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixDef_199 n (aux_sym_10991 ℤ f) = aux_sym_10991 ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i = f k <;> simp [matrixDef_199, aux_sym_10991, Prod.ext_iff, hj, hi, eq_comm]

private theorem aux_lem_32592 {M : AuxStruct26 ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.aux_sym_254 (matrixDef_199 n (aux_sym_10991 ℤ Sum.inl)) ⊓ Y.aux_sym_254 (matrixDef_199 n (aux_sym_10991 ℤ Sum.inr)) =
      (X.aux_sym_6126 Y).map (aux_sym_10991 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [aux_eq_lem_13540, aux_eq_lem_13540]
  ext y
  simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_iff_lem_1537, AuxStruct26.Sub.aux_iff_lem_1132]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : aux_sym_223} {n : Type} [Fintype n] [DecidableEq n] (h : AuxNs1018 T T' n) (a : T.AuxStruct247 (aux_sym_4202 aux_sym_247))

private def auxDef_14077 (g : aux_sym_4202 aux_sym_247) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem aux_eq_lem_9864 (g : aux_sym_4202 aux_sym_247) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (auxDef_14077 h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem aux_lem_7366 {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.aux_sym_6126 B) = ((h.e ι S).aux_sym_6126 (h.e κ B)).map (aux_sym_10991 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [AuxStruct26.Sub.aux_eq_lem_12568, OrderIso.map_inf, h.comap, h.comap, aux_lem_32592]

end Power

theorem aux_lem_15010 : auxDef_1446 := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := auxDef_14077 h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, aux_sym_1331 := ?_,
    aux_sym_6126 := ?_, aux_sym_9569 := ?_ }, fun g ι _ S => aux_eq_lem_9864 h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [aux_eq_lem_9864]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [aux_eq_lem_9864, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [aux_eq_lem_9864]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (auxDef_14077 h a g S) (auxDef_14077 h a g S')
    rw [aux_eq_lem_9864, aux_eq_lem_9864, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [aux_eq_lem_9864, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [aux_eq_lem_9864, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [aux_eq_lem_9864, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [aux_eq_lem_9864, OrderIso.map_inf, h.comap]
    exact a.aux_sym_1331 g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [aux_eq_lem_9864, aux_lem_7366]
    rw [a.map g _ _ (T.fld_1739 _ (hC hS) _ (hC hB)), a.aux_sym_6126 g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [aux_eq_lem_9864, h.aux_sym_9569]
    exact a.aux_sym_9569 g t _ (hC hS)

end aux_sym_5167.aux_sym_10058
