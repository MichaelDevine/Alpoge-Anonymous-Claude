import Proofs.NumberField.NumberFieldMatrixFinrankEq3

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

section h_step_35990
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem aux_eq_lem_12290 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    aux_decl_46 b (aux_sym_10991 𝔽 f) = aux_sym_10991 ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [aux_decl_46, aux_sym_10991, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end h_step_35990

namespace AuxNs1018
variable {T T' : aux_sym_223} {n : Type} [Fintype n] [DecidableEq n] (h : AuxNs1018 T T' n) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_iff_lem_1887 (S : T'.Sub ι) : T'.AuxNs94 S ↔ T.AuxNs94 (h.e ι S) := by
  unfold aux_sym_223.AuxNs94
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.aux_sym_9569, ← h.aux_sym_9569, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem card_eq_lem_111 (S : T'.Sub ι) : T.aux_sym_332 (h.e ι S) = Fintype.card n * T'.aux_sym_332 S := by
  unfold aux_sym_223.aux_sym_332
  rw [← h.o ι, ← h.aux_sym_9569, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem aux_lem_13515 {ℓ : ℕ} (hT : T.AuxNs4 ℓ) : T'.AuxNs4 ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, matrix_lem_101, h.aux_sym_9569]
  exact hT _ ((h.mem S).1 hS) q hq

theorem aux_lem_7366 (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.aux_sym_6126 S') = (h.e ι S).aux_sym_254 (aux_sym_10991 ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').aux_sym_254 (aux_sym_10991 ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [AuxStruct26.Sub.aux_eq_lem_12568, (h.e _).map_inf, h.comap, h.comap, aux_eq_lem_13540, aux_eq_lem_13540]

theorem aux_eq_lem_11988 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [AuxStruct26.Sub.aux_eq_lem_16223] using h.o Unit

end AuxNs1018

namespace AuxNs4089
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽} {M : aux_sym_3844.{0} ℚ}
  {N : aux_sym_3844.{0} 𝔽} (st : AuxNs4089 b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_lem_7366 (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.aux_sym_6126 S') = (st.e ι S).aux_sym_254 (aux_sym_10991 ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').aux_sym_254 (aux_sym_10991 ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [AuxStruct26.Sub.aux_eq_lem_12568, map_inf, st.comap, st.comap, aux_eq_lem_12290, aux_eq_lem_12290]

theorem eq_of_matrix_lem_706 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (aux_sym_9362 𝔽 t)) = (st.e ι S).map (aux_sym_9362 ℚ (matrixDef_199 n t)) := by
  rw [st.map, eq_of_matrix_lem_702]

theorem eq_of_matrix_lem_930 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.aux_sym_254 (aux_sym_9362 𝔽 t)) = (st.e κ S).aux_sym_254 (aux_sym_9362 ℚ (matrixDef_199 n t)) := by
  rw [st.comap, eq_of_matrix_lem_702]

end AuxNs4089

theorem matrix_eq_lem_203 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type} [Fintype ι] [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [AuxStruct26.Sub.eq_of_matrix_lem_4, eq_of_matrix_lem_88, aux_eq_lem_2299, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end aux_sym_5167.aux_sym_10058
