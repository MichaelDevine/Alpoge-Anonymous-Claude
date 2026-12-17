import Proofs.NumberField.NumberFieldMatrixFinrank17
import Proofs.Matrix.MatrixSubmoduleAlgHom5
import Proofs.Measure.MeasureMatrixFilter12

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : aux_sym_3844.{0} ℚ} {N : aux_sym_3844.{0} 𝔽}

private theorem matrix_eq_lem_199 {ι : Type} [DecidableEq ι] (a : 𝔽) :
    aux_decl_46 b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [aux_decl_46]
  · simp [aux_decl_46, h]

private theorem aux_lem_7946 {ι κ : Type} (f : κ → ι) :
    aux_decl_46 b (aux_sym_10991 𝔽 f) = aux_sym_10991 ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [aux_decl_46, aux_sym_10991]
    · simp [aux_decl_46, aux_sym_10991, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [aux_decl_46, aux_sym_10991, h]

private theorem matrix_le_lem_29 {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (AuxStruct26.Sub.aux_decl_151 fun _ : n => U).map (aux_decl_46 b (a • (1 : Matrix ι ι 𝔽))) ≤ AuxStruct26.Sub.aux_decl_151 fun _ : n => U := by
  rw [matrix_eq_lem_199]
  exact AuxNs6263.matrix_le_lem_32 _ U

omit [Algebra ℚ 𝔽] in
private theorem matrix_le_lem_46 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_12521, aux_sym_324]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem card_ne_zero_lem [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace AuxNs4089
variable (st : AuxNs4089 b M N) [Nonempty n]

omit [Nonempty n] in
private theorem aux_sym_10776 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (aux_decl_46 b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (matrix_le_lem_46 S a)

include st in
private theorem aux_iff_lem_1596 {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : aux_sym_3844.aux_sym_6360 (S ⊓ T) = aux_sym_3844.aux_sym_6360 S := by
    have e := congrArg aux_sym_3844.aux_sym_6360 (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.aux_sym_6360, st.aux_sym_6360] at e
    exact mul_left_cancel₀ (card_ne_zero_lem (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (aux_sym_3844.aux_sym_4351 lt).ne
  · exact inf_eq_left.1 eq

private theorem aux_sym_8880 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.aux_iff_lem_1596.1 h.le) (st.aux_iff_lem_1596.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem aux_eq_lem_4908 {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem aux_lem_9604 {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = AuxStruct26.Sub.aux_decl_151 fun _ : n => U := by
  classical exact st.aux_sym_1139 _ (matrix_le_lem_29 U)

omit [Nonempty n] in
private theorem aux_lem_83 (φ : M.toAuxStruct26.Hom M.toAuxStruct26) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.aux_sym_1139 _ fun a => ?_
  rw [← φ.aux_sym_2216]
  exact φ.mono (st.aux_sym_10776 S a)

private def aux_sym_383 (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (AuxStruct26.Sub.aux_decl_151 fun _ : n => U)
  monotone' U V h := st.aux_iff_lem_1596.1 (by
    rw [st.aux_eq_lem_4908 (st.aux_lem_9604 U), st.aux_eq_lem_4908 (st.aux_lem_9604 V)]
    exact AuxStruct26.Sub.aux_le_lem_84 fun _ => h)

private theorem aux_eq_lem_3426 {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.aux_sym_383 ι U) = AuxStruct26.Sub.aux_decl_151 fun _ : n => U :=
  st.aux_eq_lem_4908 (st.aux_lem_9604 U)

private def auxDef_2859 (φ : M.toAuxStruct26.Hom M.toAuxStruct26) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem aux_eq_lem_7546 (φ : M.toAuxStruct26.Hom M.toAuxStruct26) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.auxDef_2859 φ ι S) = φ.app _ (st.e ι S) :=
  st.aux_eq_lem_4908 (st.aux_lem_83 φ S)

private def aux_sym_166 (φ : M.toAuxStruct26.Hom M.toAuxStruct26) : N.toAuxStruct26.Hom N.toAuxStruct26 where
  app ι _ :=
    { toFun := st.auxDef_2859 φ ι
      map_sup' := fun S T => st.aux_sym_8880 (by simp only [map_sup, aux_eq_lem_7546])
      map_inf' := fun S T => st.aux_sym_8880 (by simp only [map_inf, aux_eq_lem_7546])
      map_top' := st.aux_sym_8880 (by simp only [map_top, aux_eq_lem_7546])
      map_bot' := st.aux_sym_8880 (by simp only [map_bot, aux_eq_lem_7546]) }
  aux_sym_2216 t S := st.aux_sym_8880 (by
    show st.e _ (st.auxDef_2859 φ _ (S.map t)) = st.e _ ((st.auxDef_2859 φ _ S).map t)
    simp only [st.map, aux_eq_lem_7546, φ.aux_sym_2216])
  matrix_fld_24 t S := st.aux_sym_8880 (by
    show st.e _ (st.auxDef_2859 φ _ (S.aux_sym_254 t)) = st.e _ ((st.auxDef_2859 φ _ S).aux_sym_254 t)
    simp only [st.comap, aux_eq_lem_7546, φ.matrix_fld_24])

private theorem aux_eq_lem_16628 (φ : M.toAuxStruct26.Hom M.toAuxStruct26) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.aux_sym_166 φ).app ι S) = φ.app _ (st.e ι S) :=
  st.aux_eq_lem_7546 φ S

private def auxDef_139 {G : Type} [Group G] (a : AuxStruct26.AuxStruct247 G M.toAuxStruct26)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 ((a.hom g).app ι S) = aux_sym_3844.aux_sym_6360 S) : aux_sym_3844.AuxStruct247 G N where
  hom g := st.aux_sym_166 (a.hom g)
  one ι _ S := st.aux_sym_8880 (by rw [aux_eq_lem_16628, a.one])
  mul g h ι _ S := st.aux_sym_8880 (by simp only [aux_eq_lem_16628, a.mul])
  aux_sym_6360 g ι _ S := mul_left_cancel₀ (card_ne_zero_lem (n := n)) (by rw [← st.aux_sym_6360, ← st.aux_sym_6360, aux_eq_lem_16628, hlg])

private theorem aux_lem_14132 {ι : Type} [Fintype ι] (U : M.Sub ι) : aux_sym_3844.aux_sym_6360 (st.aux_sym_383 ι U) = aux_sym_3844.aux_sym_6360 U := by
  refine mul_left_cancel₀ (card_ne_zero_lem (n := n)) ?_
  rw [← st.aux_sym_6360, aux_eq_lem_3426, aux_sym_3844.sum_eq_lem_443]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem aux_eq_lem_16 {ι : Type} [Fintype ι] : st.aux_sym_383 ι ⊤ = ⊤ :=
  st.aux_sym_8880 (by rw [aux_eq_lem_3426, AuxStruct26.Sub.aux_eq_lem_347, map_top])

private theorem aux_eq_lem_3833 {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.aux_sym_383 ι (U ⊓ V) = st.aux_sym_383 ι U ⊓ st.aux_sym_383 ι V :=
  st.aux_sym_8880 (by rw [map_inf (st.e ι), aux_eq_lem_3426, aux_eq_lem_3426, aux_eq_lem_3426]; exact AuxStruct26.Sub.aux_eq_lem_2226 (fun _ => U) fun _ => V)

private theorem aux_eq_lem_12092 {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (AuxStruct26.Sub.aux_decl_151 fun i => st.aux_sym_383 Unit (U i)) = AuxStruct26.Sub.aux_decl_151 fun _ : n => AuxStruct26.Sub.aux_decl_151 U := by
  rw [AuxStruct26.Sub.aux_eq_lem_78, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.aux_eq_lem_3426, aux_lem_7946]
  refine AuxStruct26.Sub.ext fun x => ?_
  simp only [AuxStruct26.Sub.eq_of_finset_lem_127, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_sym_46, Function.comp_apply]
  exact forall_comm

private theorem card_i_sup_of_matrix_lem_2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽) (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * aux_sym_3844.aux_sym_6360 (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) (st.aux_sym_383 Unit (U i))) =
      aux_sym_3844.aux_sym_6360 (⨆ p : κ × n, AuxStruct26.Sub.aux_sym_139 (fun r => aux_decl_46 b v r p) (U p.1)) := by
  rw [aux_sym_3844.matrix_i_sup_lem, ← st.aux_sym_6360, st.map, st.aux_eq_lem_12092]
  exact congrArg aux_sym_3844.aux_sym_6360 (AuxNs6263.matrix_i_sup_lem_4 b v U)

private theorem aux_decl_333 (A : AuxStruct53 ℚ) (st : AuxNs4089 b A.M N) :
    A.AuxNs293 N (st.aux_sym_383 Unit) (st.auxDef_139 A.act A.fld_1840) where
  aux_sym_6360 := st.aux_lem_14132
  top := st.aux_eq_lem_16
  act g S := st.aux_sym_8880 (by
    show st.e _ ((st.aux_sym_166 (A.act.hom g)).app Unit (st.aux_sym_383 Unit S)) = _
    rw [aux_eq_lem_16628, aux_eq_lem_3426, aux_eq_lem_3426, AuxStruct26.Hom.aux_eq_lem_11568])
  pair _ _ _ _ a a' := by
    rw [← aux_eq_lem_3833, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, aux_lem_14132]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (card_ne_zero_lem (n := n)) (by
    rw [st.card_i_sup_of_matrix_lem_2, st.card_i_sup_of_matrix_lem_2]
    exact A.power c (aux_decl_46 b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end AuxNs4089
end Stable

theorem aux_lem_22191 : numberFieldFinrankDef_26 := by
  intro aux_sym_940 A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := aux_sym_940 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (AuxNs4089.aux_decl_333 A st).aux_decl_200
           st := st
           act := fun g _ _ S => st.aux_eq_lem_16628 (A.act.hom g) S
           ext := st.aux_sym_383
           aux_sym_2495 := fun _ _ U => st.aux_eq_lem_3426 U
           step := fun _ _ => rfl }⟩

end aux_sym_5167.aux_sym_10058
