module

public import Proofs.Measure.MeasureMatrixNnreal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2672
open aux_sym_10020 AuxNs1060 AuxStruct26.Sub aux_sym_3844
universe u

variable {K : Type} [Field K] {M M' : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem aux_le_lem_2984 (w : ρ → K) (Z U : M.Sub Unit) : aux_sym_139 w (Z ⊓ U) ≤ Z.pow ρ ⊓ aux_sym_139 w U := by
  refine le_inf ?_ (aux_lem_25864 w inf_le_right)
  have h := le_of_matrix_lem_94 (Matrix.of fun j (_ : Unit) => w j) Z
  rw [aux_eq_lem_16223] at h
  exact (aux_lem_25864 w inf_le_left).trans h

theorem card_eq_lem_96 (z : M.F) : (auxDef_12351 ρ z).aux_sym_181 = Fintype.card ρ * z.aux_sym_181 := by
  rw [aux_sym_6440.integral_lt_lem_2, aux_sym_6440.integral_lt_lem_2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [aux_eq_lem_8829, aux_eq_lem_4150, aux_lem_27474, aux_sym_3844.aux_eq_lem_7075, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring

theorem aux_le_lem_3989 [DecidableEq ρ] (aux_sym_6589 : matrixDef_298 v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (auxDef_11958 aux_sym_6589 (fun i => z ⊞₂ y i) β).step b ≤ (auxDef_12351 ρ z ⊞₂ auxDef_11958 aux_sym_6589 y β).step b := by
  rw [aux_sym_6440.aux_lem_27740]
  refine le_iInf₂ fun c hc => (aux_iff_lem_562 aux_sym_6589).2 fun i => ?_
  have split : (z ⊞₂ y i).step (b - β i) ≤ ⨆ a, z.step a ⊓ (y i).step (c - β i - a) := by
    rw [aux_sym_6440.aux_lem_27740]
    exact iInf₂_le (c - β i) (sub_lt_sub_right (Set.mem_Iio.1 hc) (β i))
  refine (aux_lem_25864 _ split).trans ((aux_sym_3844.i_sup_eq_of_matrix_lem _ _).trans_le (iSup_mono fun a => ?_))
  refine (aux_le_lem_2984 _ _ _).trans (inf_le_inf_left _ ?_)
  rw [sub_right_comm]
  exact (aux_iff_lem_562 aux_sym_6589).1 le_rfl i

omit [Fintype κ] in
theorem aux_le_lem_8423 (d : AuxStruct334 M M') (U : κ → M.Sub Unit) :
    matrixISupDef_2 v (fun i => d.aux_sym_8744 Unit (U i)) ≤ d.aux_sym_8744 ρ (matrixISupDef_2 v U) :=
  le_of_matrix_lem_25 fun i => (d.map_le _ (U i)).trans ((d.aux_sym_8744 ρ).mono (le_of_matrix_lem_167 v U i))

omit [Fintype κ] in
theorem aux_le_lem_6535 (d : AuxStruct334 M M') (U : κ → M.Sub Unit) :
    aux_sym_6360 (matrixISupDef_2 v fun i => d.aux_sym_8744 Unit (U i)) ≤ aux_sym_6360 (matrixISupDef_2 v U) :=
  (aux_le_lem_1915 (aux_le_lem_8423 d U)).trans_eq (d.aux_sym_6370 ρ _)

theorem le_of_matrix_lem_9 {ι : Type} [Fintype ι] (C : M.AuxNs3039) {t : Matrix ρ ι K}
    (aux_sym_1139 : ∀ N : aux_sym_3844.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.auxDef_13070 ρ (S.map t) ≤ (C.auxDef_13070 ι S).map t := by
  obtain ⟨φ, -, hφ⟩ := C.aux_eq_lem_13248
  rw [← hφ, ← hφ]
  refine (φ.mono ((AuxStruct26.aux_iff_lem_490.2 fun j => ?_).trans_eq (AuxStruct26.eq_of_matrix_lem_442 t _))).trans_eq (φ.aux_sym_2216 t _)
  rcases h j.castSucc with hj | hj
  · have top : auxDef_14174 (C.aux_lem_13978 j) ι S = ⊤ := by
      rw [← top_le_iff, ← aux_eq_lem_11935 (C.aux_lem_13978 j) ι, aux_iff_lem_315, top_inf_eq]
      exact le_sup_of_le_left (le_inf hj le_rfl)
    exact le_top.trans_eq ((aux_sym_1139 _).symm.trans (by rw [top]))
  · exact (eq_of_matrix_lem_115 _ t hj).le

theorem aux_eq_lem_9182 [DecidableEq ρ] (aux_sym_6589 : matrixDef_298 v) (C : M.AuxNs3039) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    aux_sym_6360 (matrixISupDef_2 v fun i => C.auxDef_13070 Unit (U i)) = aux_sym_6360 (matrixISupDef_2 v U) := by
  refine le_antisymm (aux_le_lem_6535 C.aux_sym_10573 U) ((C.aux_sym_10573.aux_sym_6370 ρ _).ge.trans (aux_le_lem_1915 ?_))
  have image : ∀ {N : aux_sym_3844.{u} K} (V : κ → N.Sub Unit),
      matrixISupDef_2 v V = (AuxStruct26.Sub.aux_decl_151 V).map (Matrix.of fun j (p : Unit × κ) => (v j p.2 : K)) :=
    fun V => matrix_i_sup_lem (aux_sym_9362 K v) V
  have pow : ∀ c : M.Sub Unit, c.pow (Unit × κ) = AuxStruct26.Sub.aux_decl_151 fun _ => c := fun c =>
    AuxStruct26.Sub.ext fun x => by
      rw [aux_lem_614, aux_sym_46]
      exact ⟨fun hx i => hx ((), i), fun hx p => hx p.2⟩
  rw [image, image]
  refine (le_of_matrix_lem_9 C (fun N => ?_) fun j => ?_).trans_eq (congrArg _ (C.aux_sym_10573.aux_eq_lem_14087 U))
  · rw [← aux_eq_lem_347, ← image]
    exact eq_of_matrix_lem_551 aux_sym_6589
  · rw [pow]
    exact (h j).imp aux_le_lem_84 aux_le_lem_84

theorem card_le_lem_154 [DecidableEq ρ] (aux_sym_6589 : matrixDef_298 v) (C : M.AuxNs3039) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    aux_sym_6360 (matrixISupDef_2 v U) - aux_sym_6360 (matrixISupDef_2 v fun i => C.auxDef_13070 Unit (U i)) ≤ Fintype.card κ * (aux_sym_6360 A - aux_sym_6360 B) := by
  have up : aux_sym_6360 (matrixISupDef_2 v U) - aux_sym_6360 (matrixISupDef_2 v fun _ => B) ≤ Fintype.card κ * (aux_sym_6360 A - aux_sym_6360 B) := by
    refine (sum_le_of_matrix_lem_8 v U _ hB).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => sub_le_sub_right (aux_le_lem_1915 (hA i)) _
  have keep := aux_eq_lem_9182 aux_sym_6589 C (U := fun _ => B) fun j => (h j).imp (fun l _ => l) fun l _ => l
  have low : aux_sym_6360 (matrixISupDef_2 v fun _ => C.auxDef_13070 Unit B) ≤ aux_sym_6360 (matrixISupDef_2 v fun i => C.auxDef_13070 Unit (U i)) :=
    aux_le_lem_1915 (mono_of_matrix_lem_2 v fun i => (C.auxDef_13070 Unit).mono (hB i))
  linarith

end aux_sym_4249.AuxNs2672
