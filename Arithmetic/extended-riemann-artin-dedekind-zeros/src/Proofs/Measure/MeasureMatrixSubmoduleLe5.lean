module
public import Proofs.Measure.MeasureMatrixNnreal2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2672
open aux_sym_10020 AuxNs1060 AuxStruct26.Sub aux_sym_3844
universe u

variable {K : Type} [Field K] {M M' : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem aux_le_lem_2984 (w : ρ → K) (Z U : M.Sub Unit) : aux_sym_139 w (Z ⊓ U) ≤ Z.pow ρ ⊓ aux_sym_139 w U := by
  have aux_sym_5944 : aux_sym_139 w Z ≤ Z.pow ρ := by
    have := AuxStruct26.Sub.le_of_matrix_lem_94 (M := M.toAuxStruct26) (Matrix.of fun i (_ : Unit) => w i) Z
    rwa [AuxStruct26.Sub.aux_eq_lem_16223] at this
  exact le_inf ((aux_lem_25864 w inf_le_left).trans aux_sym_5944) (aux_lem_25864 w inf_le_right)

theorem card_eq_lem_96 (z : M.F) : (auxDef_12351 ρ z).aux_sym_181 = Fintype.card ρ * z.aux_sym_181 := by
  rw [aux_sym_6440.integral_lt_lem_2, aux_sym_6440.integral_lt_lem_2, ← integral_const_mul]
  congr 1 with a
  simp only [aux_eq_lem_8829, aux_eq_lem_4150, aux_lem_27474, aux_sym_3844.aux_eq_lem_7075, Fintype.card_unit, Nat.cast_one]
  split_ifs <;> ring

theorem aux_le_lem_3989 [DecidableEq ρ] (aux_sym_6589 : matrixDef_298 v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (auxDef_11958 aux_sym_6589 (fun i => z ⊞₂ y i) β).step b ≤ (auxDef_12351 ρ z ⊞₂ auxDef_11958 aux_sym_6589 y β).step b := by
  rw [aux_eq_lem_1152]
  refine le_of_matrix_lem_25 fun i => ?_
  rw [aux_sym_6440.aux_lem_27740, aux_sym_6440.aux_lem_27740]
  refine le_iInf₂ fun b' hb' => ?_
  have hc : b' - β i ∈ Set.Iio (b - β i) := sub_lt_sub_right hb' _
  refine (aux_lem_25864 _ (iInf₂_le _ hc)).trans ?_
  show AuxStruct26.Sub.map _ (⨆ a, _) ≤ _
  rw [aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_le fun a => le_iSup_of_le a ((aux_le_lem_2984 _ _ _).trans (inf_le_inf le_rfl ?_))
  rw [aux_eq_lem_1152]
  convert le_of_matrix_lem_167 v (fun k => (y k).step (b' - a - β k)) i using 3
  ring

private theorem aux_le_lem_4663 {ι : Type} [Fintype ι] (C : M.AuxNs3039) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) (T : M.Sub ι) :
    C.auxDef_13070 ι (S ⊔ T) ≤ C.auxDef_13070 ι S ⊔ C.auxDef_13070 ι T := by
  have aux_sym_2433 : ∀ j : Fin C.n, (S ⊔ T) ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤
      (S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι) ⊔ (T ⊓ (C.c j.castSucc).pow ι ⊔ (C.c
          j.succ).pow ι) := by
    intro j
    refine sup_le ?_ (le_sup_right.trans le_sup_left)
    rcases h j.castSucc with hj | hj
    · exact le_sup_of_le_left (le_sup_of_le_left (inf_le_right.trans (le_inf hj le_rfl)))
    · rw [sup_inf_assoc_of_le T hj]
      exact sup_le_sup (le_sup_of_le_left (le_inf le_rfl hj)) le_sup_left
  refine AuxStruct328.aux_lem_239.1 ?_
  refine le_of_le_of_eq ?_ (AuxStruct328.aux_eq_lem_137 _ _).symm
  refine AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => ?_
  have := fun j => Submodule.mem_sup.1 (AuxStruct26.Sub.aux_iff_lem_16.1 (aux_sym_2433 j) ((C.aux_iff_lem_1035 _ x).1 hx j))
  choose a ha b hb hab using this
  refine Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, (C.aux_iff_lem_1035 S _).2 ha,
    fun p => b p.2.2 p.1, (C.aux_iff_lem_1035 T _).2 hb, funext fun p => ?_⟩
  obtain ⟨i, u, j⟩ := p
  cases u
  exact congrFun (hab j) i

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
  have h_step_19298 : ∀ {μ : Type} [Fintype μ] (A : M.Sub μ), aux_sym_6360 (C.auxDef_13070 μ
      A) = aux_sym_6360 A := fun A => C.aux_sym_10573.aux_sym_6370 _ A
  have aux_sym_5763 : ∀ {N : aux_sym_3844.{u} K} {A B : N.Sub ρ}, A ≤ B → aux_sym_6360 B ≤ aux_sym_6360 A → A = B :=
    fun l e => eq_of_le_of_not_lt l fun hlt => (aux_sym_4351 hlt).not_ge e
  have ker : ∀ N : aux_sym_3844.{u} K,
      aux_sym_6360 ((⊥ : N.Sub ρ).aux_sym_254 t) = Fintype.card ι * N.aux_sym_127 - Fintype.card ρ * N.aux_sym_127 := by
    intro N
    have := aux_sym_3844.eq_of_matrix_lem_354 t (⊤ : N.Sub ι)
    rw [aux_sym_1139 N, top_inf_eq, aux_eq_lem_930, aux_eq_lem_930] at this
    linarith
  have hbot : C.auxDef_13070 ρ ⊥ = ⊥ := (aux_sym_5763 bot_le (by rw [h_step_19298, aux_eq_zero_lem_1398, aux_eq_zero_lem_1398])).symm
  have h_step_42243 : C.aux_sym_8744.aux_sym_127 = M.aux_sym_127 := by rw [aux_sym_3844.aux_sym_127, ← C.aux_sym_10573.aux_sym_6579 Unit]; exact h_step_19298 _
  have hY := AuxStruct26.Sub.aux_eq_lem_126 t S
  have h_step_8274 : ((S.map t).aux_sym_254 t).map t = S.map t := by rw [AuxStruct26.Sub.aux_eq_lem_36, aux_sym_1139 M, top_inf_eq]
  have h_step_5897 := aux_sym_3844.eq_of_matrix_lem_354 t ((S.map t).aux_sym_254 t)
  rw [h_step_8274, inf_eq_right.2 (le_sup_right.trans hY.ge)] at h_step_5897
  have h_step_5591 := aux_sym_3844.eq_of_matrix_lem_354 t (C.auxDef_13070 ι ((S.map t).aux_sym_254 t))
  have hi : aux_sym_6360 (C.auxDef_13070 ι ((S.map t).aux_sym_254 t) ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) ≤ aux_sym_6360 ((⊥ : C.aux_sym_8744.Sub ρ).aux_sym_254 t) :=
    aux_le_lem_1915 inf_le_right
  rw [ker, h_step_42243, ← ker M] at hi
  have hle : (C.auxDef_13070 ι ((S.map t).aux_sym_254 t)).map t ≤ C.auxDef_13070 ρ (S.map t) :=
    (C.le_of_matrix_lem_87 t _).trans_eq (by rw [h_step_8274])
  rw [← aux_sym_5763 hle (by rw [h_step_19298] at h_step_5591 ⊢; linarith), hY]
  have hK : C.auxDef_13070 ι ((⊥ : M.Sub ρ).aux_sym_254 t) ≤ (⊥ : C.aux_sym_8744.Sub ρ).aux_sym_254 t := by
    simpa [hbot] using C.le_of_matrix_lem_34 t (⊥ : M.Sub ρ)
  refine (AuxStruct26.Sub.aux_lem_91 t (aux_le_lem_4663 C h _)).trans ?_
  rw [AuxStruct26.Sub.of_matrix_lem_4]
  exact sup_le le_rfl ((AuxStruct26.Sub.aux_lem_91 t hK).trans ((AuxStruct26.Sub.le_of_matrix_lem_3 t ⊥).trans bot_le))

theorem aux_eq_lem_9182 [DecidableEq ρ] (aux_sym_6589 : matrixDef_298 v) (C : M.AuxNs3039) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    aux_sym_6360 (matrixISupDef_2 v fun i => C.auxDef_13070 Unit (U i)) = aux_sym_6360 (matrixISupDef_2 v U) := by
  refine le_antisymm (aux_le_lem_6535 C.aux_sym_10573 U) ?_
  have h_step_26873 : ∀ {N : aux_sym_3844.{u} K} (W : κ → N.Sub Unit),
      matrixISupDef_2 v W = (AuxStruct26.Sub.aux_decl_151 W).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
    fun W => matrix_i_sup_lem (Matrix.of fun k i => (v k i : K)) W
  have aux_sym_1139 : ∀ N : aux_sym_3844.{u} K,
      (⊤ : N.Sub (Unit × κ)).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 :
          K)) = ⊤ := fun N => by
    convert eq_of_matrix_lem_551 (M := N) aux_sym_6589 using 1
    rw [h_step_26873]
    exact congrArg _ AuxStruct26.Sub.aux_eq_lem_347.symm
  have hcomp : ∀ j, (C.c j).pow (Unit × κ) ≤ AuxStruct26.Sub.aux_decl_151 U ∨ AuxStruct26.Sub.aux_decl_151 U ≤ (C.c j).pow (Unit ×
      κ) := fun j =>
    (h j).imp (fun hj x hx => AuxStruct26.Sub.aux_sym_46.2 fun i => hj i (AuxStruct26.Sub.aux_lem_614.1 hx ((), i)))
      (fun hj x hx => AuxStruct26.Sub.aux_lem_614.2 fun p => hj p.2 (AuxStruct26.Sub.aux_sym_46.1 hx p.2))
  have hpi : C.auxDef_13070 (Unit × κ) (AuxStruct26.Sub.aux_decl_151 U) ≤ AuxStruct26.Sub.aux_decl_151 fun i => C.auxDef_13070 Unit (U i) := by
    rw [AuxStruct26.Sub.aux_eq_lem_78 (fun i => C.auxDef_13070 Unit (U i))]
    refine Finset.le_inf fun i _ => ((C.auxDef_13070 _).mono ?_).trans (C.le_of_matrix_lem_34 _ _)
    exact (AuxStruct26.Sub.aux_eq_lem_78 U).le.trans (Finset.inf_le (Finset.mem_univ i))
  rw [h_step_26873, h_step_26873]
  exact (C.aux_sym_10573.aux_sym_6370 ρ _).symm.le.trans
    ((aux_le_lem_1915 (le_of_matrix_lem_9 C aux_sym_1139 hcomp)).trans (aux_le_lem_1915 (AuxStruct26.Sub.aux_lem_91 _ hpi)))

theorem card_le_lem_154 [DecidableEq ρ] (aux_sym_6589 : matrixDef_298 v) (C : M.AuxNs3039) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    aux_sym_6360 (matrixISupDef_2 v U) - aux_sym_6360 (matrixISupDef_2 v fun i => C.auxDef_13070 Unit (U i)) ≤ Fintype.card κ * (aux_sym_6360 A - aux_sym_6360 B) := by
  have hconst := aux_eq_lem_9182 (v := v) aux_sym_6589 C (U := fun _ : κ => B)
    fun j => (h j).imp (fun l _ => l) (fun l _ => l)
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun i => aux_sym_6360 (U i) - aux_sym_6360 B) _
    fun i _ => sub_le_sub_right (aux_le_lem_1915 (hA i)) _
  rw [Finset.card_univ, nsmul_eq_mul] at hsum
  linarith [sum_le_of_matrix_lem_8 v U (fun _ => B) hB,
    aux_le_lem_1915 (mono_of_matrix_lem_2 v fun i => (C.auxDef_13070 Unit).mono (hB i))]

end aux_sym_4249.AuxNs2672
