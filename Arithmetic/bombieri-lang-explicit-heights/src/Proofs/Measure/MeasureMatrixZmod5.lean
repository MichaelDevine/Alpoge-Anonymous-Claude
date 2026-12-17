module

public import Proofs.Prime.PrimeNnrealFinset2
public import Proofs.Measure.MeasureIntegrableIntegral46
import Proofs.Measure.MeasureMatrixZmodEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs4970
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, aux_sym_5591 p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l')
  (T : ∀ l : Λ, AuxNs218 D n η l)
include h hd

omit h hd in
private def aux_sym_5969 [NeZero p] (h : AuxNs5211 p η Λ) (hp : 3 ≤ p) : AuxNs1114 W n η Λ where
  comb := aux_sym_113 T
  aux_sym_10549 _ a b hE := aux_eq_lem_7198 T h hE a b
  aux_sym_9718 E t a _ := by
    rw [aux_sym_113, aux_sym_113, aux_sym_670]
    exact aux_eq_lem_11186 fun α _ => aux_sym_9718 T t _ _
  gram _ a b hE := sum_of_nnreal_lem_7 T h hE a b
  sub _ i _ hE ha := eq_of_nnreal_lem_283 T h hE i ha
  aux_sym_2144 E a g hE := by
    rw [aux_sym_113, eq_of_finset_lem_52]
    exact aux_eq_lem_11186 fun α _ => (of_nnreal_lem_337 T h _).eqv g _ ((aux_iff_lem_1763.1 hE).1 α)
  aux_sym_606 _ _ _ _ _ e := aux_eq_lem_11186 fun α _ => eq_of_zmod_nnreal_lem_37 T _ (e α)
  aux_sym_4519 _ a _ _ β χ i e hE ha := zmod_lem_109 T h hE a β χ i e ha
  zmod_fld_5 E Z κ a ϱ hE ind ha := by
    rw [eq_of_zmod_nnreal_lem_22, eq_of_zmod_nnreal_lem_22]
    exact eq_of_nnreal_lem_301 (of_nnreal_lem_337 T h _).eqv (of_nnreal_sum_lem T h _ ha) hE ind κ
  mass E a hE := by rw [eq_of_zmod_nnreal_lem_22, sum_eq_of_nnreal_lem_5 T hE h]
  zmod_fld_6 E Z a hE ind := by
    have x := aux_lem_25958 hE h (aux_mem_lem_47 T E fun q => a ((), q))
    have prod := dist_eq_lem_155 ind x.1 (aux_lem_13361 hE.1) (aux_lem_25958 hE h ((aux_lem_1612 T hE h).box _ (aux_mem_lem_47 T E _) _
      (aux_lem_533 T E))).1 x.2 (aux_sym_9660 hE.1) (aux_lem_5172 Z).1.zero (aux_sym_9660 ind.2.1)
    rw [eq_of_zmod_nnreal_lem_22, (aux_sym_9780 ind).1, ← sum_eq_of_nnreal_lem_5 T hE h fun q => a ((), q)]
    simpa using prod.2.1
  aux_sym_778 _ _ _ _ := AuxStruct53.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := of_nnreal_lem_284 T h hE ind a b hy.2 hy'.2
  pos E Z a y hE aux_sym_5944 hy := by
    rw [eq_of_zmod_nnreal_lem_22]
    exact aux_le_lem_4315 (of_nnreal_lem_337 T h _) (of_nnreal_lem_223 T h _) hE (hy.2.aux_lem_32935 aux_sym_5944)
  moment _ a k hE := aux_lem_18253 T h hE hp a k
  aux_sym_2000 E E' a ϱ hE h_step_42058 ha := by
    rw [eq_of_zmod_nnreal_lem_22, eq_of_zmod_nnreal_lem_22]
    simpa using AuxNs462 (of_nnreal_lem_337 T h _).eqv (aux_sym_85.1 (of_nnreal_sum_lem T h _ ha)) hE h_step_42058
  mean _ a hE := (of_nnreal_lem_335 T h hE a).1.aux_sym_181
  unit _ _ β hE := aux_eq_lem_11186 fun α _ => eq_of_zmod_nnreal_lem_54 T _ (β α) ((aux_iff_lem_1763.1 hE).1 α)

omit h hd in
private theorem aux_lem_7061 [NeZero p] (h : AuxNs5211 p η Λ) (hp : 3 ≤ p) (l : Λ) (j : Fin n) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    (aux_sym_5969 T h hp).AuxNs3026 l j E₁ E₂ s = aux_sym_5829 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s := by
  classical
  have line := (aux_lem_14401 hE s).1
  obtain ⟨h₁, h₂, -⟩ := aux_sym_3104.1 line
  have two : AuxNs2909 fun ω α => ![aux_sym_4010 E₁ E₂ s, aux_sym_8286 E₁ E₂ s] α ω := by
    convert line.comp (aux_lem_18682 (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  have e : (aux_sym_5969 T h hp).AuxNs3026 l j E₁ E₂ s = aux_sym_113 T ![aux_sym_4010 E₁ E₂ s, aux_sym_8286 E₁ E₂ s]
      fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0 := by cases s <;> rfl
  rw [e, of_nnreal_lem_101 T h two zero_ne_one, show (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ by decide, aux_sym_8059,
    aux_sym_4274, aux_sym_5829, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1
  · rw [aux_lem_3686 T h₁ h (l, j) fun q hq => ite_eq_right fun e => hq (Prod.ext e.1 (Fin.ext e.2))]
    simp
  · obtain ⟨_ | m, hm⟩ := j
    · rw [(T l).aux_sym_478, ← aux_sym_6338 T]
      simp only [Fin.val_one, Nat.succ_ne_zero, and_false, ite_false]
      rfl
    · rw [aux_lem_3686 T h₂ h (l, ⟨m, by omega⟩) fun q hq => ite_eq_right fun e =>
        hq (Prod.ext e.1 (Fin.ext (Nat.succ_injective e.2)))]
      simp

omit h hd in
private theorem aux_lem_21773 [NeZero p] (h : AuxNs5211 p η Λ) (hp : 3 ≤ p) : (aux_sym_5969 T h hp).zmodDistNnrealDef_4 := by
  intro l j E₁ E₂ N s hE hN
  have par := h.par l l.2
  have aux_sym_3434 : 0 ≤ lo η l := mul_nonneg (by linarith [par.aux_sym_1247]) (by linarith [par.aux_sym_2271])
  have card : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
  have h_step_30047 := (T l).aux_sym_4599 j j.2 1 le_rfl N E₁ E₂ s hE (by
    rw [NNReal.coe_one]; linarith [par.aux_sym_5122.2.2, par.aux_sym_2271])
  have one : aux_sym_4646 ((T l).G j) ((T l).G (j + 1)) 1 = (T l).G (j + 1) := funext fun E => by simp [aux_sym_4646]
  obtain ⟨h₁, h₂, ind⟩ := aux_sym_3104.1 (aux_lem_14401 hE s).1
  have top := (T l).aux_sym_10068 (j + 1) j.2
  have low := (T l).aux_sym_10068 j j.2.le
  have norm : aux_sym_2804 (aux_sym_5829 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s) ^ 2 = (2 * j + 1) * aux_sym_197 η := by
    rw [aux_sym_5829, aux_eq_lem_15214, aux_eq_zero_lem_338 ind (top.aux_sym_3123 _ h₁) (top.eqv.aux_sym_35 h₁) (low.eqv.aux_sym_35 h₂),
      ((T l).aux_sym_3703 _ j.2 _ h₁).2, ((T l).aux_sym_3703 _ j.2.le _ h₂).2]
    push_cast
    ring
  simp only [one, aux_eq_lem_14871, mul_pow, norm, Real.coe_toNNReal _ aux_sym_3434, NNReal.coe_one, mul_one, smul_smul] at h_step_30047
  simp only [aux_lem_7061 T h hp l j hE]
  exact ⟨h_step_30047.1.trans (by ring), h_step_30047.2.1⟩

set_option linter.unusedVariables false in
open Classical in
theorem aux_eq_lem_6238 [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) : ∃ 𝒥 : AuxNs1114 W n η Λ, 𝒥.zmodDistNnrealDef_4 ∧
    ∀ (l : Λ) (j : Fin n) E, AuxNs2909 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  refine ⟨aux_sym_5969 T ⟨h, hd⟩ (by omega), aux_lem_21773 T _ _, fun l j E hE => ?_⟩
  simp only [aux_sym_5969]
  rw [eq_of_zmod_nnreal_lem_22, aux_lem_3686 T hE ⟨h, hd⟩ (l, j) fun q hq => ite_eq_right hq, ite_eq_left rfl, one_smul]

end aux_sym_4249.aux_sym_1256
