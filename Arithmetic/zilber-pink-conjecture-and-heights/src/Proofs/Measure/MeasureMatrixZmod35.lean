module

public import Proofs.Prime.PrimeNnrealFinset4

public import Proofs.Measure.MeasureIntegrableIntegral104

import Proofs.Measure.MeasureMatrixZmodEq20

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
    have prod := dist_eq_lem_155 ind x.1 (aux_lem_13361 hE.1)
      (aux_lem_25958 hE h ((aux_lem_1612 T hE h).box _ (aux_mem_lem_47 T E _) _ (aux_lem_533 T E))).1 x.2
      (aux_sym_9660 hE.1) (aux_lem_5172 Z).1.zero (aux_sym_9660 ind.2.1)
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

omit [W.IsDense] h hd in
private theorem aux_eq_lem_4154 {n : ℕ} (x y : aux_sym_6687 W n) : aux_sym_4646 x y 1 = y := by
  funext E; simp [aux_sym_4646]

open Classical in
theorem aux_eq_lem_6238 [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) :
    ∃ 𝒥 : AuxNs1114 W n η Λ, 𝒥.zmodDistNnrealDef_4 ∧
    ∀ (l : Λ) (j : Fin n) E, AuxNs2909 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  have hw : AuxNs5211 p η Λ := ⟨h, hd⟩
  have hp3 : 3 ≤ p := by omega
  refine ⟨aux_sym_5969 T hw hp3, fun l j E₁ E₂ N s hE hN => ?_, fun l j E hE => ?_⟩
  · have aux_sym_10146 : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
    obtain ⟨h1, h2, -⟩ := (T l).aux_sym_4599    j j.2 1 le_rfl N E₁ E₂ s hE (by
      have := (aux_sym_5591.aux_sym_5122 (h l l.2)).2.2
      push_cast; linarith [hη.2])
    have key : ∀ v,
        (aux_sym_5969 T hw hp3).AuxNs3026 l j E₁ E₂ v = aux_sym_5829 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ v := by
      intro v
      obtain ⟨u, -⟩ := aux_lem_14401 (p := p) hE v
      have ind : ∀ E, AuxNs2909 E → ∀ k ≤ n,
          nnrealFinsetDef_7 T (fun q => if q.1 = l ∧ (q.2 : ℕ) + 1 = k then 1 else 0) E = (T l).G k E := by
        rintro E h_step_42058 (_ | k) hk
        · simpa [nnrealFinsetDef_7, (T l).aux_sym_478] using
            aux_eq_zero_lem_1626 (s := Finset.univ) (u := fun _ : Λ × Fin n => (0 : W.M.F)) fun _ _ => rfl
        · rw [aux_lem_3686 T h_step_42058 hw (l, ⟨k, by omega⟩) fun q e => if_neg fun h' =>
            e (Prod.ext h'.1 (Fin.ext (by simpa using h'.2)))]
          simp
      have aux_sym_6589 : AuxNs2909 fun ω α => ![aux_sym_4010 E₁ E₂ v, aux_sym_8286 E₁ E₂ v] α ω := by
        convert u.comp (aux_lem_18682 (finTwoArrowEquiv (ZMod (p ^ n))).symm) using 2 with ω
        ext α; fin_cases α <;> rfl
      suffices key : aux_sym_113 T ![aux_sym_4010 E₁ E₂ v, aux_sym_8286 E₁ E₂ v]
          (fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0) = aux_sym_5829 _ _ E₁ E₂ v by
        cases v <;> exact key
      rw [of_nnreal_lem_101 T hw aux_sym_6589 (show (0 : Fin 2) ≠ 1 by decide)]
      have e2 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
      simp only [aux_sym_5829, Matrix.cons_val_zero, Matrix.cons_val_one, e2, aux_sym_8059, aux_sym_4274,
        ← ind _ (aux_sym_3104.1 u).1 (j + 1) j.2, ← ind _ (aux_sym_3104.1 u).2.1 j j.2.le]
      congr 2; funext q; simp
    simp only [key]
    obtain ⟨u, -⟩ := aux_lem_14401 (p := p) hE s
    obtain ⟨hL, hL', h_step_14446⟩ := aux_sym_3104.1 u
    rw [aux_eq_lem_4154] at h1 h2
    have aux_sym_3434 : 0 ≤ lo η l := by unfold lo; nlinarith [(h l l.2).aux_sym_1247, (h l l.2).aux_sym_2271]
    simp only [aux_sym_312] at h1 h2
    refine ⟨?_, by rw [mul_smul]; exact h2⟩
    rw [h1, aux_eq_lem_14871, mul_pow, aux_sym_5829, aux_eq_lem_15214, aux_eq_zero_lem_338 h_step_14446
      (((T l).aux_sym_10068 _ j.2).aux_sym_3123 _ hL) (((T l).aux_sym_10068 _ j.2).eqv.aux_sym_35 hL)
      (((T l).aux_sym_10068 _ j.2.le).eqv.aux_sym_35 hL'), ((T l).aux_sym_3703 _ j.2 _ hL).2,
      ((T l).aux_sym_3703 _ j.2.le _ hL').2]
    simp [Real.coe_toNNReal _ aux_sym_3434]; ring
  · rw [show (aux_sym_5969 T hw hp3).comb = aux_sym_113 T from rfl, eq_of_zmod_nnreal_lem_22]
    exact (aux_lem_3686 T hE hw (l, j) fun q e => if_neg fun h' => e h').trans (by simp)

end aux_sym_4249.aux_sym_1256
