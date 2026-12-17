module

public import Proofs.Measure.MeasureMatrixDetEq9
public import Proofs.Measure.MeasureIntegralEventually2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6519
open aux_sym_10020

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_ne_zero_lem_515 (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem aux_le_lem_8381 (𝔟 : aux_sym_10033.AuxNs4727 M) (h : 𝔟.AuxNs586) : 0 ≤ 𝔟.aux_sym_92 := 𝔟.aux_le_lem_6648

theorem aux_le_lem_5696 (c : aux_sym_10033.AuxStruct209 M) : 0 ≤ c.aux_sym_92 := c.aux_le_lem_6648

theorem aux_lem_8914 : aux_sym_10033.AuxNs2652 (0 : M.F) 0 := aux_sym_10033.AuxNs2652.aux_sym_256

variable [Infinite K] (hM : M.aux_sym_127 = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c)
  (U : Fin k → M.Sub Unit)

theorem sum_ne_zero_lem_10 (D : aux_sym_10033.AuxStruct29 M k) : D.AuxNs6552 (D.h hM) = (D.h hM).auxDef_7978 (D.h hM) ∧ ∀ p ≠ 0,
    aux_sym_10033.AuxNs2652 ((D.h hM).aux_sym_347 p) D.aux_sym_5734 ∧ ((D.h hM).aux_sym_347 p).aux_sym_181 = ∑ v, (D.z v).aux_sym_181 ∧
      aux_sym_2804 ((D.h hM).aux_sym_347 p) ^ 2 = (D.h hM).auxDef_7978 (D.h hM) :=
  ⟨D.aux_eq_lem_4728, fun _ hp => ⟨D.aux_lem_3719 hp, D.sum_eq_lem_765 hp, (D.aux_sym_228.aux_eq_lem_7502 hp).symm⟩⟩

abbrev aux_decl_235 : aux_sym_10033.AuxStruct209 M := (detDef_13 c hc U).h hM

theorem sum_eq_lem_582 (s : K) : ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)).aux_sym_181 = ∑ v, val (U v) := by
  exact ((sum_ne_zero_lem_10 hM (detDef_13 c hc U)).2 _ (aux_ne_zero_lem_515 s)).2.1.trans
    (by simp [detDef_13, aux_sym_6440.aux_eq_lem_8348])

theorem aux_eq_lem_7297 (s : K) :
    aux_sym_2804 ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)) ^ 2 = (aux_decl_235 hM hc U).auxDef_7978 (aux_decl_235 hM hc U) :=
  ((sum_ne_zero_lem_10 hM _).2 _ (aux_ne_zero_lem_515 s)).2.2

theorem aux_eq_lem_6343 (s : K) : ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)).step 0 = ⊤ := by
  let E := detDef_13 c hc fun _ => (⊥ : M.Sub Unit)
  let E₀ := detDef_13 (c ∘ Fin.castLE k.zero_le) (hc.comp (Fin.castLE_injective _))
    fun _ => (⊥ : M.Sub Unit)
  have zero : E.aux_sym_228.aux_sym_347 (s, 1) = 0 := by
    have := aux_sym_10033.sum_eq_lem_482 E₀ E (Fin.castLEEmb k.zero_le) 0 (fun v => v.elim0) (fun v => v.elim0)
      (fun _ _ => aux_sym_6440.aux_eq_zero_lem_892) (s, 1) 1 one_ne_zero
    simpa [aux_sym_10033.aux_eq_zero_lem_1907 E₀ _ (aux_ne_zero_lem_515 s)] using this
  have le : (E.aux_sym_228.aux_sym_347 (s, 1)).step 0 ≤ ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)).step 0 :=
    aux_sym_10033.AuxNs4727.aux_le_lem_53 (aux_sym_10033.aux_le_lem_5152 E (detDef_13 c hc U) rfl (fun v a => by
      simp only [E, detDef_13, aux_sym_6440.aux_sym_4019]; split_ifs <;> simp) 0) (s, 1)
  rw [zero, aux_sym_6440.aux_sym_8603] at le
  exact top_le_iff.1 (by simpa using le)

theorem aux_eq_lem_9627 (s : K) {a : ℝ} (ha : (k : ℝ) < a) :
    ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)).step a = ⊥ := by
  have hI := (detDef_13 c hc U).aux_lem_3719 (aux_ne_zero_lem_515 s)
  have hR : (detDef_13 c hc U).aux_sym_5734 = k := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, detDef_13]
  rw [hR] at hI
  have hk : (k : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hI.1 a]
  exact eq_bot_iff.2 ((aux_sym_6440.anti _ (by exact_mod_cast hk)).trans hI.2.2.le)

theorem sum_le_lem_235 (s : K) : aux_sym_2804 ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)) ^ 2 + (aux_decl_235 hM hc U).aux_sym_92 ≤
    ∑ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 (U v)) ((aux_decl_235 hM hc U).aux_sym_347 (c v, 1)) := by
  have aux_sym_8921 : (aux_decl_235 hM hc U).auxDef_7978 (aux_decl_235 hM hc U) = ∑ v, (aux_decl_235 hM hc U).matrixDef_241
      (aux_sym_10033.aux_sym_439 (c v : OnePoint K)) (aux_sym_6440.aux_sym_294 (U v)) 1 - (aux_decl_235 hM hc U).aux_sym_92 :=
    (detDef_13 c hc U).aux_eq_lem_4728.symm
  have node : ∀ v, (aux_decl_235 hM hc U).matrixDef_241 (aux_sym_10033.aux_sym_439 (c v : OnePoint K)) (aux_sym_6440.aux_sym_294 (U v)) 1 ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 (U v)) ((aux_decl_235 hM hc U).aux_sym_347 (c v, 1)) := fun v => by
    simpa [aux_eq_lem_9460] using
      (aux_sym_10033.aux_le_lem_914 (det_lem_46 (c v)) (aux_decl_235 hM hc U) _ 1 (aux_lem_7496 (U v))).2
  linarith [aux_eq_lem_7297 hM hc U s,
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => node v]

theorem dist_le_lem_188 (v : Fin k) (s : K) :
    dist ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)) ((aux_decl_235 hM hc (Function.update U v ⊥)).aux_sym_347 (s, 1)) ≤ 1 := by
  refine (aux_sym_10033.dist_sum_le_lem_20 (detDef_13 c hc U) (detDef_13 c hc (Function.update U v ⊥)) rfl _
    (aux_ne_zero_lem_515 s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [detDef_13, Function.update_of_ne hw])
    (by simp)]
  simp only [detDef_13, Function.update_self]
  have sq : dist (aux_sym_6440.aux_sym_294 (U v)) (aux_sym_6440.aux_sym_294 ⊥) ^ 2 ≤ 1 := by
    rw [dist_lem, aux_sym_6440.aux_eq_lem_10643, aux_sym_6440.aux_eq_lem_10643, aux_sym_6440.aux_eq_lem_4130, inf_bot_eq, aux_sym_7861.val_bot, ← hM]
    have aux_sym_6589 : val (U v) ≤ M.aux_sym_127 := aux_sym_6440.aux_sym_630 (U v)
    linarith
  nlinarith [dist_nonneg (x := aux_sym_6440.aux_sym_294 (U v)) (y := aux_sym_6440.aux_sym_294 ⊥)]

theorem aux_lem_27511 {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c)
    (U : Fin (k + 1) → M.Sub Unit) (v : Fin (k + 1)) (s : K) :
    (aux_decl_235 hM hc (Function.update U v ⊥)).aux_sym_347 (s, 1) =
      (aux_decl_235 hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).aux_sym_347 (s, 1) := by
  have := aux_sym_10033.sum_eq_lem_482 (detDef_13 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (detDef_13 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun _ => ⟨1, by simp [detDef_13]⟩)
    (fun w => by simp [detDef_13]) (fun w hw => ?_)
    (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by_contra fun h => hw (Fin.exists_succAbove_eq h)
    simp [detDef_13, aux_sym_6440.aux_eq_zero_lem_892]

theorem dist_le_lem_301 {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit)
    (v : Fin k) (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)) ((aux_decl_235 hM hc' U').aux_sym_347 (s, 1)) ≤ 2 := by
  cases k with
  | zero => exact v.elim0
  | succ n =>
    have aux_sym_1626 : (aux_decl_235 hM hc (Function.update U v ⊥)).aux_sym_347 (s, 1) =
        (aux_decl_235 hM hc' (Function.update U' v ⊥)).aux_sym_347 (s, 1) := by
      rw [aux_lem_27511, aux_lem_27511]
      congr 2 <;> funext w
      exacts [(h _ (v.succAbove_ne w)).1, (h _ (v.succAbove_ne w)).2]
    have aux_sym_3399 : dist ((aux_decl_235 hM hc (Function.update U v ⊥)).aux_sym_347 (s, 1)) ((aux_decl_235 hM hc' U').aux_sym_347 (s, 1))
        ≤ 1 := by
      rw [aux_sym_1626, dist_comm]
      exact dist_le_lem_188 hM hc' U' v s
    exact (dist_triangle _ _ _).trans (by linarith [dist_le_lem_188 hM hc U v s])

end aux_sym_4249.aux_sym_1256.AuxNs6519
