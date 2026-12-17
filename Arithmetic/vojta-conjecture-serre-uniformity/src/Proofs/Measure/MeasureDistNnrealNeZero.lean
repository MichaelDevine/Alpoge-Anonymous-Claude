module

public import Proofs.Measure.MeasureDetFilterEq
public import Proofs.Measure.MeasureIntegralNnreal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6519
open aux_sym_10020

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_ne_zero_lem_515 (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem aux_le_lem_8381 (𝔟 : aux_sym_10033.AuxNs4727 M) (h : 𝔟.AuxNs586) : 0 ≤ 𝔟.aux_sym_92 := by
  refine le_ciSup_of_le h 0 ?_
  have top : aux_sym_3844.aux_sym_6360 (⊤ : M.Sub (Fin 0)) = 0 := by simp [aux_sym_3844.aux_eq_lem_930]
  have := aux_sym_3844.aux_sym_4351.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  simp only [Nat.cast_zero, zero_mul]
  linarith

theorem aux_le_lem_5696 (c : aux_sym_10033.AuxStruct209 M) : 0 ≤ c.aux_sym_92 := integral_nonneg fun a => aux_le_lem_8381 _ (c.deg a)

theorem aux_lem_8914 : aux_sym_10033.AuxNs2652 (0 : M.F) 0 := by
  refine ⟨fun a => ?_, aux_sym_6440.aux_eq_lem_12571 (by norm_num), aux_sym_6440.aux_eq_lem_3421 (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  simp only [aux_sym_6440.aux_sym_8603, h₀]

variable [Infinite K] (hM : M.aux_sym_127 = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit)

theorem sum_ne_zero_lem_10 (D : aux_sym_10033.AuxStruct29 M k) : D.AuxNs6552 (D.h hM) = (D.h hM).auxDef_7978 (D.h hM) ∧ ∀ p ≠ 0,
    aux_sym_10033.AuxNs2652 ((D.h hM).aux_sym_347 p) D.aux_sym_5734 ∧ ((D.h hM).aux_sym_347 p).aux_sym_181 = ∑ v, (D.z v).aux_sym_181 ∧
      aux_sym_2804 ((D.h hM).aux_sym_347 p) ^ 2 = (D.h hM).auxDef_7978 (D.h hM) :=
  ⟨D.aux_eq_lem_4728, fun _ hp => ⟨D.aux_lem_3719 hp, D.sum_eq_lem_765 hp, (D.aux_sym_228.aux_eq_lem_7502 hp).symm⟩⟩

abbrev aux_decl_235 : aux_sym_10033.AuxStruct209 M := (detDef_13 c hc U).h hM

theorem sum_eq_lem_582 (s : K) : ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)).aux_sym_181 = ∑ v, val (U v) := by
  refine (((sum_ne_zero_lem_10 hM (detDef_13 c hc U)).2 _ (aux_ne_zero_lem_515 s)).2.1).trans ?_
  exact Finset.sum_congr rfl fun v _ => aux_sym_6440.aux_eq_lem_8348 (U v)

theorem aux_eq_lem_7297 (s : K) : aux_sym_2804 ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)) ^ 2 = (aux_decl_235 hM hc U).auxDef_7978 (aux_decl_235 hM hc U) :=
  ((sum_ne_zero_lem_10 hM (detDef_13 c hc U)).2 _ (aux_ne_zero_lem_515 s)).2.2

theorem aux_eq_lem_6343 (s : K) : ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)).step 0 = ⊤ := by
  let D₀ : aux_sym_10033.AuxStruct29 M k := { detDef_13 c hc U with z := fun _ => 0, R := fun _ => 0, int := fun _ => aux_lem_8914 }
  have top : ((D₀.h hM).aux_sym_347 (s, 1)).step (-(D₀.aux_sym_5734 : ℝ)) = ⊤ :=
    ((sum_ne_zero_lem_10 hM D₀).2 _ (aux_ne_zero_lem_515 s)).1.2.1
  have aux_sym_5734 : D₀.aux_sym_5734 = 0 := Finset.sum_const_zero
  rw [aux_sym_5734, Nat.cast_zero, neg_zero] at top
  rw [eq_top_iff, ← top]
  refine aux_sym_10033.AuxNs4727.aux_le_lem_53 (aux_sym_10033.aux_le_lem_5152 D₀ (detDef_13 c hc U) rfl (fun v a => ?_) 0) _
  change (0 : M.F).step a ≤ (aux_sym_6440.aux_sym_294 (U v)).step a
  rw [aux_sym_6440.aux_sym_8603, aux_sym_6440.aux_sym_4019]
  split_ifs <;> simp

theorem aux_eq_lem_9627 (s : K) {a : ℝ} (ha : (k : ℝ) < a) : ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)).step a = ⊥ := by
  have aux_sym_5829 : aux_sym_10033.AuxNs2652 ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)) (detDef_13 c hc U).aux_sym_5734 :=
    ((sum_ne_zero_lem_10 hM (detDef_13 c hc U)).2 _ (aux_ne_zero_lem_515 s)).1
  have aux_sym_5734 : (detDef_13 c hc U).aux_sym_5734 = k := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, detDef_13]
  rw [aux_sym_5734] at aux_sym_5829
  rw [aux_sym_5829.1, eq_bot_iff, ← aux_sym_5829.2.2]
  refine aux_sym_6440.anti _ ?_
  have : (k : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact_mod_cast this

theorem sum_le_lem_235 (s : K) : aux_sym_2804 ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)) ^ 2 + (aux_decl_235 hM hc U).aux_sym_92 ≤
    ∑ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 (U v)) ((aux_decl_235 hM hc U).aux_sym_347 (c v, 1)) := by
  have deg : (detDef_13 c hc U).AuxNs6552 (aux_decl_235 hM hc U) = (aux_decl_235 hM hc U).auxDef_7978 (aux_decl_235 hM hc U) :=
    (sum_ne_zero_lem_10 hM (detDef_13 c hc U)).1
  rw [aux_eq_lem_7297, ← deg, aux_sym_10033.AuxStruct29.AuxNs6552, sub_add_cancel]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [detDef_13, aux_eq_lem_9460] using
    (aux_sym_10033.aux_le_lem_914 (det_lem_46 (c v)) (aux_decl_235 hM hc U) (aux_sym_6440.aux_sym_294 (U v)) 1 (aux_lem_7496 (U v))).2

theorem dist_le_lem_188 (v : Fin k) (s : K) :
    dist ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)) ((aux_decl_235 hM hc (Function.update U v ⊥)).aux_sym_347 (s, 1)) ≤ 1 := by
  refine (aux_sym_10033.dist_sum_le_lem_20 (detDef_13 c hc U) (detDef_13 c hc (Function.update U v ⊥)) rfl _ (aux_ne_zero_lem_515 s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [detDef_13, Function.update_of_ne hw]) (by simp)]
  simpa [detDef_13, aux_sym_6440.aux_eq_zero_lem_892, aux_sym_2804] using aux_le_lem_3759 (L := M.Sub Unit) hM (U v)

theorem aux_lem_27511 {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c) (U : Fin (k + 1) → M.Sub Unit)
    (v : Fin (k + 1)) (s : K) : (aux_decl_235 hM hc (Function.update U v ⊥)).aux_sym_347 (s, 1) =
      (aux_decl_235 hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).aux_sym_347 (s, 1) := by
  have := aux_sym_10033.sum_eq_lem_482 (detDef_13 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (detDef_13 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun w => ⟨1, (one_smul _ _).symm⟩)
    (fun w => by simp [detDef_13]) (fun w hw => ?_) (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by simpa using hw
    simp [detDef_13, aux_sym_6440.aux_eq_zero_lem_892]

theorem dist_le_lem_301 {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit) (v : Fin k)
    (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)) ((aux_decl_235 hM hc' U').aux_sym_347 (s, 1)) ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.pos; omega⟩
  have h₁ := dist_le_lem_188 hM hc U v s
  have h₂ := dist_le_lem_188 hM hc' U' v s
  have aux_sym_4538 : c' ∘ v.succAbove = c ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).1.symm
  have aux_sym_1384 : U' ∘ v.succAbove = U ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).2.symm
  rw [aux_lem_27511] at h₁ h₂
  simp only [aux_sym_4538, aux_sym_1384] at h₂
  linarith [dist_triangle_right ((aux_decl_235 hM hc U).aux_sym_347 (s, 1)) ((aux_decl_235 hM hc' U').aux_sym_347 (s, 1))
    ((aux_decl_235 hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).aux_sym_347 (s, 1))]

end aux_sym_4249.aux_sym_1256.AuxNs6519
