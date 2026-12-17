module
public import Proofs.Matrix.MatrixSubmoduleEnnrealIff4
public import Proofs.Measure.MeasurableMeasureIntegrableLe61
public import Proofs.Measure.MeasureMatrixTendstoEq8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_10020

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι : Type} [Fintype ι]
namespace AuxNs3039
variable (C : M.AuxNs3039)

theorem sum_eq_lem_488 (S : Fin C.n → M.Sub ι) :
    aux_sym_6360 (M := C.aux_sym_8744) (C.aux_decl_89 S) = ∑ j, (aux_sym_6360 (S j ⊓ C.up ι j) - aux_sym_6360 (S j ⊓ C.low ι j)) := by
  simp only [sum_eq_lem_644, aux_eq_lem_9703]

theorem sum_le_lem_175 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    aux_sym_6360 (M := C.aux_sym_8744) (C.aux_decl_89 S) - aux_sym_6360 (M := C.aux_sym_8744) (C.aux_decl_89 S') ≤ ∑ j, (aux_sym_6360 (S j) - aux_sym_6360 (S' j)) := by
  rw [sum_eq_lem_488, sum_eq_lem_488, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have m := aux_eq_lem_14465 (S j ⊓ C.up ι j) (S' j)
  rw [inf_right_comm, inf_eq_right.2 (h j)] at m
  linarith [aux_sym_4351.monotone (sup_le (inf_le_left (b := C.up ι j)) (h j)),
    aux_sym_4351.monotone (inf_le_inf_right (C.low ι j) (h j))]

theorem aux_lem_8858 (c : Fin C.n → ℝ) (y : M.F) :
    AuxNs639 (L := C.aux_sym_8744.Sub Unit) fun a => C.aux_decl_89 fun j => y.step (a + c j) := by
  refine aux_sym_6440.of_sum_lem_44 (fun j => y.aux_sym_366 (-c j)) (fun a b hab => C.aux_le_lem_4370 fun j =>
    C.aux_le_lem_9417 j (y.anti (by linarith))) (fun a b hab => ?_) (fun a => ?_) (fun a => ?_) <;>
    simp only [aux_sym_6440.aux_sym_3903, sub_neg_eq_add, aux_eq_lem_4150]
  · exact C.sum_le_lem_175 fun j => y.anti (by linarith)
  · simpa [C.aux_eq_lem_1344 (S := fun _ => (⊥ : M.Sub Unit)) fun _ => bot_le, aux_eq_zero_lem_1398] using
      C.sum_le_lem_175 (S' := fun _ => ⊥) (S := fun j => y.step (a + c j)) fun _ => bot_le
  · simpa [C.aux_eq_lem_11358 (S := fun _ => (⊤ : M.Sub Unit)) fun _ => le_top, aux_sym_4249.aux_sym_127,
      aux_eq_lem_4150] using
      C.sum_le_lem_175 (S := fun _ => ⊤) (S' := fun j => y.step (a + c j)) fun _ => le_top

def aux_sym_76 (c : Fin C.n → ℝ) (y : M.F) : C.aux_sym_8744.F := aux_sym_6440.aux_decl_157 _ (C.aux_lem_8858 c y)
theorem aux_lem_28541 (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.aux_sym_76 c y).step a = C.aux_decl_89 fun j => y.step (a + c j) := rfl
theorem aux_eq_lem_4622 (y : M.F) (a : ℝ) : (C.aux_decl_612 y).step a = C.auxDef_13070 Unit (y.step a) := rfl
theorem aux_sym_9410 (y : M.F) : C.aux_sym_76 0 y = C.aux_decl_612 y := aux_sym_6440.ext (funext fun a => by
  simp only [aux_lem_28541, aux_eq_lem_4622, aux_eq_lem_15185, Pi.zero_apply, add_zero])
theorem eq_of_nnreal_lem_438 (t : ℝ≥0) (y : M.F) : C.aux_decl_612 (t • y) = t • C.aux_decl_612 y :=
  aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ t y
theorem aux_eq_lem_16084 (y : M.F) : (C.aux_decl_612 y).aux_sym_181 = y.aux_sym_181 := aux_sym_6440.aux_eq_lem_4859 _ _ _ y
theorem aux_eq_lem_3460 (y : M.F) : (C.aux_decl_612 y).aux_decl_3 = y.aux_decl_3 := aux_sym_6440.aux_eq_lem_5424 _ _ _ y
theorem aux_eq_lem_2609 (y : M.F) : aux_sym_2804 (C.aux_decl_612 y) = aux_sym_2804 y := (sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1
  (by rw [aux_sym_6440.integral_eq_lem_94, aux_sym_6440.integral_eq_lem_94, aux_eq_lem_3460])
theorem dist_le_lem_320 (y y' : M.F) : dist (C.aux_decl_612 y) (C.aux_decl_612 y') ≤ dist y y' :=
  ((aux_sym_6440.aux_lem_22837 _ _ _).dist_le_mul y y').trans (by simp)

def aux_sym_217 (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (aux_sym_6360 (C.up Unit j) - aux_sym_6360 (C.low Unit j))

private theorem sum_lem_30 (c : Fin C.n → ℝ) (y : M.F) : (C.aux_sym_76 c y).aux_sym_181 = ∑ j,
    (aux_sym_6129 (aux_sym_6440.aux_sym_294 (C.c j.castSucc)) (y.aux_sym_366 (-c j)) - aux_sym_6129 (aux_sym_6440.aux_sym_294 (C.c j.succ)) (y.aux_sym_366 (-c j))) := by
  have hm : aux_sym_4249.aux_sym_127 (C.aux_sym_8744.Sub Unit) = ∑ j : Fin C.n, (aux_sym_6360 (C.c j.castSucc) - aux_sym_6360 (C.c j.succ)) := by
    rw [aux_sym_4249.aux_sym_127, aux_eq_lem_4150, ← C.aux_eq_lem_11358 (S := fun _ => ⊤) fun _ => le_top, sum_eq_lem_488]
    simp only [top_inf_eq, up, low, aux_eq_lem_16223]
  have i := fun U j => aux_sym_6440.integrable_le_lem_2 (L := M.Sub Unit) U (y.aux_sym_366 (-c j))
  simp only [aux_sym_6440.integral_le_lem_47]
  rw [Finset.sum_congr rfl fun j _ => (integral_sub (i _ j) (i _ j)).symm, ← integral_finsetSum,
    aux_sym_6440.integral_le_lem_2]
  · refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [aux_lem_28541, aux_eq_lem_4150, sum_eq_lem_488, hm, aux_sym_6440.aux_sym_3903, sub_neg_eq_add, up, low,
      aux_eq_lem_16223, inf_comm (C.c _)]
    split_ifs <;> simp only [Finset.sum_sub_distrib, sub_zero]
    ring
  · exact fun j _ => (i _ j).sub (i _ j)

theorem aux_eq_lem_4248 (c : Fin C.n → ℝ) (y : M.F) : (C.aux_sym_76 c y).aux_sym_181 = y.aux_sym_181 - C.aux_sym_217 c := by
  have t₁ := Fin.sum_univ_castSucc fun i => aux_sym_6129 (aux_sym_6440.aux_sym_294 (C.c i)) y
  have t₂ := Fin.sum_univ_succ fun i => aux_sym_6129 (aux_sym_6440.aux_sym_294 (C.c i)) y
  simp only [C.last, C.first, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372, one_mul,
    add_zero] at t₁ t₂
  simp only [sum_lem_30, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_8348, aux_sym_217, up, low, aux_eq_lem_16223, aux_eq_lem_4150, mul_sub,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

theorem aux_lem_2157 (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.aux_decl_164 j (y.step a) ⊓ C.aux_decl_164 j (z.step b) ≤ C.aux_decl_164 j (y.step a ⊓ z.step b)) :
    C.aux_sym_76 c y ⊞₂ C.aux_sym_76 c' z = C.aux_sym_76 (c + c') (y ⊞₂ z) := by
  refine aux_sym_6440.aux_eq_lem_1030 (fun a b => ?_) (le_of_eq ?_)
  · rw [aux_lem_28541, aux_lem_28541, aux_lem_28541, aux_eq_lem_147]
    refine C.aux_le_lem_4370 fun j =>
      (C.aux_le_lem_9417 j ((h j _ _).trans (C.aux_le_lem_9417 j (aux_sym_6440.aux_le_lem_6193 y z _ _)))).trans_eq ?_
    rw [aux_eq_lem_1976, Pi.add_apply, add_add_add_comm]
  · simp only [aux_eq_lem_4248, aux_sym_6440.aux_eq_lem_2289, aux_sym_217, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem aux_eq_lem_12916 (c c' : Fin C.n → ℝ) (y : M.F) : C.aux_sym_76 c 0 ⊞₂ C.aux_sym_76 c' y = C.aux_sym_76 (c + c') y := by
  rw [C.aux_lem_2157 c c' fun j a b => ?_, aux_sym_7494, aux_sym_4274]
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs <;> simp [C.aux_eq_lem_15817, C.aux_eq_lem_5681, C.aux_le_lem_1368, C.aux_le_lem_6253]

private def auxDef_6790 (j : Fin C.n) (S S' : M.Sub Unit) : ℝ :=
  aux_sym_6360 (C.aux_decl_164 j S) - aux_sym_6360 (C.aux_decl_164 j S ⊓ C.aux_decl_164 j S')
private theorem aux_le_lem_9058 (j : Fin C.n) (S S' : M.Sub Unit) : 0 ≤ C.auxDef_6790 j S S' :=
  sub_nonneg.2 (aux_sym_4351.monotone inf_le_left)
private theorem sum_eq_lem_675 (S S' : Fin C.n → M.Sub Unit) :
    AuxStruct315.rel (C.aux_decl_89 S) (C.aux_decl_89 S') = ∑ j, C.auxDef_6790 j (S j) (S' j) := by
  rw [AuxStruct315.rel, aux_eq_lem_147, aux_eq_lem_4150, aux_eq_lem_4150, sum_eq_lem_644, sum_eq_lem_644, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [auxDef_6790, C.aux_eq_lem_4612 (le_inf (C.aux_le_lem_6253 j _) (C.aux_le_lem_6253 j _))
    (inf_le_left.trans (C.aux_le_lem_1368 j _))]
  ring
private theorem sum_le_lem_361 (S S' : M.Sub Unit) : ∑ j, C.auxDef_6790 j S S' ≤ AuxStruct315.rel S S' := by
  have e := C.sum_eq_lem_675 (fun _ => S) (fun _ => S')
  rw [← aux_eq_lem_15185, ← aux_eq_lem_15185] at e
  rw [← e, AuxStruct315.rel, AuxStruct315.rel, aux_eq_lem_4150, aux_eq_lem_4150, aux_eq_lem_4150, aux_eq_lem_4150, aux_eq_lem_10404,
    ← C.aux_eq_lem_10404 (S ⊓ S')]
  exact sub_le_sub_left (aux_sym_4351.monotone (le_inf ((C.auxDef_13070 Unit).mono inf_le_left)
    ((C.auxDef_13070 Unit).mono inf_le_right))) _

private theorem aux_le_lem_3893 (c : Fin C.n → ℝ) (y y' : M.F) {r : ℝ} (hr : 0 ≤ r) :
    aux_sym_6440.aux_sym_3447 (C.aux_sym_76 c y) (C.aux_sym_76 c y') r ≤ aux_sym_6440.aux_sym_3447 y y' r := by
  have aux_sym_8596 : ∀ j, Measurable fun b => C.auxDef_6790 j (y.step b) (y'.step (b - r)) := fun j =>
    (Antitone.measurable fun a b h => aux_sym_4351.monotone (C.aux_le_lem_9417 j (y.anti h))).sub
      (Antitone.measurable fun a b h => aux_sym_4351.monotone
        (inf_le_inf (C.aux_le_lem_9417 j (y.anti h))
          (C.aux_le_lem_9417 j (y'.anti (sub_le_sub_right h r)))))
  have int : ∀ j, Integrable fun b => C.auxDef_6790 j (y.step b) (y'.step (b - r)) := fun j =>
    (aux_sym_6440.integrable_lem_19 y y' r hr).mono' (aux_sym_8596 j).aestronglyMeasurable (.of_forall fun b =>
      (Real.norm_of_nonneg (C.aux_le_lem_9058 _ _ _)).trans_le ((Finset.single_le_sum
        (fun i _ => C.aux_le_lem_9058 i _ _) (Finset.mem_univ j)).trans (C.sum_le_lem_361 _ _)))
  simp only [aux_sym_6440.aux_sym_3447, aux_lem_28541, sum_eq_lem_675, sub_add_eq_add_sub]
  rw [integral_finsetSum, Finset.sum_congr rfl fun j _ => integral_add_right_eq_self
    (fun b => C.auxDef_6790 j (y.step b) (y'.step (b - r))) (c j),
    ← integral_finsetSum _ fun j _ => int j]
  · exact integral_mono (integrable_finsetSum _ fun j _ => int j) (aux_sym_6440.integrable_lem_19 y y' r hr)
      fun b => C.sum_le_lem_361 _ _
  · exact fun j _ => (int j).comp_add_right (c j)

theorem dist_le_lem_338 (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.aux_sym_76 c y) (C.aux_sym_76 c y') ≤ dist y y' := by
  rw [aux_sym_6440.integral_dist_eq_lem_3, aux_sym_6440.integral_dist_eq_lem_3]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((aux_sym_6440.integrable_lem_15 _ _).add (aux_sym_6440.integrable_lem_15 _ _))
    ((aux_sym_6440.integrable_lem_15 y y').add (aux_sym_6440.integrable_lem_15 y' y)) measurableSet_Ioi
    fun r hr => add_le_add (C.aux_le_lem_3893 c y y' hr.le) (C.aux_le_lem_3893 c y' y hr.le)) zero_le_two)

theorem aux_eq_zero_lem_1576 {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.aux_sym_76 c z = 0 := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_lem_28541, aux_sym_6440.aux_sym_8603]
  split_ifs with ha
  · exact C.aux_eq_lem_11358 fun j => by rw [up, aux_eq_lem_16223]; exact h j _ (by linarith)
  · exact C.aux_eq_lem_1344 fun j => by rw [low, aux_eq_lem_16223]; exact h' j _ (by linarith)

end AuxNs3039

theorem aux_le_lem_4382 (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.AuxNs3039) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ aux_sym_2804 (C.aux_sym_76 c V) ≤ η := by
  obtain ⟨W, fin, steps, aux_sym_3679⟩ := V.aux_lt_lem_152 hη
  obtain ⟨n, β, mono, top, eq⟩ := aux_sym_6440.i_sup_le_lem_24 fin
  let c : Fin (n + 2) → M.Sub Unit := fun i => if h : (i : ℕ) < n + 1 then W.step (β ⟨i, h⟩) else ⊥
  have anti : Antitone c := fun i j hij => by
    have := Fin.le_def.1 hij
    simp only [c]
    split_ifs <;> first | exact W.anti (mono.monotone hij) | exact bot_le | omega
  let C : M.AuxNs3039 := ⟨n + 1, c, anti, by simpa [c] using top, by simp [c]⟩
  have h₁ : ∀ (j : Fin C.n) a, a ≤ β j → C.c j.castSucc ≤ W.step a := fun j a ha =>
    (dite_eq_left_of_eq_true (eq_true j.isLt)).trans_le (W.anti ha)
  have h₂ : ∀ (j : Fin C.n) a, β j < a → W.step a ≤ C.c j.succ := fun j a ha => by
    rw [eq a]
    refine iSup₂_le fun i hi => ?_
    have := Fin.lt_def.1 (mono.lt_iff_lt.1 (ha.trans_le hi))
    show _ ≤ c _
    simp only [c, Fin.val_succ]
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact W.anti (mono.monotone (Fin.le_def.2 (by simp; omega)))
  refine ⟨C, β, fun j => ?_, ?_⟩
  · dsimp only [C, c]
    split_ifs
    exacts [steps _, .inr (.inl rfl)]
  · have := C.dist_le_lem_338 β V W
    rw [C.aux_eq_zero_lem_1576 h₁ h₂] at this
    exact this.trans aux_sym_3679.le

end aux_sym_3844
end aux_sym_4249
