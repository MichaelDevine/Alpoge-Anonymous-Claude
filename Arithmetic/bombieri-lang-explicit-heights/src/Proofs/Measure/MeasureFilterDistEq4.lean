module

public import Proofs.Matrix.MatrixSubmoduleEnnrealIff
public import Proofs.Measure.MeasureIntegrableIntegralLe20
public import Proofs.Measure.MeasureMatrixTendstoLe5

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
  have h₁ := AuxStruct315.aux_le_lem_2061 (C.up ι j) (h j)
  have h₂ := aux_le_lem_1915 (inf_le_inf_right (C.low ι j) (h j))
  simp only [aux_eq_lem_4150, inf_comm (C.up ι j)] at h₁
  linarith

theorem aux_lem_8858 (c : Fin C.n → ℝ) (y : M.F) :
    AuxNs639 (L := C.aux_sym_8744.Sub Unit) fun a => C.aux_decl_89 fun j => y.step (a + c j) := by
  refine aux_sym_6440.of_sum_lem_44 (fun j => y.aux_sym_366 (-c j))
    (fun a b h => C.aux_le_lem_4370 fun j => C.aux_le_lem_9417 j (y.anti (by linarith)))
    (fun a b h => ?_) (fun a => ?_) fun a => ?_
  · simpa [aux_eq_lem_4150] using C.sum_le_lem_175 fun j => y.anti (by linarith : a + c j ≤ b + c j)
  · simpa [aux_eq_lem_4150, C.aux_eq_lem_1344, aux_eq_zero_lem_1398] using
      C.sum_le_lem_175 (S := fun j => y.step (a + c j)) (S' := fun _ => ⊥) fun j => bot_le
  · simpa [aux_eq_lem_4150, C.aux_eq_lem_11358, aux_sym_4249.aux_sym_127] using
      C.sum_le_lem_175 (S' := fun j => y.step (a + c j)) (S := fun _ => ⊤) fun j => le_top

def aux_sym_76 (c : Fin C.n → ℝ) (y : M.F) : C.aux_sym_8744.F := aux_sym_6440.aux_decl_157 _ (C.aux_lem_8858 c y)
theorem aux_lem_28541 (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.aux_sym_76 c y).step a = C.aux_decl_89 fun j => y.step (a + c j) := rfl
theorem aux_eq_lem_4622 (y : M.F) (a : ℝ) : (C.aux_decl_612 y).step a = C.auxDef_13070 Unit (y.step a) := rfl
theorem aux_sym_9410 (y : M.F) : C.aux_sym_76 0 y = C.aux_decl_612 y := by
  ext1
  funext a
  simp [aux_lem_28541, aux_eq_lem_4622, aux_eq_lem_15185]
theorem eq_of_nnreal_lem_438 (t : ℝ≥0) (y : M.F) : C.aux_decl_612 (t • y) = t • C.aux_decl_612 y := aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ t y
theorem aux_eq_lem_16084 (y : M.F) : (C.aux_decl_612 y).aux_sym_181 = y.aux_sym_181 := aux_sym_6440.aux_eq_lem_4859 _ _ _ y
theorem aux_eq_lem_3460 (y : M.F) : (C.aux_decl_612 y).aux_decl_3 = y.aux_decl_3 := aux_sym_6440.aux_eq_lem_5424 _ _ _ y
theorem aux_eq_lem_2609 (y : M.F) : aux_sym_2804 (C.aux_decl_612 y) = aux_sym_2804 y := (aux_sym_6440.aux_le_lem_396 _ _ _ y y).2
theorem dist_le_lem_320 (y y' : M.F) : dist (C.aux_decl_612 y) (C.aux_decl_612 y') ≤ dist y y' := by
  simpa [aux_decl_612] using (aux_sym_6440.aux_lem_22837 _ _ _).dist_le_mul y y'

def aux_sym_217 (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (aux_sym_6360 (C.up Unit j) - aux_sym_6360 (C.low Unit j))

private theorem sum_lem_30 (c : Fin C.n → ℝ) (y : M.F) : (C.aux_sym_76 c y).aux_sym_181 =
    ∑ j, (aux_sym_6129 (aux_sym_6440.aux_sym_294 (C.up Unit j)) y - aux_sym_6129 (aux_sym_6440.aux_sym_294 (C.low Unit j)) y) - C.aux_sym_217 c := by
  have hm : aux_sym_4249.aux_sym_127 (C.aux_sym_8744.Sub Unit) = ∑ j, (aux_sym_6360 (C.up Unit j) - aux_sym_6360 (C.low Unit j)) := by
    rw [aux_sym_4249.aux_sym_127, ← C.aux_eq_lem_11358 (S := fun _ => ⊤) fun _ => le_top, aux_eq_lem_4150, sum_eq_lem_488]
    simp only [top_inf_eq]
  have int := fun (S : M.Sub Unit) j => aux_sym_6440.integrable_le_lem_2 S (y.aux_sym_366 (-c j))
  have e : ∀ a, val ((C.aux_sym_76 c y).step a) - (if a ≤ 0 then aux_sym_4249.aux_sym_127 (C.aux_sym_8744.Sub Unit) else 0) =
      ∑ j, ((val (C.up Unit j ⊓ (y.aux_sym_366 (-c j)).step a) - if a ≤ 0 then val (C.up Unit j) else 0) -
        (val (C.low Unit j ⊓ (y.aux_sym_366 (-c j)).step a) - if a ≤ 0 then val (C.low Unit j) else 0)) := fun a => by
    rw [aux_lem_28541, aux_eq_lem_4150, sum_eq_lem_488, hm]
    simp only [aux_eq_lem_4150, aux_sym_6440.aux_sym_3903, sub_neg_eq_add, inf_comm (y.step _)]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [sub_zero]
  rw [aux_sym_6440.integral_le_lem_2]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => by exact (int _ j).sub (int _ j), aux_sym_217, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (int _ j) (int _ j), ← aux_sym_6440.integral_le_lem_47, ← aux_sym_6440.integral_le_lem_47, aux_sym_6440.aux_eq_lem_12527,
    aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_8348, aux_sym_6440.aux_eq_lem_8348, aux_eq_lem_4150, aux_eq_lem_4150]
  ring

theorem aux_eq_lem_4248 (c : Fin C.n → ℝ) (y : M.F) : (C.aux_sym_76 c y).aux_sym_181 = y.aux_sym_181 - C.aux_sym_217 c := by
  have h := C.sum_lem_30 0 y
  rw [aux_sym_9410, aux_eq_lem_16084] at h
  rw [sum_lem_30, h]
  simp [aux_sym_217]

theorem aux_lem_2157 (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.aux_decl_164 j (y.step a) ⊓ C.aux_decl_164 j (z.step b) ≤ C.aux_decl_164 j (y.step a ⊓ z.step b)) :
    C.aux_sym_76 c y ⊞₂ C.aux_sym_76 c' z = C.aux_sym_76 (c + c') (y ⊞₂ z) := by
  refine aux_sym_6440.aux_eq_lem_1030 (fun a b => ?_) (le_of_eq ?_)
  · rw [aux_lem_28541, aux_lem_28541, aux_lem_28541, aux_eq_lem_147, ← C.aux_eq_lem_8813 fun j => (y ⊞₂ z).step _]
    refine C.aux_le_lem_4370 fun j => C.aux_le_lem_9417 j ((h j _ _).trans (C.aux_le_lem_9417 j ?_))
    rw [show a + b + (c + c') j = a + c j + (b + c' j) by rw [Pi.add_apply]; ring]
    exact aux_sym_6440.aux_le_lem_6193 y z _ _
  · simp only [aux_eq_lem_4248, aux_sym_6440.aux_eq_lem_2289, aux_sym_217, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem aux_eq_lem_12916 (c c' : Fin C.n → ℝ) (y : M.F) : C.aux_sym_76 c 0 ⊞₂ C.aux_sym_76 c' y = C.aux_sym_76 (c + c') y := by
  rw [C.aux_lem_2157 c c', aux_sym_3680]
  intro j a b
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs
  · rw [top_inf_eq]; exact inf_le_right
  · rw [bot_inf_eq]; exact inf_le_left

theorem dist_le_lem_338 (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.aux_sym_76 c y) (C.aux_sym_76 c y') ≤ dist y y' := by
  have e : ∀ y, C.aux_sym_76 c y = C.aux_sym_76 c 0 ⊞₂ C.aux_decl_612 y := fun y => by rw [← aux_sym_9410, aux_eq_lem_12916, add_zero]
  rw [e y, e y']
  exact (dist_lem_19 _ _ _ _).trans (by simpa using C.dist_le_lem_320 y y')

theorem aux_eq_zero_lem_1576 {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.aux_sym_76 c z = 0 := by
  ext1
  funext a
  rw [aux_lem_28541, aux_sym_6440.aux_sym_8603]
  split_ifs with ha
  · exact C.aux_eq_lem_11358 fun j => (aux_eq_lem_16223 _).trans_le (h j _ (by linarith))
  · exact C.aux_eq_lem_1344 fun j => (h' j _ (by linarith [not_le.1 ha])).trans_eq (aux_eq_lem_16223 _).symm

end AuxNs3039

theorem aux_le_lem_4382 (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.AuxNs3039) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ aux_sym_2804 (C.aux_sym_76 c V) ≤ η := by
  obtain ⟨n, hn⟩ := ((aux_sym_6440.tendsto_nhds_lem_263 V).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(aux_sym_4249.aux_sym_127 (M.Sub Unit)) + 1 := by positivity
  set δ := η / 2 / (√(aux_sym_4249.aux_sym_127 (M.Sub Unit)) + 1) with aux_sym_5513
  have hδ : 0 < δ := by positivity
  set Z := (V.aux_decl_133 n).aux_decl_82 δ 0 hδ with aux_sym_5944
  have aux_sym_3679 : dist V Z ≤ η := by
    have h₁ := dist_triangle V (V.aux_decl_133 n) Z
    have h₂ := aux_sym_6440.dist_le_lem_299 (θ := 0) hδ (V.aux_decl_133 n)
    have h₃ : δ * √(aux_sym_4249.aux_sym_127 (M.Sub Unit)) ≤ η / 2 := by
      rw [aux_sym_5513, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    linarith
  have step : ∀ a, Z.step a = (V.aux_decl_133 n).step (δ * ⌈a / δ⌉) := fun a => by simp [aux_sym_5944]
  have aux_sym_7090 : ∀ k : ℤ, Z.step (δ * k) = (V.aux_decl_133 n).step (δ * k) := fun k => by
    rw [step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  obtain ⟨r, hr⟩ := exists_nat_ge ((n : ℝ) / δ)
  rw [div_le_iff₀ hδ] at hr
  let C : M.AuxNs3039 :=
    { n := 2 * r + 1
      c j := Z.step (δ * ((j : ℤ) - r : ℤ))
      anti i j h := Z.anti (by have : (i : ℕ) ≤ j := h; gcongr)
      first := by
        rw [aux_sym_7090]
        exact (aux_sym_6440.of_nnreal_lem_371 V n).low _ (by simp; linarith)
      last := by
        rw [aux_sym_7090]
        exact (aux_sym_6440.of_nnreal_lem_371 V n).high _ (by simp; linarith) }
  refine ⟨C, fun j => δ * ((j : ℤ) - r : ℤ), fun j => ?_, ?_⟩
  · change Z.step _ = ⊤ ∨ Z.step _ = ⊥ ∨ ∃ a, Z.step _ = V.step a
    rw [aux_sym_7090, aux_sym_6440.aux_sym_7525]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  · rw [aux_sym_2804, ← C.aux_eq_zero_lem_1576 (z := Z) (fun j a ha => Z.anti ha) fun j a ha => ?_]
    · exact (C.dist_le_lem_338 _ _ _).trans aux_sym_3679
    · change Z.step a ≤ Z.step (δ * (((j : ℕ) + 1 : ℕ) - r : ℤ))
      rw [aux_sym_7090, step]
      refine (V.aux_decl_133 n).anti (mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hδ.le)
      have : ((j : ℤ) - r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rwa [lt_div_iff₀' hδ])
      push_cast
      omega

end aux_sym_3844
end aux_sym_4249
