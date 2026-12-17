module

public import Proofs.Measure.MeasurePolyMatrix7
import Proofs.Measure.MeasurableMeasureIntegrableLe13
import Proofs.Measure.MeasureIntegralFilterEq
import Proofs.Matrix.MatrixEnnrealNnrealEq2
import Proofs.Measure.MeasureIntegralFilter3

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
theorem AuxNs639.aux_lem_250 {L : Type*} [aux_sym_7861 L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    AuxNs639 f := by
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := high
  have int := aux_sym_6440.integrable_lem_3 anti (R := max (-a) b)
    (fun c hc => top_unique (ha.ge.trans (anti (by linarith [le_max_left (-a) b]))))
    (fun c hc => bot_unique ((anti ((le_max_right _ _).trans hc.le)).trans hb.le))
  refine ⟨anti, fun c => le_antisymm (le_iInf₂ fun d hd => anti (le_of_lt hd)) ?_,
    top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le), int.1, int.2⟩
  obtain ⟨ε, hε, const⟩ := left c
  exact iInf₂_le_of_le (c - ε / 2) (sub_lt_self c (half_pos hε)) (const _ ⟨by linarith, by linarith⟩).le

namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section
variable {J : Type} [Fintype J]
theorem aux_iff_lem_857 (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (aux_sym_3244 A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 :=
  aux_sym_3844.i_inf_iff_lem_3.trans (forall_congr' fun j => AuxStruct26.Sub.aux_iff_lem_777 (f := fun _ : Unit => j))
theorem sum_eq_lem_866 (A : J → M.Sub Unit) : aux_sym_3844.aux_sym_6360 (aux_sym_3244 A) = ∑ j, aux_sym_3844.aux_sym_6360 (A j) := by
  have e : aux_sym_3244 A = (AuxStruct26.Sub.aux_decl_151 A).aux_sym_254 (aux_sym_10991 K (Equiv.uniqueProd J Unit)) := AuxStruct26.Sub.ext fun x => by
    rw [aux_iff_lem_857, AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_sym_46]
    rfl
  rw [e, aux_sym_3844.aux_eq_lem_7229, aux_sym_3844.sum_eq_lem_443]
theorem aux_eq_lem_2707 (A B : J → M.Sub Unit) : aux_sym_3244 A ⊓ aux_sym_3244 B = aux_sym_3244 fun j => A j ⊓ B j := AuxStruct26.Sub.ext fun x =>
  ((and_congr (aux_iff_lem_857 A x) (aux_iff_lem_857 B x)).trans forall_and.symm).trans (aux_iff_lem_857 (fun j => A j ⊓ B j) x).symm
theorem aux_le_lem_1151 {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : aux_sym_3244 A ≤ aux_sym_3244 B :=
  fun x hx => (aux_iff_lem_857 B x).2 fun j => h j ((aux_iff_lem_857 A x).1 hx j)
theorem aux_eq_lem_13467 : aux_sym_3244 (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  top_unique fun x _ => (aux_iff_lem_857 _ x).2 fun _ => trivial
theorem aux_eq_lem_12432 : aux_sym_3244 (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  bot_unique fun x hx => funext fun j => congrFun ((aux_iff_lem_857 _ x).1 hx j) ()
theorem aux_lem_11643 (x : J → M.F) : AuxNs639 fun a => aux_sym_3244 fun j => (x j).step a :=
  aux_sym_6440.of_sum_lem_3 (f := aux_sym_3244) (fun _ _ => aux_le_lem_1151) aux_eq_lem_13467 aux_eq_lem_12432
    (fun U V _ => by simp only [aux_sym_3844.aux_eq_lem_4150, sum_eq_lem_866, Finset.sum_sub_distrib, le_refl]) x
def auxDef_11050 (x : J → M.F) : aux_sym_6440 (M.Sub J) := (aux_lem_11643 x).aux_sym_4638
private theorem aux_eq_lem_15927 (x : J → M.F) (a : ℝ) : (auxDef_11050 x).step a = aux_sym_3244 fun j => (x j).step a := rfl
private theorem sum_eq_lem_553 (x y : J → M.F) : aux_sym_6440.aux_decl_825 (auxDef_11050 x) (auxDef_11050 y) = ∑ j, aux_sym_6440.aux_decl_825 (x j) (y j) :=
  aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => by
    rw [aux_eq_lem_15927, aux_eq_lem_15927, aux_eq_lem_2707, aux_sym_3844.aux_eq_lem_4150, sum_eq_lem_866, Measure.real, Measure.finsetSum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun j _ => aux_sym_6440.aux_eq_lem_1601 (x j) (y j) a b
private theorem sum_eq_lem_538 (x : J → M.F) : (auxDef_11050 x).aux_sym_181 = ∑ j, (x j).aux_sym_181 := by
  simp only [fun j => aux_sym_6440.integral_eq_lem_109 (x j) (x j), aux_sym_6440.integral_eq_lem_109 (auxDef_11050 x) (auxDef_11050 x), sum_eq_lem_553]
  exact integral_finsetSum_measure fun j _ => aux_sym_6440.integrable_lem_87 _ _
theorem sum_eq_lem_72 (x y : J → M.F) : aux_sym_6129 (auxDef_11050 x) (auxDef_11050 y) = ∑ j, aux_sym_6129 (x j) (y j) := by
  simp only [aux_sym_6440.aux_sym_4277, sum_eq_lem_553]
  exact integral_finsetSum_measure fun j _ => aux_sym_6440.integrable_lem_9 _ _
theorem aux_eq_lem_11135 (x y : J → M.F) : auxDef_11050 x ⊞₂ auxDef_11050 y = auxDef_11050 fun j => x j ⊞₂ y j := by
  refine aux_sym_6440.aux_eq_lem_1030 (fun a b => ?_) ?_
  · rw [aux_eq_lem_15927, aux_eq_lem_15927, aux_eq_lem_2707]
    exact aux_le_lem_1151 fun j => aux_sym_6440.aux_le_lem_6193 _ _ a b
  · simp only [sum_eq_lem_538, aux_sym_6440.aux_eq_lem_2289, Finset.sum_add_distrib, le_refl]
theorem eq_of_nnreal_lem_24 (c : ℝ≥0) (x : J → M.F) : c • auxDef_11050 x = auxDef_11050 fun j => c • x j := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  simp only [aux_eq_lem_15927, aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_lem_33349, aux_sym_6440.aux_sym_7735]
  split_ifs
  exacts [aux_eq_lem_13467.symm, aux_eq_lem_12432.symm, rfl]
end

private theorem AuxNs2652.aux_lem_230 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) : z.AuxNs381 R := MeasureIntegralNs26.AuxNs5847.aux_sym_7862 h.1 h.2.1 h.2.2
private theorem aux_lem_16468 {z : M.F} {R : ℕ} (h : MeasureIntegralNs26.AuxNs5847 z) {r : ℝ} (hr : z.AuxNs381 r) (le : r ≤ R) :
    AuxNs2652 z R := ⟨h, hr.low _ (neg_le_neg le), hr.high _ (by linarith)⟩
private theorem aux_lem_14072 (R : ℕ) (z : M.F) (a : ℝ) : (aux_decl_664 R z).step a = (z.aux_decl_133 R).step (⌈a⌉ : ℤ) := by
  simp only [aux_decl_664, aux_sym_6440.aux_eq_lem_12189, sub_zero, div_one, one_mul, zero_add]
theorem aux_lem_6400 (R : ℕ) (z : M.F) : AuxNs2652 (aux_decl_664 R z) R := by
  have range := aux_sym_6440.of_nnreal_lem_371 z R
  refine ⟨fun a => by rw [aux_lem_14072, aux_lem_14072, Int.ceil_intCast], ?_, ?_⟩ <;> rw [aux_lem_14072]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)
theorem AuxNs2652.aux_decl_664 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) : aux_decl_664 R z = z :=
  aux_sym_6440.ext (funext fun a => by rw [aux_lem_14072, aux_sym_6440.AuxNs381.aux_eq_lem_10710 (R := R) h.aux_lem_230, ← h.1 a])
theorem AuxNs2652.mono {z : M.F} {R R' : ℕ} (h : AuxNs2652 z R) (hR : R ≤ R') : AuxNs2652 z R' :=
  aux_lem_16468 h.1 h.aux_lem_230 (Nat.cast_le.2 hR)
theorem AuxNs2652.aux_sym_256 : AuxNs2652 (0 : M.F) 0 :=
  ⟨MeasureIntegralNs26.AuxNs5847.aux_sym_256, aux_sym_6440.aux_eq_lem_12571 (by simp), aux_sym_6440.aux_eq_lem_3421 (by simp)⟩
theorem AuxNs2652.box {z z' : M.F} {R R' : ℕ} (h : AuxNs2652 z R) (h' : AuxNs2652 z' R') : AuxNs2652 (z ⊞₂ z') (R + R') :=
  aux_lem_16468 (MeasureIntegralNs26.AuxNs5847.box h.1 h'.1) (MeasureIntegralNs26.aux_lem_31970 h.aux_lem_230 h'.aux_lem_230) (Nat.cast_add R R').ge
theorem AuxNs2652.aux_lem_27740 {z z' : M.F} {R R' : ℕ} (h : AuxNs2652 z R) (h' : AuxNs2652 z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [MeasureIntegralNs26.AuxNs5847.aux_lem_27740 h.1 h'.1, Int.ceil_intCast]
theorem AuxNs2652.smul {z : M.F} {R : ℕ} (h : AuxNs2652 z R) (n : ℕ) : AuxNs2652 ((n : ℝ≥0) • z) (n * R) :=
  aux_lem_16468 (MeasureIntegralNs26.AuxNs5847.smul h.1 n) (h.aux_lem_230.smul n) (by simp)
theorem AuxNs2652.aux_sym_366 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) (q : ℤ) : AuxNs2652 (z.aux_sym_366 q) (R + q.natAbs) := by
  have abs : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨MeasureIntegralNs26.AuxNs5847.aux_sym_366 h.1 q, h.aux_lem_230.low _ ?_, h.aux_lem_230.high _ ?_⟩ <;> rw [Nat.cast_add, abs]
  · linarith [neg_abs_le (q : ℝ)]
  · linarith [le_abs_self (q : ℝ)]
theorem AuxNs2652.aux_sym_5814 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) :
    z.aux_sym_181 + R * M.aux_sym_127 = ∑ i ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (z.step (R - i)) :=
  MeasureIntegralNs26.AuxNs5847.aux_sym_5814 h.1 h.aux_lem_230
theorem AuxNs2652.aux_sym_9005 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) :
    aux_sym_2804 z ^ 2 = R ^ 2 * M.aux_sym_127 + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * aux_sym_3844.aux_sym_6360 (z.step (R - i)) :=
  MeasureIntegralNs26.AuxNs5847.aux_sym_9005 h.1 h.aux_lem_230
theorem AuxNs2652.aux_eq_lem_11018 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) (S : M.Sub Unit) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z + R * aux_sym_3844.aux_sym_6360 S = ∑ i ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ z.step (R - i)) :=
  MeasureIntegralNs26.AuxNs5847.aux_eq_lem_11018 h.1 h.aux_lem_230 S

end aux_sym_10033
end aux_sym_4249
