module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureNs1244
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace PlacedTensorLiouville

theorem FilteredRingGrading.convex_measure_eq_lem_7232 {L : Type*} [CoreArithmeticExtendNs4 L] (y y' : FilteredRingGrading L) :
    (y ⊔ y').integrable_integral_eq_of_tendsto_lem + (y ⊓ y').integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem + y'.integrable_integral_eq_of_tendsto_lem := by
  simp only [FilteredRingGrading.integral_le_lem_112, ← integral_add (FilteredRingGrading.integrable_integral_lt_lem _) (FilteredRingGrading.integrable_integral_lt_lem _)]
  congr 1; funext a; have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (y.step a) (y'.step a); simp only [FilteredRingGrading.convex_measure_eq_lem_372, FilteredRingGrading.convex_measure_eq_lem_2732]; linarith

theorem FilteredRingGrading.convex_measure_lt_lem_362 {L : Type*} [CoreArithmeticExtendNs4 L] (y y' : FilteredRingGrading L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a; simp only [FilteredRingGrading.convex_measure_eq_lem_2732, FilteredRingGrading.convex_measure_eq_lem_372, FilteredRingGrading.convex_measure_ne_zero_lem_168]; split_ifs <;> simp

namespace Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem ConvexMeasureNs488.convex_measure_mem_lem_14 {s : Set (T.Sub ι)} (h : T.ConvexMeasureNs488 s S) (h' : T.ConvexMeasureNs488 s S') : S = S' :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

private theorem convex_measure_eq_lem_3024 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (S ⊔ S') + T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (S ⊓ S') = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S + T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' :=
  T.toConvexMeasureNs1682.convex_measure_eq_lem_3024 ⟨S, hS⟩ ⟨S', hS'⟩

private theorem convex_measure_eq_lem_3576 (t : ℝ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.ConvexMeasureNs488 s S) :
    T.ConvexMeasureNs488 ((fun A => T.tensorPower t A) '' s) (T.tensorPower t S) := by
  refine ⟨T.submodule_lt_lem_10 t S h.1, ?_, fun B hB ub => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩; exact (submodule_abs_le_lem_32 t (hs A hA) h.1).2 (h.2.1 A hA)
  · have hB' := T.submodule_lt_lem_10 (-t) B hB
    have e : T.tensorPower t (T.tensorPower (-t) B) = B := by rw [← core_arithmetic_eq_lem_15122 _ _ hB, add_neg_cancel, convex_measure_mem_lem_46 hB]
    rw [← e, submodule_abs_le_lem_32 t h.1 hB']
    exact h.2.2 _ hB' fun A hA => (submodule_abs_le_lem_32 t (hs A hA) hB').1 (by rw [e]; exact ub _ ⟨A, hA, rfl⟩)

private theorem convex_measure_mem_lem_102 : T.o ∈ T.C Unit := by simpa only [matrix_mem_lem_262] using (convex_measure_le_lem_3976 : T.o.pow Unit ∈ T.C Unit)
private theorem core_arithmetic_le_lem_4830 : T.o ∈ T.L Unit := by simpa only [matrix_mem_lem_262] using T.matrix_mem_lem_52 Unit
private theorem convex_measure_eq_zero_lem_570 : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 T.o = 0 := by simpa only [matrix_mem_lem_262] using T.toConvexMeasureNs1682.convex_measure_eq_zero_lem_570 Unit

end Closed2

namespace ConvexMeasureNs1244
variable {M : ConvexMeasureNs826.{0} ℚ} {T : Closed2} (b : ConvexMeasureNs1244 M T)

private theorem convex_measure_le_lem_2116 (S : M.Sub Unit) : b.IsPolynomialRingsExistsPred102 S ∈ T.C Unit := (b.pure S).1.1
private theorem matrix_le_lem_110 (S : M.Sub Unit) : b.IsPolynomialRingsExistsPred102 S ≤ T.o := (b.pure S).1.2.1.trans_eq (Closed2.matrix_mem_lem_262 _)

def ConvexMeasureNs2106 (y : M.F) (n : T.Sub Unit) : Prop := T.ConvexMeasureNs488 (Set.range fun β => T.tensorPower (-β) (b.IsPolynomialRingsExistsPred102 (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

theorem ConvexMeasureNs2106.le (h : b.ConvexMeasureNs2106 y n) (β : ℝ) : T.tensorPower (-β) (b.IsPolynomialRingsExistsPred102 (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem ConvexMeasureNs2106.convex_measure_le_lem_3632 (h : b.ConvexMeasureNs2106 y n) : b.IsPolynomialRingsExistsPred102 (y.step 0) ≤ n := by
  have := h.le 0; rwa [neg_zero, Closed2.convex_measure_mem_lem_46 (b.convex_measure_le_lem_2116 _)] at this

theorem ConvexMeasureNs2106.mono (h : b.ConvexMeasureNs2106 y n) (h' : b.ConvexMeasureNs2106 y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 n' h'.1 <| by
    rintro _ ⟨β, rfl⟩; exact ((Closed2.submodule_abs_le_lem_32 _ (b.convex_measure_le_lem_2116 _) (b.convex_measure_le_lem_2116 _)).2 (b.IsPolynomialRingsExistsPred102.mono (le β))).trans (h'.le β)

theorem ConvexMeasureNs2106.convex_measure_eq_lem_126 (h : b.ConvexMeasureNs2106 y n) (c : ℝ) : b.ConvexMeasureNs2106 (y.convex_measure_eq_lem_126 c) (T.tensorPower (-c) n) := by
  unfold ConvexMeasureNs2106
  convert Closed2.convex_measure_eq_lem_3576 (-c) (by rintro _ ⟨β, rfl⟩; exact T.submodule_lt_lem_10 _ _ (b.convex_measure_le_lem_2116 _)) h using 1
  rw [← Set.range_comp, ← (Equiv.addRight c).surjective.range_comp]
  congr 1; funext β
  show T.tensorPower (-(β + c)) (b.IsPolynomialRingsExistsPred102 (y.step (β + c - c))) = T.tensorPower (-c) (T.tensorPower (-β) (b.IsPolynomialRingsExistsPred102 (y.step β)))
  rw [add_sub_cancel_right, ← Closed2.core_arithmetic_eq_lem_15122 _ _ (b.convex_measure_le_lem_2116 _), neg_add_rev]

variable (hm : M.mass_2 = 1)
include hm

variable (b) in
theorem convex_measure_exists_lem_110 (y : M.F) : ∃ n ∈ T.L Unit, b.ConvexMeasureNs2106 y n ∧ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n = y.integrable_integral_eq_of_tendsto_lem := by
  have f : (fun β => T.artinGaloisDef_56 (b.IsPolynomialRingsExistsPred102 (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then PlacedTensorLiouville.mass_2 (M.Sub Unit) else 0 := by
    funext β; rw [(b.pure _).2, ← ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.sum_mem_lem_2074, hm, Fintype.card_unit, Nat.cast_one]
  obtain ⟨n, hn, hj, core_arithmetic_eq_lem_15176⟩ := Closed2.card_integral_exists_of_integrable_lem (fun β => (b.pure (y.step β)).1)
    (fun β β' h => b.IsPolynomialRingsExistsPred102.mono (y.anti h)) (by rw [f]; exact y.integrable_integral_lt_lem)
  exact ⟨n, hn, hj, by rw [core_arithmetic_eq_lem_15176, f, ← FilteredRingGrading.integral_le_lem_112]⟩

theorem convex_measure_mem_lem_194 : b.ConvexMeasureNs2106 0 T.o := by
  obtain ⟨n, hn, hj, core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_110 b hm 0
  have := hj.convex_measure_le_lem_3632
  simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, b.core_arithmetic_eq_lem_14748 hm, Closed2.matrix_mem_lem_262] at this
  rwa [Closed2.matrix_linear_eq_lem_7400 Closed2.core_arithmetic_le_lem_4830 hn this (by rw [core_arithmetic_eq_lem_15176, FilteredRingGrading.convex_measure_eq_zero_lem_854, Closed2.convex_measure_eq_zero_lem_570])]

theorem ConvexMeasureNs2106.convex_measure_mem_lem_12 (h : b.ConvexMeasureNs2106 y n) : n ∈ T.L Unit := by
  obtain ⟨n', hn', h', -⟩ := convex_measure_exists_lem_110 b hm y; rwa [Closed2.ConvexMeasureNs488.convex_measure_mem_lem_14 h h']

theorem ConvexMeasureNs2106.convex_measure_eq_lem_7024 (h : b.ConvexMeasureNs2106 y n) : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n = y.integrable_integral_eq_of_tendsto_lem := by
  obtain ⟨n', -, h', core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_110 b hm y; rwa [Closed2.ConvexMeasureNs488.convex_measure_mem_lem_14 h h']

theorem ConvexMeasureNs2106.convex_measure_eq_lem_4612 (h : b.ConvexMeasureNs2106 y n) : b.ConvexMeasureNs2106 (y ⊔ 0) (n ⊔ T.o) := by
  have term : ∀ β, T.tensorPower (-β) (b.IsPolynomialRingsExistsPred102 ((y ⊔ 0).step β)) =
      if β ≤ 0 then T.tensorPower (-β) T.o else T.tensorPower (-β) (b.IsPolynomialRingsExistsPred102 (y.step β)) := fun β => by
    rw [FilteredRingGrading.convex_measure_eq_lem_372, FilteredRingGrading.convex_measure_ne_zero_lem_168]; split_ifs <;> simp [b.core_arithmetic_eq_lem_14748 hm, Closed2.matrix_mem_lem_262]
  refine ⟨(T.C Unit).sup_mem h.1 Closed2.convex_measure_mem_lem_102, ?_, fun B hB ub => sup_le (h.2.2 B hB ?_) ?_⟩
  · rintro _ ⟨β, rfl⟩; simp only [term]; split_ifs
    exacts [(T.polynomial_rings_le_lem_388 _ (by linarith) _ Closed2.convex_measure_mem_lem_102).trans le_sup_right, (h.le β).trans le_sup_left]
  · rintro _ ⟨β, rfl⟩; have := ub _ ⟨β, rfl⟩; simp only [term] at this; split_ifs at this
    exacts [((Closed2.submodule_abs_le_lem_32 _ (b.convex_measure_le_lem_2116 _) Closed2.convex_measure_mem_lem_102).2 (b.matrix_le_lem_110 _)).trans this, this]
  · simpa [Closed2.convex_measure_mem_lem_46 Closed2.convex_measure_mem_lem_102] using (term 0).symm.trans_le (ub _ ⟨0, rfl⟩)

theorem ConvexMeasureNs2106.convex_measure_eq_lem_1466 (h : b.ConvexMeasureNs2106 y n) : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊓ T.o) = (y ⊓ 0).integrable_integral_eq_of_tendsto_lem := by
  have e := Closed2.convex_measure_eq_lem_3024 (h.convex_measure_mem_lem_12 hm) Closed2.core_arithmetic_le_lem_4830
  have := FilteredRingGrading.convex_measure_eq_lem_7232 y 0
  rw [(h.convex_measure_eq_lem_4612 hm).convex_measure_eq_lem_7024 hm, h.convex_measure_eq_lem_7024 hm, Closed2.convex_measure_eq_zero_lem_570] at e; rw [FilteredRingGrading.convex_measure_eq_zero_lem_854] at this; linarith

theorem ConvexMeasureNs2106.convex_measure_prop_lem_8 (h : b.ConvexMeasureNs2106 y n) (h' : b.ConvexMeasureNs2106 y' n') (e : (y ⊔ y').integrable_integral_eq_of_tendsto_lem ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊔ n')) :
    b.ConvexMeasureNs2106 (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, h_log_supp_eq_hyp_4, hj, core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_110 b hm (y ⊓ y')
  have mod := Closed2.convex_measure_eq_lem_3024 (h.convex_measure_mem_lem_12 hm) (h'.convex_measure_mem_lem_12 hm)
  have := FilteredRingGrading.convex_measure_eq_lem_7232 y y'
  rw [h.convex_measure_eq_lem_7024 hm, h'.convex_measure_eq_lem_7024 hm] at mod
  rwa [← Closed2.matrix_linear_eq_lem_7400 h_log_supp_eq_hyp_4 ((T.L Unit).inf_mem (h.convex_measure_mem_lem_12 hm) (h'.convex_measure_mem_lem_12 hm))
    (le_inf (hj.mono h inf_le_left) (hj.mono h' inf_le_right)) (by rw [core_arithmetic_eq_lem_15176]; linarith)]

theorem ConvexMeasureNs2106.convex_measure_le_lem_1414 (h : b.ConvexMeasureNs2106 y n) (h' : b.ConvexMeasureNs2106 y' n')
    (e : (y ⊔ y').integrable_integral_eq_of_tendsto_lem ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊔ n')) : b.IsPolynomialRingsExistsPred102 (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  obtain ⟨N, hN, hj, -⟩ := convex_measure_exists_lem_110 b hm (y ⊔ y')
  have ho {x} (hx : x ∈ T.L Unit) : x ⊓ T.o ∈ T.L Unit := (T.L Unit).inf_mem hx Closed2.core_arithmetic_le_lem_4830
  have m1 := Closed2.convex_measure_eq_lem_3024 (ho (h.convex_measure_mem_lem_12 hm)) (ho (h'.convex_measure_mem_lem_12 hm))
  rw [inf_inf_inf_comm, inf_idem, (h.convex_measure_prop_lem_8 hm h' e).convex_measure_eq_lem_1466 hm, h.convex_measure_eq_lem_1466 hm, h'.convex_measure_eq_lem_1466 hm] at m1
  have log_sum_prod_exists_lem := FilteredRingGrading.convex_measure_eq_lem_7232 (y ⊓ 0) (y' ⊓ 0)
  rw [← FilteredRingGrading.convex_measure_lt_lem_362, inf_inf_inf_comm, inf_idem] at log_sum_prod_exists_lem
  rw [Closed2.matrix_linear_eq_lem_7400 ((T.L Unit).sup_mem (ho (h.convex_measure_mem_lem_12 hm)) (ho (h'.convex_measure_mem_lem_12 hm))) (ho hN)
    (sup_le (inf_le_inf_right _ (h.mono hj le_sup_left)) (inf_le_inf_right _ (h'.mono hj le_sup_right)))
    (by rw [hj.convex_measure_eq_lem_1466 hm]; linarith), ← FilteredRingGrading.convex_measure_eq_lem_372]
  exact le_inf hj.convex_measure_le_lem_3632 (b.matrix_le_lem_110 _)
end ConvexMeasureNs1244

end PlacedTensorLiouville
