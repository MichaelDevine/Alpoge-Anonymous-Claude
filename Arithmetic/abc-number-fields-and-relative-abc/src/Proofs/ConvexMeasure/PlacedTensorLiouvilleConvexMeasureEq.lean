module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1244
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart25

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace PlacedTensorLiouville

theorem FilteredRingGrading.convex_measure_eq_lem_7232 {L : Type*} [CoreArithmeticExtendNs4 L] (y y' : FilteredRingGrading L) :
    (y ⊔ y').integrable_integral_eq_of_tendsto_lem + (y ⊓ y').integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem + y'.integrable_integral_eq_of_tendsto_lem := by
  simp only [FilteredRingGrading.integral_le_lem_112]
  rw [← integral_add (FilteredRingGrading.integrable_integral_lt_lem _) (FilteredRingGrading.integrable_integral_lt_lem _),
    ← integral_add (FilteredRingGrading.integrable_integral_lt_lem _) (FilteredRingGrading.integrable_integral_lt_lem _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [FilteredRingGrading.convex_measure_eq_lem_372, FilteredRingGrading.convex_measure_eq_lem_2732]
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (y.step a) (y'.step a)]

theorem FilteredRingGrading.convex_measure_lt_lem_362 {L : Type*} [CoreArithmeticExtendNs4 L] (y y' : FilteredRingGrading L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a
  simp only [FilteredRingGrading.convex_measure_eq_lem_372, FilteredRingGrading.convex_measure_eq_lem_2732, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs <;> simp

namespace Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem ConvexMeasureNs488.convex_measure_mem_lem_14 {s : Set (T.Sub ι)} (h : T.ConvexMeasureNs488 s S) (h' : T.ConvexMeasureNs488 s S') : S = S' :=
  le_antisymm (h.2.2 S' h'.1 h'.2.1) (h'.2.2 S h.1 h.2.1)

private theorem convex_measure_eq_lem_3024 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (S ⊔ S') + T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (S ⊓ S') = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S + T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' :=
  ConvexMeasureNs1682.convex_measure_eq_lem_3024 ⟨S, hS⟩ ⟨S', hS'⟩
end Closed2

namespace ConvexMeasureNs1244
variable {M : ConvexMeasureNs826.{0} ℚ} {T : Closed2} (b : ConvexMeasureNs1244 M T)

def ConvexMeasureNs2106 (y : M.F) (n : T.Sub Unit) : Prop := T.ConvexMeasureNs488 (Set.range fun β => T.tensorPower (-β) (b.IsPolynomialRingsExistsPred102 (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

private theorem convex_measure_le_lem_2116 (S : M.Sub Unit) : b.IsPolynomialRingsExistsPred102 S ∈ T.C Unit := (b.pure S).1.1

theorem ConvexMeasureNs2106.le (h : b.ConvexMeasureNs2106 y n) (β : ℝ) : T.tensorPower (-β) (b.IsPolynomialRingsExistsPred102 (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem ConvexMeasureNs2106.convex_measure_le_lem_3632 (h : b.ConvexMeasureNs2106 y n) : b.IsPolynomialRingsExistsPred102 (y.step 0) ≤ n := by
  simpa only [neg_zero, Closed2.convex_measure_mem_lem_46 (convex_measure_le_lem_2116 _)] using h.le 0

theorem ConvexMeasureNs2106.mono (h : b.ConvexMeasureNs2106 y n) (h' : b.ConvexMeasureNs2106 y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 _ h'.1 <| Set.forall_mem_range.2 fun β =>
    ((Closed2.submodule_abs_le_lem_32 _ (convex_measure_le_lem_2116 _) (convex_measure_le_lem_2116 _)).2 (b.IsPolynomialRingsExistsPred102.mono (le β))).trans (h'.le β)

theorem ConvexMeasureNs2106.convex_measure_eq_lem_126 (h : b.ConvexMeasureNs2106 y n) (c : ℝ) : b.ConvexMeasureNs2106 (y.convex_measure_eq_lem_126 c) (T.tensorPower (-c) n) := by
  have term : ∀ β, T.tensorPower (-(β + c)) (b.IsPolynomialRingsExistsPred102 ((y.convex_measure_eq_lem_126 c).step (β + c))) =
      T.tensorPower (-c) (T.tensorPower (-β) (b.IsPolynomialRingsExistsPred102 (y.step β))) := fun β => by
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, add_sub_cancel_right, ← Closed2.core_arithmetic_eq_lem_15122 _ _ (convex_measure_le_lem_2116 _), neg_add, add_comm]
  refine ⟨T.submodule_lt_lem_10 _ _ h.1, ?_, fun B hB up => ?_⟩
  · refine Set.forall_mem_range.2 ((add_right_surjective c).forall.2 fun β => ?_)
    rw [term]
    exact (Closed2.submodule_abs_le_lem_32 _ (T.submodule_lt_lem_10 _ _ (convex_measure_le_lem_2116 _)) h.1).2 (h.le β)
  · have back : B = T.tensorPower (-c) (T.tensorPower c B) := by rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ hB, neg_add_cancel, Closed2.convex_measure_mem_lem_46 hB]
    have h_eq_hyp_5226 := T.submodule_lt_lem_10 c B hB
    rw [back, Closed2.submodule_abs_le_lem_32 _ h.1 h_eq_hyp_5226]
    refine h.2.2 _ h_eq_hyp_5226 (Set.forall_mem_range.2 fun    β => ?_)
    rw [← Closed2.submodule_abs_le_lem_32 (-c) (T.submodule_lt_lem_10 _ _ (convex_measure_le_lem_2116    _)) h_eq_hyp_5226, ← back, ← term]
    exact up _ ⟨β + c, rfl⟩

variable (hm : M.mass_2 = 1)
include hm

theorem convex_measure_mem_lem_194 : b.ConvexMeasureNs2106 0 T.o := by
  have ho : T.o ∈ T.C Unit := CoreArithmeticNs170.Sub.matrix_mem_lem_262 T.o ▸ Closed2.convex_measure_le_lem_3976
  have top : b.IsPolynomialRingsExistsPred102 (⊤ : M.Sub Unit) = T.o := (b.core_arithmetic_eq_lem_14748 hm).trans (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _)
  refine ⟨ho, Set.forall_mem_range.2 fun β => ?_, fun B _ up => ?_⟩
  · rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs with hβ
    · rw [top]
      exact T.polynomial_rings_le_lem_388 _ (neg_nonneg.2 hβ) _ ho
    · rw [b.matrix_eq_lem_1346, Closed2.convex_measure_mem_lem_446]
      exact bot_le
  · simpa only [FilteredRingGrading.convex_measure_ne_zero_lem_168, le_refl, ite_true, top, neg_zero, Closed2.convex_measure_mem_lem_46 ho] using up _ ⟨0, rfl⟩

variable (b) in
theorem convex_measure_exists_lem_110 (y : M.F) : ∃ n ∈ T.L Unit, b.ConvexMeasureNs2106 y n ∧ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n = y.integrable_integral_eq_of_tendsto_lem := by
  have mass : mass_2 (M.Sub Unit) = 1 := hm
  have e : (fun β => T.artinGaloisDef_56 (b.IsPolynomialRingsExistsPred102 (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then PlacedTensorLiouville.mass_2 (M.Sub Unit) else 0 := by
    simp only [(b.pure _).2, Fintype.card_unit, Nat.cast_one, mass, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  rw [FilteredRingGrading.integral_le_lem_112, ← e]
  exact Closed2.card_integral_exists_of_integrable_lem (fun β => (b.pure _).1) (fun _ _ le => b.IsPolynomialRingsExistsPred102.mono (y.anti le))
    (e ▸ FilteredRingGrading.integrable_integral_lt_lem y)

theorem ConvexMeasureNs2106.convex_measure_mem_lem_12 (h : b.ConvexMeasureNs2106 y n) : n ∈ T.L Unit :=
  let ⟨_, mem, h', _⟩ := b.convex_measure_exists_lem_110 hm y
  Closed2.ConvexMeasureNs488.convex_measure_mem_lem_14 h' h ▸ mem

theorem ConvexMeasureNs2106.convex_measure_eq_lem_7024 (h : b.ConvexMeasureNs2106 y n) : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n = y.integrable_integral_eq_of_tendsto_lem :=
  let ⟨_, _, h', convex_measure_eq_lem_7024⟩ := b.convex_measure_exists_lem_110 hm y
  Closed2.ConvexMeasureNs488.convex_measure_mem_lem_14 h' h ▸ convex_measure_eq_lem_7024

theorem ConvexMeasureNs2106.convex_measure_eq_lem_4612 (h : b.ConvexMeasureNs2106 y n) : b.ConvexMeasureNs2106 (y ⊔ 0) (n ⊔ T.o) := by
  have zero := convex_measure_mem_lem_194 (b := b) hm
  obtain ⟨N, -, hN, -⟩ := b.convex_measure_exists_lem_110 hm (y ⊔ 0)
  suffices e : N = n ⊔ T.o from e ▸ hN
  refine le_antisymm (hN.2.2 _ ((T.C _).sup_mem h.1 zero.1) (Set.forall_mem_range.2 fun β => ?_))
    (sup_le (h.mono hN le_sup_left) (zero.mono hN le_sup_right))
  have term := zero.le β
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168] at term
  rw [FilteredRingGrading.convex_measure_eq_lem_372, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs at term ⊢
  · exact le_sup_of_le_right (by rwa [sup_top_eq])
  · exact le_sup_of_le_left (by simpa only [sup_bot_eq] using h.le β)

theorem ConvexMeasureNs2106.convex_measure_eq_lem_1466 (h : b.ConvexMeasureNs2106 y n) : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊓ T.o) = (y ⊓ 0).integrable_integral_eq_of_tendsto_lem := by
  have zero := convex_measure_mem_lem_194 (b := b) hm
  have e := Closed2.convex_measure_eq_lem_3024 (h.convex_measure_mem_lem_12 hm) (zero.convex_measure_mem_lem_12 hm)
  rw [(h.convex_measure_eq_lem_4612 hm).convex_measure_eq_lem_7024 hm, h.convex_measure_eq_lem_7024 hm, zero.convex_measure_eq_lem_7024 hm] at e
  linarith [FilteredRingGrading.convex_measure_eq_lem_7232 y 0]

theorem ConvexMeasureNs2106.convex_measure_prop_lem_8 (h : b.ConvexMeasureNs2106 y n) (h' : b.ConvexMeasureNs2106 y' n') (e : (y ⊔ y').integrable_integral_eq_of_tendsto_lem ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊔ n')) :
    b.ConvexMeasureNs2106 (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, mem, hm', convex_measure_eq_lem_7024⟩ := b.convex_measure_exists_lem_110 hm (y ⊓ y')
  refine Closed2.matrix_linear_eq_lem_7400 mem ((T.L _).inf_mem (h.convex_measure_mem_lem_12 hm) (h'.convex_measure_mem_lem_12 hm))
    (le_inf (hm'.mono h inf_le_left) (hm'.mono h' inf_le_right)) ?_ ▸ hm'
  have matrix_linear_exists_of_matrix_lem_30 := Closed2.convex_measure_eq_lem_3024 (h.convex_measure_mem_lem_12 hm) (h'.convex_measure_mem_lem_12 hm)
  rw [h.convex_measure_eq_lem_7024 hm, h'.convex_measure_eq_lem_7024 hm] at matrix_linear_exists_of_matrix_lem_30
  linarith [FilteredRingGrading.convex_measure_eq_lem_7232 y y']

theorem ConvexMeasureNs2106.convex_measure_le_lem_1414 (h : b.ConvexMeasureNs2106 y n) (h' : b.ConvexMeasureNs2106 y' n')
    (e : (y ⊔ y').integrable_integral_eq_of_tendsto_lem ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊔ n')) : b.IsPolynomialRingsExistsPred102 (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  have ho := (convex_measure_mem_lem_194 (b := b) hm).convex_measure_mem_lem_12 hm
  have hn := (T.L _).inf_mem (h.convex_measure_mem_lem_12 hm) ho
  have hn' := (T.L _).inf_mem (h'.convex_measure_mem_lem_12 hm) ho
  obtain ⟨N, mem, hN, -⟩ := b.convex_measure_exists_lem_110 hm (y ⊔ y')
  have eq : n ⊓ T.o ⊔ n' ⊓ T.o = N ⊓ T.o := by
    refine Closed2.matrix_linear_eq_lem_7400 ((T.L _).sup_mem hn hn') ((T.L _).inf_mem mem ho)
      (sup_le (inf_le_inf_right _ (h.mono hN le_sup_left)) (inf_le_inf_right _ (h'.mono hN le_sup_right))) ?_
    have matrix_linear_exists_of_matrix_lem_30 := Closed2.convex_measure_eq_lem_3024 hn hn'
    have h_eq_hyp_2446 := FilteredRingGrading.convex_measure_eq_lem_7232 (y ⊓ 0) (y' ⊓ 0)
    rw [← inf_inf_distrib_right, h.convex_measure_eq_lem_1466 hm, h'.convex_measure_eq_lem_1466 hm, (h.convex_measure_prop_lem_8 hm h' e).convex_measure_eq_lem_1466 hm] at matrix_linear_exists_of_matrix_lem_30
    rw [← inf_inf_distrib_right, ← FilteredRingGrading.convex_measure_lt_lem_362] at h_eq_hyp_2446
    rw [hN.convex_measure_eq_lem_1466 hm]
    linarith
  rw [eq]
  exact le_inf hN.convex_measure_le_lem_3632 ((b.pure _).1.2.1.trans (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _).le)
end ConvexMeasureNs1244

end PlacedTensorLiouville
