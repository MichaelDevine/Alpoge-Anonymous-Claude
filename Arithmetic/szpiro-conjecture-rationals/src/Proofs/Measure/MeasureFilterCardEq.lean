module

public import Proofs.Measure.MeasureMatrixFilterDefs
public import Proofs.Matrix.MatrixSubmoduleFilterEq
import Proofs.Measure.MeasurableMeasureIntegrableLe13

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace aux_sym_4249

theorem aux_sym_6440.aux_eq_lem_15595 {L : Type*} [aux_sym_7861 L] (y y' : aux_sym_6440 L) :
    (y ⊔ y').aux_sym_181 + (y ⊓ y').aux_sym_181 = y.aux_sym_181 + y'.aux_sym_181 := by
  simp only [aux_sym_6440.integral_lt_lem_2]
  rw [← integral_add (aux_sym_6440.integrable_lt_lem _) (aux_sym_6440.integrable_lt_lem _),
    ← integral_add (aux_sym_6440.integrable_lt_lem _) (aux_sym_6440.integrable_lt_lem _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [aux_sym_6440.aux_eq_lem_760, aux_sym_6440.aux_eq_lem_5913]
  linarith [AuxStruct315.aux_sym_4634 (y.step a) (y'.step a)]

theorem aux_sym_6440.aux_eq_lem_15025 {L : Type*} [aux_sym_7861 L] (y y' : aux_sym_6440 L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a
  simp only [aux_sym_6440.aux_eq_lem_760, aux_sym_6440.aux_eq_lem_5913, aux_sym_6440.aux_sym_8603]
  split_ifs <;> simp

namespace aux_sym_223
variable {T : aux_sym_223} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem AuxNs1647.aux_lem_392 {s : Set (T.Sub ι)} (h : T.AuxNs1647 s S) (h' : T.AuxNs1647 s S') : S = S' :=
  le_antisymm (h.2.2 S' h'.1 h'.2.1) (h'.2.2 S h.1 h.2.1)

private theorem aux_eq_lem_6610 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toAuxStruct262.aux_sym_10069 (S ⊔ S') + T.toAuxStruct262.aux_sym_10069 (S ⊓ S') = T.toAuxStruct262.aux_sym_10069 S + T.toAuxStruct262.aux_sym_10069 S' :=
  AuxStruct262.aux_eq_lem_6610 ⟨S, hS⟩ ⟨S', hS'⟩
end aux_sym_223

namespace AuxNs3899
variable {M : aux_sym_3844.{0} ℚ} {T : aux_sym_223} (b : AuxNs3899 M T)

def AuxNs6560 (y : M.F) (n : T.Sub Unit) : Prop := T.AuxNs1647 (Set.range fun β => T.aux_sym_9569 (-β) (b.aux_sym_2528 (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

private theorem aux_sym_5596 (S : M.Sub Unit) : b.aux_sym_2528 S ∈ T.C Unit := (b.pure S).1.1

theorem AuxNs6560.le (h : b.AuxNs6560 y n) (β : ℝ) : T.aux_sym_9569 (-β) (b.aux_sym_2528 (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem AuxNs6560.aux_le_lem_8866 (h : b.AuxNs6560 y n) : b.aux_sym_2528 (y.step 0) ≤ n := by
  simpa only [neg_zero, aux_sym_223.aux_eq_lem_845 (aux_sym_5596 _)] using h.le 0

theorem AuxNs6560.mono (h : b.AuxNs6560 y n) (h' : b.AuxNs6560 y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 _ h'.1 <| Set.forall_mem_range.2 fun β =>
    ((aux_sym_223.aux_sym_4375 _ (aux_sym_5596 _) (aux_sym_5596 _)).2 (b.aux_sym_2528.mono (le β))).trans (h'.le β)

theorem AuxNs6560.aux_sym_366 (h : b.AuxNs6560 y n) (c : ℝ) : b.AuxNs6560 (y.aux_sym_366 c) (T.aux_sym_9569 (-c) n) := by
  have term : ∀ β, T.aux_sym_9569 (-(β + c)) (b.aux_sym_2528 ((y.aux_sym_366 c).step (β + c))) =
      T.aux_sym_9569 (-c) (T.aux_sym_9569 (-β) (b.aux_sym_2528 (y.step β))) := fun β => by
    rw [aux_sym_6440.aux_sym_3903, add_sub_cancel_right, ← aux_sym_223.aux_lem_19528 _ _ (aux_sym_5596 _), neg_add, add_comm]
  refine ⟨T.aux_sym_7336 _ _ h.1, ?_, fun B hB up => ?_⟩
  · refine Set.forall_mem_range.2 ((add_right_surjective c).forall.2 fun β => ?_)
    rw [term]
    exact (aux_sym_223.aux_sym_4375 _ (T.aux_sym_7336 _ _ (aux_sym_5596 _)) h.1).2 (h.le β)
  · have back : B = T.aux_sym_9569 (-c) (T.aux_sym_9569 c B) := by rw [← aux_sym_223.aux_lem_19528 _ _ hB, neg_add_cancel, aux_sym_223.aux_eq_lem_845 hB]
    have h_step_30259 := T.aux_sym_7336 c B hB
    rw [back, aux_sym_223.aux_sym_4375 _ h.1 h_step_30259]
    refine h.2.2 _ h_step_30259 (Set.forall_mem_range.2 fun    β => ?_)
    rw [← aux_sym_223.aux_sym_4375 (-c) (T.aux_sym_7336 _ _ (aux_sym_5596    _)) h_step_30259, ← back, ← term]
    exact up _ ⟨β + c, rfl⟩

variable (hm : M.aux_sym_127 = 1)
include hm

theorem aux_lem_11418 : b.AuxNs6560 0 T.o := by
  have ho : T.o ∈ T.C Unit := AuxStruct26.Sub.aux_eq_lem_16223 T.o ▸ aux_sym_223.aux_mem_lem_2553
  have top : b.aux_sym_2528 (⊤ : M.Sub Unit) = T.o := (b.aux_eq_lem_9487 hm).trans (AuxStruct26.Sub.aux_eq_lem_16223 _)
  refine ⟨ho, Set.forall_mem_range.2 fun β => ?_, fun B _ up => ?_⟩
  · rw [aux_sym_6440.aux_sym_8603]
    split_ifs with hβ
    · rw [top]
      exact T.aux_sym_2354 _ (neg_nonneg.2 hβ) _ ho
    · rw [b.aux_eq_lem_7196, aux_sym_223.aux_eq_lem_13946]
      exact bot_le
  · simpa only [aux_sym_6440.aux_sym_8603, le_refl, ite_true, top, neg_zero, aux_sym_223.aux_eq_lem_845 ho] using up _ ⟨0, rfl⟩

variable (b) in
theorem aux_eq_lem_3291 (y : M.F) : ∃ n ∈ T.L Unit, b.AuxNs6560 y n ∧ T.toAuxStruct262.aux_sym_10069 n = y.aux_sym_181 := by
  have mass : aux_sym_127 (M.Sub Unit) = 1 := hm
  have e : (fun β => T.aux_sym_332 (b.aux_sym_2528 (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then aux_sym_4249.aux_sym_127 (M.Sub Unit) else 0 := by
    simp only [(b.pure _).2, Fintype.card_unit, Nat.cast_one, mass, aux_sym_3844.aux_eq_lem_4150]
  rw [aux_sym_6440.integral_lt_lem_2, ← e]
  exact aux_sym_223.integral_card_lt_of_integrable_lem (fun β => (b.pure _).1) (fun _ _ le => b.aux_sym_2528.mono (y.anti le))
    (e ▸ aux_sym_6440.integrable_lt_lem y)

theorem AuxNs6560.aux_sym_208 (h : b.AuxNs6560 y n) : n ∈ T.L Unit :=
  let ⟨_, mem, h', _⟩ := b.aux_eq_lem_3291 hm y
  aux_sym_223.AuxNs1647.aux_lem_392 h' h ▸ mem

theorem AuxNs6560.aux_sym_10069 (h : b.AuxNs6560 y n) : T.toAuxStruct262.aux_sym_10069 n = y.aux_sym_181 :=
  let ⟨_, _, h', aux_sym_10069⟩ := b.aux_eq_lem_3291 hm y
  aux_sym_223.AuxNs1647.aux_lem_392 h' h ▸ aux_sym_10069

theorem AuxNs6560.aux_lem_20544 (h : b.AuxNs6560 y n) : b.AuxNs6560 (y ⊔ 0) (n ⊔ T.o) := by
  have zero := aux_lem_11418 (b := b) hm
  obtain ⟨N, -, hN, -⟩ := b.aux_eq_lem_3291 hm (y ⊔ 0)
  suffices e : N = n ⊔ T.o from e ▸ hN
  refine le_antisymm (hN.2.2 _ ((T.C _).sup_mem h.1 zero.1) (Set.forall_mem_range.2 fun β => ?_))
    (sup_le (h.mono hN le_sup_left) (zero.mono hN le_sup_right))
  have term := zero.le β
  rw [aux_sym_6440.aux_sym_8603] at term
  rw [aux_sym_6440.aux_eq_lem_760, aux_sym_6440.aux_sym_8603]
  split_ifs at term ⊢
  · exact le_sup_of_le_right (by rwa [sup_top_eq])
  · exact le_sup_of_le_left (by simpa only [sup_bot_eq] using h.le β)

theorem AuxNs6560.aux_eq_lem_3179 (h : b.AuxNs6560 y n) : T.toAuxStruct262.aux_sym_10069 (n ⊓ T.o) = (y ⊓ 0).aux_sym_181 := by
  have zero := aux_lem_11418 (b := b) hm
  have e := aux_sym_223.aux_eq_lem_6610 (h.aux_sym_208 hm) (zero.aux_sym_208 hm)
  rw [(h.aux_lem_20544 hm).aux_sym_10069 hm, h.aux_sym_10069 hm, zero.aux_sym_10069 hm] at e
  linarith [aux_sym_6440.aux_eq_lem_15595 y 0]

theorem AuxNs6560.aux_decl_208 (h : b.AuxNs6560 y n) (h' : b.AuxNs6560 y' n') (e : (y ⊔ y').aux_sym_181 ≤ T.toAuxStruct262.aux_sym_10069 (n ⊔ n')) :
    b.AuxNs6560 (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, mem, hm', aux_sym_10069⟩ := b.aux_eq_lem_3291 hm (y ⊓ y')
  refine aux_sym_223.aux_eq_lem_8624 mem ((T.L _).inf_mem (h.aux_sym_208 hm) (h'.aux_sym_208 hm))
    (le_inf (hm'.mono h inf_le_left) (hm'.mono h' inf_le_right)) ?_ ▸ hm'
  have aux_sym_4634 := aux_sym_223.aux_eq_lem_6610 (h.aux_sym_208 hm) (h'.aux_sym_208 hm)
  rw [h.aux_sym_10069 hm, h'.aux_sym_10069 hm] at aux_sym_4634
  linarith [aux_sym_6440.aux_eq_lem_15595 y y']

theorem AuxNs6560.aux_le_lem_3515 (h : b.AuxNs6560 y n) (h' : b.AuxNs6560 y' n')
    (e : (y ⊔ y').aux_sym_181 ≤ T.toAuxStruct262.aux_sym_10069 (n ⊔ n')) : b.aux_sym_2528 (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  have ho := (aux_lem_11418 (b := b) hm).aux_sym_208 hm
  have hn := (T.L _).inf_mem (h.aux_sym_208 hm) ho
  have hn' := (T.L _).inf_mem (h'.aux_sym_208 hm) ho
  obtain ⟨N, mem, hN, -⟩ := b.aux_eq_lem_3291 hm (y ⊔ y')
  have eq : n ⊓ T.o ⊔ n' ⊓ T.o = N ⊓ T.o := by
    refine aux_sym_223.aux_eq_lem_8624 ((T.L _).sup_mem hn hn') ((T.L _).inf_mem mem ho)
      (sup_le (inf_le_inf_right _ (h.mono hN le_sup_left)) (inf_le_inf_right _ (h'.mono hN le_sup_right))) ?_
    have aux_sym_4634 := aux_sym_223.aux_eq_lem_6610 hn hn'
    have h_step_13900 := aux_sym_6440.aux_eq_lem_15595 (y ⊓ 0) (y' ⊓ 0)
    rw [← inf_inf_distrib_right, h.aux_eq_lem_3179 hm, h'.aux_eq_lem_3179 hm, (h.aux_decl_208 hm h' e).aux_eq_lem_3179 hm] at aux_sym_4634
    rw [← inf_inf_distrib_right, ← aux_sym_6440.aux_eq_lem_15025] at h_step_13900
    rw [hN.aux_eq_lem_3179 hm]
    linarith
  rw [eq]
  exact le_inf hN.aux_le_lem_8866 ((b.pure _).1.2.1.trans (AuxStruct26.Sub.aux_eq_lem_16223 _).le)
end AuxNs3899

end aux_sym_4249
