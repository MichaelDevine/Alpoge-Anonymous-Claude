module
public import Proofs.Measure.MeasureMatrixSubmoduleDefs3
public import Proofs.Matrix.MatrixSubmoduleFilterEq3
import Proofs.Measure.MeasurableMeasureIntegrableLe64

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace aux_sym_4249

theorem aux_sym_6440.aux_eq_lem_15595 {L : Type*} [aux_sym_7861 L] (y y' : aux_sym_6440 L) :
    (y ⊔ y').aux_sym_181 + (y ⊓ y').aux_sym_181 = y.aux_sym_181 + y'.aux_sym_181 := by
  simp only [aux_sym_6440.integral_lt_lem_2, ← integral_add (aux_sym_6440.integrable_lt_lem _) (aux_sym_6440.integrable_lt_lem _)]
  congr 1; funext a; have := AuxStruct315.aux_sym_4634 (y.step a) (y'.step a); simp only [aux_sym_6440.aux_eq_lem_760, aux_sym_6440.aux_eq_lem_5913]; linarith

theorem aux_sym_6440.aux_eq_lem_15025 {L : Type*} [aux_sym_7861 L] (y y' : aux_sym_6440 L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a; simp only [aux_sym_6440.aux_eq_lem_5913, aux_sym_6440.aux_eq_lem_760, aux_sym_6440.aux_sym_8603]; split_ifs <;> simp

namespace aux_sym_223
variable {T : aux_sym_223} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem AuxNs1647.aux_lem_392 {s : Set (T.Sub ι)} (h : T.AuxNs1647 s S) (h' : T.AuxNs1647 s S') : S = S' :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

private theorem aux_eq_lem_6610 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toAuxStruct262.aux_sym_10069 (S ⊔ S') + T.toAuxStruct262.aux_sym_10069 (S ⊓ S') = T.toAuxStruct262.aux_sym_10069 S + T.toAuxStruct262.aux_sym_10069 S' :=
  T.toAuxStruct262.aux_eq_lem_6610 ⟨S, hS⟩ ⟨S', hS'⟩

private theorem aux_lem_15974 (t : ℝ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.AuxNs1647 s S) :
    T.AuxNs1647 ((fun A => T.aux_sym_9569 t A) '' s) (T.aux_sym_9569 t S) := by
  refine ⟨T.aux_sym_7336 t S h.1, ?_, fun B hB ub => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩; exact (aux_sym_4375 t (hs A hA) h.1).2 (h.2.1 A hA)
  · have hB' := T.aux_sym_7336 (-t) B hB
    have e : T.aux_sym_9569 t (T.aux_sym_9569 (-t) B) = B := by rw [← aux_lem_19528 _ _ hB, add_neg_cancel, aux_eq_lem_845 hB]
    rw [← e, aux_sym_4375 t h.1 hB']
    exact h.2.2 _ hB' fun A hA => (aux_sym_4375 t (hs A hA) hB').1 (by rw [e]; exact ub _ ⟨A, hA, rfl⟩)

private theorem aux_mem_lem_431 : T.o ∈ T.C Unit := by simpa only [aux_eq_lem_16223] using (aux_mem_lem_2553 : T.o.pow Unit ∈ T.C Unit)
private theorem aux_mem_lem_1934 : T.o ∈ T.L Unit := by simpa only [aux_eq_lem_16223] using T.aux_sym_2712 Unit
private theorem aux_eq_zero_lem_1065 : T.toAuxStruct262.aux_sym_10069 T.o = 0 := by simpa only [aux_eq_lem_16223] using T.toAuxStruct262.aux_eq_zero_lem_1065 Unit

end aux_sym_223

namespace AuxNs3899
variable {M : aux_sym_3844.{0} ℚ} {T : aux_sym_223} (b : AuxNs3899 M T)

private theorem aux_sym_5596 (S : M.Sub Unit) : b.aux_sym_2528 S ∈ T.C Unit := (b.pure S).1.1
private theorem aux_le_lem_3776 (S : M.Sub Unit) : b.aux_sym_2528 S ≤ T.o := (b.pure S).1.2.1.trans_eq (aux_sym_223.aux_eq_lem_16223 _)

def AuxNs6560 (y : M.F) (n : T.Sub Unit) : Prop := T.AuxNs1647 (Set.range fun β => T.aux_sym_9569 (-β) (b.aux_sym_2528 (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

theorem AuxNs6560.le (h : b.AuxNs6560 y n) (β : ℝ) : T.aux_sym_9569 (-β) (b.aux_sym_2528 (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem AuxNs6560.aux_le_lem_8866 (h : b.AuxNs6560 y n) : b.aux_sym_2528 (y.step 0) ≤ n := by
  have := h.le 0; rwa [neg_zero, aux_sym_223.aux_eq_lem_845 (b.aux_sym_5596 _)] at this

theorem AuxNs6560.mono (h : b.AuxNs6560 y n) (h' : b.AuxNs6560 y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 n' h'.1 <| by
    rintro _ ⟨β, rfl⟩; exact ((aux_sym_223.aux_sym_4375 _ (b.aux_sym_5596 _) (b.aux_sym_5596 _)).2 (b.aux_sym_2528.mono (le β))).trans (h'.le β)

theorem AuxNs6560.aux_sym_366 (h : b.AuxNs6560 y n) (c : ℝ) : b.AuxNs6560 (y.aux_sym_366 c) (T.aux_sym_9569 (-c) n) := by
  unfold AuxNs6560
  convert aux_sym_223.aux_lem_15974 (-c) (by rintro _ ⟨β, rfl⟩; exact T.aux_sym_7336 _ _ (b.aux_sym_5596 _)) h using 1
  rw [← Set.range_comp, ← (Equiv.addRight c).surjective.range_comp]
  congr 1; funext β
  show T.aux_sym_9569 (-(β + c)) (b.aux_sym_2528 (y.step (β + c - c))) = T.aux_sym_9569 (-c) (T.aux_sym_9569 (-β) (b.aux_sym_2528 (y.step β)))
  rw [add_sub_cancel_right, ← aux_sym_223.aux_lem_19528 _ _ (b.aux_sym_5596 _), neg_add_rev]

variable (hm : M.aux_sym_127 = 1)
include hm

variable (b) in
theorem aux_eq_lem_3291 (y : M.F) : ∃ n ∈ T.L Unit, b.AuxNs6560 y n ∧ T.toAuxStruct262.aux_sym_10069 n = y.aux_sym_181 := by
  have f : (fun β => T.aux_sym_332 (b.aux_sym_2528 (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then aux_sym_4249.aux_sym_127 (M.Sub Unit) else 0 := by
    funext β; rw [(b.pure _).2, ← aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_sym_10508, hm, Fintype.card_unit, Nat.cast_one]
  obtain ⟨n, hn, hj, aux_sym_6589⟩ := aux_sym_223.integral_card_lt_of_integrable_lem (fun β => (b.pure (y.step β)).1)
    (fun β β' h => b.aux_sym_2528.mono (y.anti h)) (by rw [f]; exact y.integrable_lt_lem)
  exact ⟨n, hn, hj, by rw [aux_sym_6589, f, ← aux_sym_6440.integral_lt_lem_2]⟩

theorem aux_lem_11418 : b.AuxNs6560 0 T.o := by
  obtain ⟨n, hn, hj, aux_sym_6589⟩ := aux_eq_lem_3291 b hm 0
  have := hj.aux_le_lem_8866
  simp [aux_sym_6440.aux_sym_8603, b.aux_eq_lem_9487 hm, aux_sym_223.aux_eq_lem_16223] at this
  rwa [aux_sym_223.aux_eq_lem_8624 aux_sym_223.aux_mem_lem_1934 hn this (by rw [aux_sym_6589, aux_sym_6440.aux_sym_8397, aux_sym_223.aux_eq_zero_lem_1065])]

theorem AuxNs6560.aux_sym_208 (h : b.AuxNs6560 y n) : n ∈ T.L Unit := by
  obtain ⟨n', hn', h', -⟩ := aux_eq_lem_3291 b hm y; rwa [aux_sym_223.AuxNs1647.aux_lem_392 h h']

theorem AuxNs6560.aux_sym_10069 (h : b.AuxNs6560 y n) : T.toAuxStruct262.aux_sym_10069 n = y.aux_sym_181 := by
  obtain ⟨n', -, h', aux_sym_6589⟩ := aux_eq_lem_3291 b hm y; rwa [aux_sym_223.AuxNs1647.aux_lem_392 h h']

theorem AuxNs6560.aux_lem_20544 (h : b.AuxNs6560 y n) : b.AuxNs6560 (y ⊔ 0) (n ⊔ T.o) := by
  have term : ∀ β, T.aux_sym_9569 (-β) (b.aux_sym_2528 ((y ⊔ 0).step β)) =
      if β ≤ 0 then T.aux_sym_9569 (-β) T.o else T.aux_sym_9569 (-β) (b.aux_sym_2528 (y.step β)) := fun β => by
    rw [aux_sym_6440.aux_eq_lem_760, aux_sym_6440.aux_sym_8603]; split_ifs <;> simp [b.aux_eq_lem_9487 hm, aux_sym_223.aux_eq_lem_16223]
  refine ⟨(T.C Unit).sup_mem h.1 aux_sym_223.aux_mem_lem_431, ?_, fun B hB ub => sup_le (h.2.2 B hB ?_) ?_⟩
  · rintro _ ⟨β, rfl⟩; simp only [term]; split_ifs
    exacts [(T.aux_sym_2354 _ (by linarith) _ aux_sym_223.aux_mem_lem_431).trans le_sup_right, (h.le β).trans le_sup_left]
  · rintro _ ⟨β, rfl⟩; have := ub _ ⟨β, rfl⟩; simp only [term] at this; split_ifs at this
    exacts [((aux_sym_223.aux_sym_4375 _ (b.aux_sym_5596 _) aux_sym_223.aux_mem_lem_431).2 (b.aux_le_lem_3776 _)).trans this, this]
  · simpa [aux_sym_223.aux_eq_lem_845 aux_sym_223.aux_mem_lem_431] using (term 0).symm.trans_le (ub _ ⟨0, rfl⟩)

theorem AuxNs6560.aux_eq_lem_3179 (h : b.AuxNs6560 y n) : T.toAuxStruct262.aux_sym_10069 (n ⊓ T.o) = (y ⊓ 0).aux_sym_181 := by
  have e := aux_sym_223.aux_eq_lem_6610 (h.aux_sym_208 hm) aux_sym_223.aux_mem_lem_1934
  have := aux_sym_6440.aux_eq_lem_15595 y 0
  rw [(h.aux_lem_20544 hm).aux_sym_10069 hm, h.aux_sym_10069 hm, aux_sym_223.aux_eq_zero_lem_1065] at e; rw [aux_sym_6440.aux_sym_8397] at this; linarith

theorem AuxNs6560.aux_decl_208 (h : b.AuxNs6560 y n) (h' : b.AuxNs6560 y' n') (e : (y ⊔ y').aux_sym_181 ≤ T.toAuxStruct262.aux_sym_10069 (n ⊔ n')) :
    b.AuxNs6560 (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, h_step_49257, hj, aux_sym_6589⟩ := aux_eq_lem_3291 b hm (y ⊓ y')
  have mod := aux_sym_223.aux_eq_lem_6610 (h.aux_sym_208 hm) (h'.aux_sym_208 hm)
  have := aux_sym_6440.aux_eq_lem_15595 y y'
  rw [h.aux_sym_10069 hm, h'.aux_sym_10069 hm] at mod
  rwa [← aux_sym_223.aux_eq_lem_8624 h_step_49257 ((T.L Unit).inf_mem (h.aux_sym_208 hm) (h'.aux_sym_208 hm))
    (le_inf (hj.mono h inf_le_left) (hj.mono h' inf_le_right)) (by rw [aux_sym_6589]; linarith)]

theorem AuxNs6560.aux_le_lem_3515 (h : b.AuxNs6560 y n) (h' : b.AuxNs6560 y' n')
    (e : (y ⊔ y').aux_sym_181 ≤ T.toAuxStruct262.aux_sym_10069 (n ⊔ n')) : b.aux_sym_2528 (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  obtain ⟨N, hN, hj, -⟩ := aux_eq_lem_3291 b hm (y ⊔ y')
  have ho {x} (hx : x ∈ T.L Unit) : x ⊓ T.o ∈ T.L Unit := (T.L Unit).inf_mem hx aux_sym_223.aux_mem_lem_1934
  have m1 := aux_sym_223.aux_eq_lem_6610 (ho (h.aux_sym_208 hm)) (ho (h'.aux_sym_208 hm))
  rw [inf_inf_inf_comm, inf_idem, (h.aux_decl_208 hm h' e).aux_eq_lem_3179 hm, h.aux_eq_lem_3179 hm, h'.aux_eq_lem_3179 hm] at m1
  have aux_sym_1112 := aux_sym_6440.aux_eq_lem_15595 (y ⊓ 0) (y' ⊓ 0)
  rw [← aux_sym_6440.aux_eq_lem_15025, inf_inf_inf_comm, inf_idem] at aux_sym_1112
  rw [aux_sym_223.aux_eq_lem_8624 ((T.L Unit).sup_mem (ho (h.aux_sym_208 hm)) (ho (h'.aux_sym_208 hm))) (ho hN)
    (sup_le (inf_le_inf_right _ (h.mono hj le_sup_left)) (inf_le_inf_right _ (h'.mono hj le_sup_right)))
    (by rw [hj.aux_eq_lem_3179 hm]; linarith), ← aux_sym_6440.aux_eq_lem_760]
  exact le_inf hj.aux_le_lem_8866 (b.aux_le_lem_3776 _)
end AuxNs3899

end aux_sym_4249
