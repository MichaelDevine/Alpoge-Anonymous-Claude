module

public import Proofs.Measure.MeasureMatrixTendsto7
public import Proofs.Measure.MeasureIntegrableIntegralDefs

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 aux_sym_6440
namespace aux_sym_223

structure AuxNs2376 (T : aux_sym_223) (𝔏 : Type) [aux_sym_7861 𝔏] where
  aux_sym_1852 : aux_sym_127 𝔏 = 1
  aux_sym_2528 : 𝔏 →o T.toAuxStruct26.Sub Unit
  pure : ∀ S, T.AuxNs94 (aux_sym_2528 S)
  aux_sym_3865 : ∀ S, T.aux_sym_332 (aux_sym_2528 S) = val S

namespace AuxNs2376
variable {T : aux_sym_223}

theorem aux_mem_lem_2387 : T.o ∈ T.L Unit := aux_eq_lem_16223 T.o ▸ T.aux_sym_2712 Unit
theorem aux_mem_lem_932 : T.o ∈ T.C Unit := T.fld_1412 Unit aux_mem_lem_2387
theorem aux_eq_lem_14206 : (AuxNs423.o : T.toAuxStruct262.X).pt.1 = T.o := aux_eq_lem_16223 T.o
theorem aux_eq_lem_6536 (r : ℝ) (A : T.L Unit) : (AuxNs3889.shift r A).1 = T.aux_sym_9569 (-r) A.1 := by
  rw [T.fld_178, neg_neg]; rfl
theorem aux_eq_lem_9332 : AuxNs3889.rank (T.L Unit) = 1 := by
  change ((Fintype.card Unit : ℕ) : ℝ) = 1
  simp
theorem aux_eq_lem_16591 {F G : T.toAuxStruct262.X} (h : F.pt.1 = G.pt.1) : F = G := AuxNs423.ext (Subtype.ext h)
theorem aux_le_lem_6542 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toAuxStruct262.aux_sym_10069 A ≤ T.toAuxStruct262.aux_sym_10069 B :=
  (T.toAuxStruct262.aux_lem_13520 ι).monotone (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) h
theorem aux_eq_lem_13423 {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.aux_sym_9569 (-c) (T.aux_sym_9569 c A) = A := by
  rw [← aux_lem_19528 _ _ hA, neg_add_cancel, aux_eq_lem_845 hA]
theorem aux_eq_lem_3922 (F G : T.toAuxStruct262.X) (r : ℝ) :
    AuxNs423.aux_sym_3447 F G r = T.toAuxStruct262.aux_sym_10069 F.pt.1 - T.toAuxStruct262.aux_sym_10069 (F.pt.1 ⊓ T.aux_sym_9569 (-r) G.pt.1) := by
  rw [← aux_eq_lem_6536]; rfl
theorem aux_eq_lem_14054 (F G : T.toAuxStruct262.X) (r : ℝ) :
    AuxNs423.aux_sym_3447 F G r = T.toAuxStruct262.aux_sym_10069 (F.pt.1 ⊔ T.aux_sym_9569 (-r) G.pt.1) - T.toAuxStruct262.aux_sym_10069 (T.aux_sym_9569 (-r) G.pt.1) := by
  rw [← aux_eq_lem_6536, AuxNs423.aux_sym_3447, AuxStruct315.aux_eq_lem_12754]; rfl

variable {𝔏 : Type} [aux_sym_7861 𝔏] (P : T.AuxNs2376 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem aux_sym_5596 (S : 𝔏) : P.aux_sym_2528 S ∈ T.C Unit := (P.pure S).1
theorem aux_le_lem_3776 (S : 𝔏) : P.aux_sym_2528 S ≤ T.o := aux_eq_lem_16223 T.o ▸ (P.pure S).2.1
theorem aux_eq_lem_9487 : P.aux_sym_2528 ⊤ = T.o := by
  rw [← aux_eq_lem_16223 T.o]
  refine (P.pure ⊤).aux_eq_lem_154 aux_lem_29874.1 (P.pure ⊤).2.1 ?_
  rw [aux_lem_29874.2, P.aux_sym_3865, ← aux_sym_127, P.aux_sym_1852]
  simp
theorem aux_eq_lem_7196 : P.aux_sym_2528 ⊥ = ⊥ :=
  (aux_lem_25738.1.aux_eq_lem_154 (P.pure ⊥) bot_le (by rw [aux_lem_25738.2, P.aux_sym_3865, aux_sym_7861.val_bot])).symm

def AuxNs6560 (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.aux_sym_9569 (-β) (P.aux_sym_2528 (s β))) n

theorem aux_lem_32668 (hs : AuxNs1718 s) : ∃ n ∈ T.L Unit, P.AuxNs6560 s n ∧ T.toAuxStruct262.aux_sym_10069 n = ∫ β, aux_sym_5807 s β := by
  have e : (fun β => T.aux_sym_332 (P.aux_sym_2528 (s β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) = aux_sym_5807 s := by
    funext β
    simp [aux_sym_5807, P.aux_sym_3865, P.aux_sym_1852]
  have anti : Antitone fun β => P.aux_sym_2528 (s β) := P.aux_sym_2528.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, sup, aux_sym_10069⟩ := integral_card_lt_of_integrable_lem (fun β => P.pure (s β)) anti (e ▸ hs.integrable_lem_30)
  obtain ⟨a, ha⟩ := hs.low
  exact ⟨n, hn, aux_lem_31335 (fun β => P.pure (s β)) anti ⟨a, by rw [ha, P.aux_eq_lem_9487, aux_eq_lem_16223]⟩ sup hn, e ▸ aux_sym_10069⟩

variable {P}
theorem AuxNs6560.le (h : P.AuxNs6560 s n) (β : ℝ) : T.aux_sym_9569 (-β) (P.aux_sym_2528 (s β)) ≤ n := h.1 (mem_range_self β)
theorem AuxNs6560.aux_sym_8340 (h : P.AuxNs6560 s n) {U : T.Sub Unit} (hU : ∀ β, T.aux_sym_9569 (-β) (P.aux_sym_2528 (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem AuxNs6560.aux_mem_lem_2427 (h : P.AuxNs6560 s n) (hs : AuxNs1718 s) : n ∈ T.L Unit :=
  let ⟨_, hm, h', _⟩ := P.aux_lem_32668 hs
  h'.unique h ▸ hm
theorem AuxNs6560.aux_mem_lem_1524 (h : P.AuxNs6560 s n) (hs : AuxNs1718 s) : n ∈ T.C Unit := T.fld_1412 Unit (h.aux_mem_lem_2427 hs)
theorem AuxNs6560.aux_sym_10069 (h : P.AuxNs6560 s n) (hs : AuxNs1718 s) : T.toAuxStruct262.aux_sym_10069 n = ∫ β, aux_sym_5807 s β :=
  let ⟨_, _, h', aux_sym_6589⟩ := P.aux_lem_32668 hs
  h'.unique h ▸ aux_sym_6589
theorem AuxNs6560.mono (h : P.AuxNs6560 s n) (h' : P.AuxNs6560 s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.aux_sym_8340 fun β => ((aux_sym_4375 _ (P.aux_sym_5596 _) (P.aux_sym_5596 _)).2 (P.aux_sym_2528.monotone (le β))).trans (h'.le β)

private theorem AuxNs6560.aux_le_lem_10351 {c : ℝ} (h : P.AuxNs6560 (fun β => s (β - c)) n') (h' : P.AuxNs6560 s n)
    (hn : n ∈ T.C Unit) : n' ≤ T.aux_sym_9569 (-c) n :=
  h.aux_sym_8340 fun β => by
    rw [show -β = -c + -(β - c) by ring, aux_lem_19528 _ _ (P.aux_sym_5596 _)]
    exact (aux_sym_4375 _ (T.aux_sym_7336 _ _ (P.aux_sym_5596 _)) hn).2 (h'.le _)

theorem AuxNs6560.aux_sym_9569 (h : P.AuxNs6560 s n) (hs : AuxNs1718 s) (c : ℝ) : P.AuxNs6560 (fun β => s (β - c)) (T.aux_sym_9569 (-c) n) := by
  obtain ⟨m, hm, h', -⟩ := P.aux_lem_32668 (hs.aux_sym_60 c)
  have h_step_34844 := T.fld_1412 Unit hm
  have back : n ≤ T.aux_sym_9569 (- -c) m := AuxNs6560.aux_le_lem_10351 (s := fun β => s (β - c)) (by simpa using h) h' h_step_34844
  have := (aux_sym_4375 (-c) (h.aux_mem_lem_1524 hs) (T.aux_sym_7336 _ _ h_step_34844)).2 back
  rw [neg_neg, aux_eq_lem_13423 h_step_34844] at this
  rwa [le_antisymm this (h'.aux_le_lem_10351 h (h.aux_mem_lem_1524 hs))]

theorem AuxNs6560.aux_decl_213 (h : P.AuxNs6560 s n) (h' : P.AuxNs6560 s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.AuxNs6560 (fun β => s β ⊔ s' β) (n ⊔ n') := by
  have e : ∀ β, T.aux_sym_9569 (-β) (P.aux_sym_2528 (s β ⊔ s' β)) = T.aux_sym_9569 (-β) (P.aux_sym_2528 (s β)) ⊔ T.aux_sym_9569 (-β) (P.aux_sym_2528 (s' β)) := fun β => by
    rw [← aux_eq_lem_4766 _ (P.aux_sym_5596 _) (P.aux_sym_5596 _)]
    rcases cmp β with le | le
    · rw [sup_eq_right.2 le, sup_eq_right.2 (P.aux_sym_2528.monotone le)]
    · rw [sup_eq_left.2 le, sup_eq_left.2 (P.aux_sym_2528.monotone le)]
  refine ⟨forall_mem_range.2 fun β => (e β).trans_le (sup_le_sup (h.le β) (h'.le β)), fun U hU => ?_⟩
  have hU' := fun β => (e β).ge.trans (hU (mem_range_self β))
  exact sup_le (h.aux_sym_8340 fun β => le_sup_left.trans (hU' β)) (h'.aux_sym_8340 fun β => le_sup_right.trans (hU' β))

theorem AuxNs6560.aux_lem_593 (h : P.AuxNs6560 s n) (hs : AuxNs1718 s) : ∃ F : T.toAuxStruct262.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.aux_lem_15416
  refine aux_sym_223.aux_lem_593 (h.aux_mem_lem_2427 hs) (φ := R) ⟨?_, h.aux_sym_8340 fun β => ?_⟩
  · simpa only [low _ le_rfl, P.aux_eq_lem_9487, neg_neg] using h.le (-R)
  · rcases le_total β R with hβ | hβ
    · exact ((aux_sym_4375 _ (P.aux_sym_5596 _) aux_mem_lem_932).2 (P.aux_le_lem_3776 _)).trans (aux_sym_9837 (neg_le_neg hβ) aux_mem_lem_932)
    · rw [high β hβ, P.aux_eq_lem_7196, aux_eq_lem_13946]
      exact bot_le

theorem aux_lem_11418 : P.AuxNs6560 (0 : aux_sym_6440 𝔏).step T.o := by
  refine ⟨forall_mem_range.2 fun β => ?_, fun U hU => ?_⟩
  · rw [aux_sym_8603]
    split_ifs with h
    · rw [P.aux_eq_lem_9487]
      exact T.aux_sym_2354 _ (neg_nonneg.2 h) _ aux_mem_lem_932
    · rw [P.aux_eq_lem_7196, aux_eq_lem_13946]
      exact bot_le
  · simpa only [aux_sym_8603, le_refl, ite_true, P.aux_eq_lem_9487, neg_zero, aux_eq_lem_845 aux_mem_lem_932] using hU (mem_range_self 0)

variable {y y' : aux_sym_6440 𝔏} {F G : T.toAuxStruct262.X}

theorem AuxNs6560.aux_le_lem_7885 (h : P.AuxNs6560 y.step F.pt.1) (h' : P.AuxNs6560 y'.step G.pt.1) (hy : AuxNs1718 y.step)
    (hy' : AuxNs1718 y'.step) (r : ℝ) : AuxNs423.aux_sym_3447 F G r ≤ aux_sym_6440.aux_sym_3447 y y' r := by
  obtain ⟨m, hm, hj, aux_sym_10069⟩ := P.aux_lem_32668 (hy.aux_decl_208 (hy'.aux_sym_60 r))
  have le : m ≤ F.pt.1 ⊓ T.aux_sym_9569 (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono (h'.aux_sym_9569 hy' r) fun _ => inf_le_right)
  rw [aux_eq_lem_3922, aux_sym_6440.aux_sym_3447, hy.integral_eq_lem_18 (hy'.aux_sym_60 r), ← aux_sym_10069, h.aux_sym_10069 hy]
  exact sub_le_sub_left (aux_le_lem_6542 hm ((T.L Unit).inf_mem F.pt.2 (aux_mem_lem_1060 _ G.pt.2)) le) _

theorem AuxNs6560.aux_sym_9886 (h : P.AuxNs6560 y.step F.pt.1) (h' : P.AuxNs6560 y'.step G.pt.1) (hy : AuxNs1718 y.step)
    (hy' : AuxNs1718 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    AuxNs423.aux_sym_3447 F G r = aux_sym_6440.aux_sym_3447 y y' r := by
  rw [aux_eq_lem_14054, aux_sym_6440.aux_sym_3447, hy.integral_eq_lem_34 (hy'.aux_sym_60 r), (h'.aux_sym_9569 hy' r).aux_sym_10069 (hy'.aux_sym_60 r),
    (h.aux_decl_213 (h'.aux_sym_9569 hy' r) fun _ => cmp _ _).aux_sym_10069 (hy.aux_decl_213 (hy'.aux_sym_60 r))]

theorem AuxNs6560.aux_le_lem_87 (h : P.AuxNs6560 y.step F.pt.1) (h' : P.AuxNs6560 y'.step G.pt.1) (hy : AuxNs1718 y.step)
    (hy' : AuxNs1718 y'.step) : dist F G ≤ dist y y' := by
  rw [AuxNs423.integral_dist_eq_lem_3, aux_sym_6440.integral_dist_eq_lem_3]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono
    ((AuxNs423.integrable_lem_15 F G).add (AuxNs423.integrable_lem_15 G F))
    ((hy.integrable_lem_15 hy').add (hy'.integrable_lem_15 hy)) fun r => ?_) zero_le_two)
  exact add_le_add (h.aux_le_lem_7885 h' hy hy' r) (h'.aux_le_lem_7885 h hy' hy r)

theorem AuxNs6560.aux_lem_575 (h : P.AuxNs6560 y.step F.pt.1) (h' : P.AuxNs6560 y'.step G.pt.1) (hy : AuxNs1718 y.step)
    (hy' : AuxNs1718 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  simp only [AuxNs423.integral_dist_eq_lem_3, aux_sym_6440.integral_dist_eq_lem_3, h.aux_sym_9886 h' hy hy' cmp, h'.aux_sym_9886 h hy' hy fun a b => (cmp b a).symm]

theorem AuxNs6560.dist_eq_lem_142 (h : P.AuxNs6560 y.step F.pt.1) (hy : AuxNs1718 y.step) : dist F AuxNs423.o = aux_sym_2804 y := by
  refine h.aux_lem_575 (aux_eq_lem_14206 (T := T) ▸ aux_lem_11418) hy aux_lem_2976.aux_sym_3831 fun a b => ?_
  rw [aux_sym_8603]
  split_ifs
  exacts [.inl le_top, .inr bot_le]

variable (P) in
theorem continuous_exists_lem : ∃ fld_2693 : aux_sym_6440 𝔏 → T.toAuxStruct262.X, Continuous fld_2693 ∧
    ∀ y : aux_sym_6440 𝔏, (range y.step).Finite → P.AuxNs6560 y.step (fld_2693 y).pt.1 := by
  have ex : ∀ y : {y : aux_sym_6440 𝔏 | (range y.step).Finite}, ∃ F : T.toAuxStruct262.X, P.AuxNs6560 y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.aux_lem_32668 (aux_lem_14077 y.2)
    obtain ⟨F, rfl⟩ := hn.aux_lem_593 (aux_lem_14077 y.2)
    exact ⟨F, hn⟩
  choose f hf using ex
  have aux_sym_10973 : LipschitzWith 1 f := LipschitzWith.mk_one fun y y' =>
    (hf y).aux_le_lem_87 (hf y') (aux_lem_14077 y.2) (aux_lem_14077 y'.2)
  refine ⟨aux_lem_17952.extend f,
    (aux_lem_17952.uniformContinuous_extend aux_sym_10973.uniformContinuous).continuous, fun y hy => ?_⟩
  rw [aux_lem_17952.extend_eq aux_sym_10973.continuous ⟨y, hy⟩]
  exact hf ⟨y, hy⟩

end AuxNs2376
end aux_sym_223
end aux_sym_4249
