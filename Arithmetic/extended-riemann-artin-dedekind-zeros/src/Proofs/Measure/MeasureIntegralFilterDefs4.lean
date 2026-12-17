module
public import Proofs.Measure.MeasureMatrixTendsto15
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4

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

theorem aux_mem_lem_2387 : T.o ∈ T.L Unit := by simpa only [aux_eq_lem_16223] using T.aux_sym_2712 Unit
theorem aux_mem_lem_932 : T.o ∈ T.C Unit := T.fld_1412 Unit aux_mem_lem_2387
theorem aux_eq_lem_14206 : (AuxNs423.o : T.toAuxStruct262.X).pt.1 = T.o := aux_eq_lem_16223 T.o
theorem aux_eq_lem_6536 (r : ℝ) (A : T.L Unit) : (AuxNs3889.shift r A).1 = T.aux_sym_9569 (-r) A.1 := by
  rw [T.fld_178, neg_neg]; rfl
theorem aux_eq_lem_9332 : AuxNs3889.rank (T.L Unit) = 1 := by
  show ((Fintype.card Unit : ℕ) : ℝ) = 1; simp
theorem aux_eq_lem_16591 {F G : T.toAuxStruct262.X} (h : F.pt.1 = G.pt.1) : F = G := AuxNs423.ext (Subtype.ext h)
theorem aux_le_lem_6542 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toAuxStruct262.aux_sym_10069 A ≤ T.toAuxStruct262.aux_sym_10069 B := AuxStruct315.aux_sym_5520 (show (⟨A, hA⟩ : T.L ι) ≤ ⟨B, hB⟩ from h)
theorem aux_eq_lem_13423 {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.aux_sym_9569 (-c) (T.aux_sym_9569 c A) = A := by
  rw [← aux_lem_19528 _ _ hA, neg_add_cancel, aux_eq_lem_845 hA]
theorem aux_eq_lem_3922 (F G : T.toAuxStruct262.X) (r : ℝ) :
    AuxNs423.aux_sym_3447 F G r = T.toAuxStruct262.aux_sym_10069 F.pt.1 - T.toAuxStruct262.aux_sym_10069 (F.pt.1 ⊓ T.aux_sym_9569 (-r) G.pt.1) := by
  rw [AuxNs423.aux_sym_3447, AuxStruct315.rel, ← aux_eq_lem_6536]; rfl
theorem aux_eq_lem_14054 (F G : T.toAuxStruct262.X) (r : ℝ) :
    AuxNs423.aux_sym_3447 F G r = T.toAuxStruct262.aux_sym_10069 (F.pt.1 ⊔ T.aux_sym_9569 (-r) G.pt.1) - T.toAuxStruct262.aux_sym_10069 (T.aux_sym_9569 (-r) G.pt.1) := by
  rw [AuxNs423.aux_sym_3447, AuxStruct315.aux_eq_lem_12754, ← aux_eq_lem_6536]; rfl

variable {𝔏 : Type} [aux_sym_7861 𝔏] (P : T.AuxNs2376 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem aux_sym_5596 (S : 𝔏) : P.aux_sym_2528 S ∈ T.C Unit := (P.pure S).1
theorem aux_le_lem_3776 (S : 𝔏) : P.aux_sym_2528 S ≤ T.o := aux_eq_lem_16223 T.o ▸ (P.pure S).2.1
theorem aux_eq_lem_9487 : P.aux_sym_2528 ⊤ = T.o := by
  have h := aux_lem_29874 (T := T) (ι := Unit)
  rw [← aux_eq_lem_16223 T.o]
  refine AuxNs94.aux_eq_lem_154 (P.pure ⊤) h.1 (P.pure ⊤).2.1 ?_
  rw [h.2, P.aux_sym_3865, show val (⊤ : 𝔏) = aux_sym_127 𝔏 from rfl, P.aux_sym_1852]; simp
theorem aux_eq_lem_7196 : P.aux_sym_2528 ⊥ = ⊥ :=
  (AuxNs94.aux_eq_lem_154 (aux_lem_25738 (T := T) (ι := Unit)).1 (P.pure ⊥) bot_le
    (by rw [P.aux_sym_3865, aux_sym_7861.val_bot, (aux_lem_25738 (T := T) (ι := Unit)).2])).symm

def AuxNs6560 (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.aux_sym_9569 (-β) (P.aux_sym_2528 (s β))) n

theorem aux_lem_32668 (hs : AuxNs1718 s) : ∃ n ∈ T.L Unit, P.AuxNs6560 s n ∧ T.toAuxStruct262.aux_sym_10069 n = ∫ β, aux_sym_5807 s β := by
  have e : ∀ b, (T.aux_sym_332 (P.aux_sym_2528 (s b)) - if b < 0 then ((Fintype.card Unit : ℕ) : ℝ) else 0) = aux_sym_5807 s b := fun b => by
    rw [P.aux_sym_3865, aux_sym_5807, Fintype.card_unit, Nat.cast_one, ← P.aux_sym_1852]
  have anti : Antitone fun b => P.aux_sym_2528 (s b) := P.aux_sym_2528.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, hc, aux_sym_6589⟩ := integral_card_lt_of_integrable_lem (fun b => P.pure (s b)) anti (by simpa only [e] using hs.integrable_lem_30)
  obtain ⟨a, ha⟩ := hs.low
  refine ⟨n, hn, aux_lem_31335 (fun b => P.pure (s b)) anti
    ⟨a, (congrArg P.aux_sym_2528 ha).trans (P.aux_eq_lem_9487.trans (aux_eq_lem_16223 T.o).symm)⟩ hc hn, ?_⟩
  simpa only [e] using aux_sym_6589

variable {P}
theorem AuxNs6560.le (h : P.AuxNs6560 s n) (β : ℝ) : T.aux_sym_9569 (-β) (P.aux_sym_2528 (s β)) ≤ n := h.1 (mem_range_self β)
theorem AuxNs6560.aux_sym_8340 (h : P.AuxNs6560 s n) {U : T.Sub Unit} (hU : ∀ β, T.aux_sym_9569 (-β) (P.aux_sym_2528 (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem AuxNs6560.aux_mem_lem_2427 (h : P.AuxNs6560 s n) (hs : AuxNs1718 s) : n ∈ T.L Unit := by
  obtain ⟨m, hm, hj, -⟩ := P.aux_lem_32668 hs
  rwa [IsLUB.unique h hj]
theorem AuxNs6560.aux_mem_lem_1524 (h : P.AuxNs6560 s n) (hs : AuxNs1718 s) : n ∈ T.C Unit := T.fld_1412 _ (h.aux_mem_lem_2427 hs)
theorem AuxNs6560.aux_sym_10069 (h : P.AuxNs6560 s n) (hs : AuxNs1718 s) : T.toAuxStruct262.aux_sym_10069 n = ∫ β, aux_sym_5807 s β := by
  obtain ⟨m, -, hj, aux_sym_6589⟩ := P.aux_lem_32668 hs
  rwa [IsLUB.unique h hj]
theorem AuxNs6560.mono (h : P.AuxNs6560 s n) (h' : P.AuxNs6560 s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.aux_sym_8340 fun β => ((aux_sym_4375 _ (P.aux_sym_5596 _) (P.aux_sym_5596 _)).2 (P.aux_sym_2528.monotone (le β))).trans (h'.le β)

theorem AuxNs6560.aux_sym_9569 (h : P.AuxNs6560 s n) (hs : AuxNs1718 s) (c : ℝ) : P.AuxNs6560 (fun β => s (β - c)) (T.aux_sym_9569 (-c) n) := by
  obtain ⟨m, -, hm, -⟩ := P.aux_lem_32668 (hs.aux_sym_60 c)
  have hn := h.aux_mem_lem_1524 hs
  have h_step_34844 := hm.aux_mem_lem_1524 (hs.aux_sym_60 c)
  suffices e : m = T.aux_sym_9569 (-c) n by rwa [← e]
  refine le_antisymm (hm.aux_sym_8340 fun β => ?_) ?_
  · rw [show -β = -c + -(β - c) by ring, aux_lem_19528 _ _ (P.aux_sym_5596 _)]
    exact (aux_sym_4375 _ (T.aux_sym_7336 _ _ (P.aux_sym_5596 _)) hn).2 (h.le _)
  · have : n ≤ T.aux_sym_9569 c m := h.aux_sym_8340 fun β => by
      have := (aux_sym_4375 c (T.aux_sym_7336 _ _ (P.aux_sym_5596 _)) h_step_34844).2 (hm.le (β + c))
      rwa [← aux_lem_19528 _ _ (P.aux_sym_5596 _), add_sub_cancel_right, show c + -(β + c) = -β by ring] at this
    exact ((aux_sym_4375 _ hn (T.aux_sym_7336 _ _ h_step_34844)).2 this).trans_eq (aux_eq_lem_13423 h_step_34844 c)

theorem AuxNs6560.aux_decl_213 (h : P.AuxNs6560 s n) (h' : P.AuxNs6560 s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.AuxNs6560 (fun β => s β ⊔ s' β) (n ⊔ n') := by
  constructor
  · rintro _ ⟨β, rfl⟩
    rcases cmp β with c | c
    · exact (sup_eq_right.2 c ▸ h'.le β).trans le_sup_right
    · exact (sup_eq_left.2 c ▸ h.le β).trans le_sup_left
  · intro U hU
    have mono := fun {a b : 𝔏} (e : a ≤ b) β => (aux_sym_4375 (-β) (P.aux_sym_5596 a) (P.aux_sym_5596 b)).2 (P.aux_sym_2528.monotone e)
    exact sup_le (h.aux_sym_8340 fun β => (mono le_sup_left β).trans (hU (mem_range_self β)))
      (h'.aux_sym_8340 fun β => (mono le_sup_right β).trans (hU (mem_range_self β)))

theorem AuxNs6560.aux_lem_593 (h : P.AuxNs6560 s n) (hs : AuxNs1718 s) : ∃ F : T.toAuxStruct262.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.aux_lem_15416
  refine aux_sym_223.aux_lem_593 (h.aux_mem_lem_2427 hs) (φ := R) ⟨?_, h.aux_sym_8340 fun β => ?_⟩
  · have := h.le (-R)
    rwa [neg_neg, low _ le_rfl, P.aux_eq_lem_9487] at this
  · rcases le_total β R with hβ | hβ
    · exact ((aux_sym_4375 _ (P.aux_sym_5596 _) aux_mem_lem_932).2 (P.aux_le_lem_3776 _)).trans
        (aux_sym_9837 (neg_le_neg hβ) aux_mem_lem_932)
    · rw [high _ hβ, P.aux_eq_lem_7196, aux_eq_lem_13946]; exact bot_le

theorem aux_lem_11418 : P.AuxNs6560 (0 : aux_sym_6440 𝔏).step T.o := by
  constructor
  · rintro _ ⟨β, rfl⟩
    dsimp only
    rw [aux_sym_8603]
    split_ifs with hβ
    · rw [P.aux_eq_lem_9487]; exact T.aux_sym_2354 _ (neg_nonneg.2 hβ) _ aux_mem_lem_932
    · rw [P.aux_eq_lem_7196, aux_eq_lem_13946]; exact bot_le
  · intro U hU
    have := hU (mem_range_self (0 : ℝ))
    simpa only [aux_sym_8603, le_refl, ↓reduceIte, P.aux_eq_lem_9487, neg_zero, aux_eq_lem_845 aux_mem_lem_932] using this

variable {y y' : aux_sym_6440 𝔏} {F G : T.toAuxStruct262.X}

theorem AuxNs6560.aux_le_lem_7885 (h : P.AuxNs6560 y.step F.pt.1) (h' : P.AuxNs6560 y'.step G.pt.1) (hy : AuxNs1718 y.step)
    (hy' : AuxNs1718 y'.step) (r : ℝ) : AuxNs423.aux_sym_3447 F G r ≤ aux_sym_6440.aux_sym_3447 y y' r := by
  have hm := h'.aux_sym_9569 hy' r
  obtain ⟨k, hk, hj, aux_sym_6589⟩ := P.aux_lem_32668 (hy.aux_decl_208 (hy'.aux_sym_60 r))
  have le : k ≤ F.pt.1 ⊓ T.aux_sym_9569 (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono hm fun _ => inf_le_right)
  have := aux_le_lem_6542 hk ((T.L Unit).inf_mem F.pt.2 (aux_mem_lem_1060 _ G.pt.2)) le
  rw [aux_eq_lem_3922, h.aux_sym_10069 hy, aux_sym_6440.aux_sym_3447, hy.integral_eq_lem_18 (hy'.aux_sym_60 r)]
  linarith

theorem AuxNs6560.aux_sym_9886 (h : P.AuxNs6560 y.step F.pt.1) (h' : P.AuxNs6560 y'.step G.pt.1) (hy : AuxNs1718 y.step)
    (hy' : AuxNs1718 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    AuxNs423.aux_sym_3447 F G r = aux_sym_6440.aux_sym_3447 y y' r := by
  have hm := h'.aux_sym_9569 hy' r
  have hsup := h.aux_decl_213 hm fun β => cmp β (β - r)
  rw [aux_eq_lem_14054, hsup.aux_sym_10069 (hy.aux_decl_213 (hy'.aux_sym_60 r)), hm.aux_sym_10069 (hy'.aux_sym_60 r), aux_sym_6440.aux_sym_3447,
    hy.integral_eq_lem_34 (hy'.aux_sym_60 r)]

theorem AuxNs6560.aux_le_lem_87 (h : P.AuxNs6560 y.step F.pt.1) (h' : P.AuxNs6560 y'.step G.pt.1) (hy : AuxNs1718 y.step)
    (hy' : AuxNs1718 y'.step) : dist F G ≤ dist y y' := by
  rw [AuxNs423.integral_dist_eq_lem_3, aux_sym_6440.integral_dist_eq_lem_3]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono
    ((AuxNs423.integrable_lem_15 F G).add (AuxNs423.integrable_lem_15 G F)) ((hy.integrable_lem_15 hy').add
    (hy'.integrable_lem_15 hy)) fun r => add_le_add (h.aux_le_lem_7885 h' hy hy' r) (h'.aux_le_lem_7885 h hy' hy r)) zero_le_two)

theorem AuxNs6560.aux_lem_575 (h : P.AuxNs6560 y.step F.pt.1) (h' : P.AuxNs6560 y'.step G.pt.1) (hy : AuxNs1718 y.step)
    (hy' : AuxNs1718 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  rw [AuxNs423.integral_dist_eq_lem_3, aux_sym_6440.integral_dist_eq_lem_3]
  simp only [h.aux_sym_9886 h' hy hy' cmp, h'.aux_sym_9886 h hy' hy fun a b => (cmp b a).symm]

theorem AuxNs6560.dist_eq_lem_142 (h : P.AuxNs6560 y.step F.pt.1) (hy : AuxNs1718 y.step) : dist F AuxNs423.o = aux_sym_2804 y := by
  have h0 : P.AuxNs6560 (0 : aux_sym_6440 𝔏).step (AuxNs423.o : T.toAuxStruct262.X).pt.1 := by rw [aux_eq_lem_14206]; exact aux_lem_11418
  exact h.aux_lem_575 h0 hy aux_lem_2976.aux_sym_3831 fun a b => by rw [aux_sym_8603]; split_ifs <;> simp

variable (P) in
theorem continuous_exists_lem : ∃ fld_2693 : aux_sym_6440 𝔏 → T.toAuxStruct262.X, Continuous fld_2693 ∧
    ∀ y : aux_sym_6440 𝔏, (range y.step).Finite → P.AuxNs6560 y.step (fld_2693 y).pt.1 := by
  let S := {y : aux_sym_6440 𝔏 | (range y.step).Finite}
  have ex : ∀ y : S, ∃ F : T.toAuxStruct262.X, P.AuxNs6560 y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.aux_lem_32668 (aux_lem_14077 y.2)
    obtain ⟨F, hF⟩ := hn.aux_lem_593 (aux_lem_14077 y.2)
    exact ⟨F, hF ▸ hn⟩
  choose f hf using ex
  have aux_sym_10973 : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [NNReal.coe_one, one_mul]
    exact (hf y).aux_le_lem_87 (hf y') (aux_lem_14077 y.2) (aux_lem_14077 y'.2)
  have aux_sym_6996 := isUniformInducing_val S
  have aux_sym_8177 : DenseRange ((↑) : S → aux_sym_6440 𝔏) := by rw [DenseRange, Subtype.range_coe]; exact aux_lem_17952
  refine ⟨(aux_sym_6996.isDenseInducing aux_sym_8177).extend f,
    (uniformContinuous_uniformly_extend aux_sym_6996 aux_sym_8177 aux_sym_10973.uniformContinuous).continuous, fun y hy => ?_⟩
  have e := uniformly_extend_of_ind aux_sym_6996 aux_sym_8177 aux_sym_10973.uniformContinuous ⟨y, hy⟩
  exact (congrArg (fun F : T.toAuxStruct262.X => P.AuxNs6560 y.step F.pt.1) e).mpr (hf ⟨y, hy⟩)

end AuxNs2376
end aux_sym_223
end aux_sym_4249
