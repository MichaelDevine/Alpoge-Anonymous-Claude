module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart12

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ J WittSubspaceNs754 Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv]
  {s s' : ℕ}
def sumDef_8 (u f : F) : ConvexMeasureNs1494 := if u = 1 then propIndicator (f = 1) else if f = 1 then -1 else 1
private lemma core_arithmetic_eq_lem_12940 (u f : F) : TensorLiouvilleNs178 (sumDef_8 u f) := by unfold sumDef_8; tac_step_10
private lemma core_arithmetic_eq_lem_20792 : sumDef_8 0 0 = 1 := by
  unfold sumDef_8; rw [if_neg (by decide), if_neg (by decide)]
private lemma core_arithmetic_ne_lem_38 (a : F) : sumDef_8 0 (a + 1) = -sumDef_8 0 a := by
  have z : (0 : F) ≠ 1 := by decide
  have o : (1 : F) + 1 = 0 := by decide
  rcases core_arithmetic_eq_zero_lem_560 a with rfl | rfl <;> simp [sumDef_8, z, o]
lemma combinatorics_graph_eq_zero_lem_90 {α : Type} {P : α → Prop} {f : α → α} {W : α → ConvexMeasureNs1494} (e : ∀ a, f (f a) = a)
    (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * propIndicator (P a) + W (f a) * propIndicator (P (f a)) = 0 := by
  by_cases p : P a
  · rw [core_arithmetic_eq_zero_lem_194 p, core_arithmetic_eq_zero_lem_194 (h a p), w a p]; ring
  · rw [core_arithmetic_eq_zero_lem_742 p, core_arithmetic_eq_zero_lem_742 fun q => p (e a ▸ h _ q)]; ring
lemma sum_eq_lem_1798 {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → ConvexMeasureNs1494} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * propIndicator (p b) = propIndicator q := by
  rw [Fintype.sum_eq_single a fun b hb => by simp [h, hb]]; simp [h, w]
lemma sum_eq_lem_344 {k : ℕ} (matrix_eq_zero_lem_168 : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → ConvexMeasureNs1494)
    (r : J × ((Unit ⊕ WittSubspaceNs754) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A),
    card A ≤ card J * (card Kv + 2 * k + 2) ∧
    TensorLiouvilleNs122 (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, TensorLiouvilleNs178 (L x)) ∧ ∀ x : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F,
      CoreArithmeticInjNs2 x = ∑ a, L (Sum.elim x a) * Deduction fun i => Sum.elim x a (r i) := by
  have h_exp_le_hyp_16 : ∀ j, matrixDef_726 (normDef_18 k (Fintype.equivFin J j)) = Fintype.equivFin J j :=
    fun j => abs_le_lem_134 ((Fin.is_lt _).trans_le matrix_eq_zero_lem_168)
  obtain ⟨e, he, he0⟩ : ∃ e : J → Fin (k + 1) → F, Function.Injective e ∧ ∀ j, e j 0 = 0 :=
    ⟨fun j => Fin.cons 0 (normDef_18 k (Fintype.equivFin J j)), fun i j h =>
      (Fintype.equivFin J).injective <|
      Fin.ext <| by simpa only [Fin.tail_cons, h_exp_le_hyp_16] using congrArg (fun g => matrixDef_726 (Fin.tail g)) h,
      fun _ => Fin.cons_zero _ _⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, fun y =>
    (∏ j, sumDef_8 0 (y (.inr (j, .inr (true, 0))) + y (.inr (j, .inr (false, 0))))) *
    propIndicator (∀ j, (∀ v, y (.inr (j, .inl v)) = y (.inl (j, .inl (.inl true))) * y (.inl (j, .inr v))) ∧
      ∀ mvpolyPolyDef_504 : Bool × Fin (k + 1), (y (.inl (j, .inl (.inl true))) = 1 →
        (y (.inl (j, .inl (.inl false))) = 1 ↔ mvpolyPolyDef_504.1 = true) → y (.inr (j, .inr mvpolyPolyDef_504)) = e j mvpolyPolyDef_504.2) ∧
        (y (.inl (j, .inl (.inl true))) ≠ 1 → y (.inr (j, .inr mvpolyPolyDef_504)) = 0)),
    fun w => w.2.elim (fun u => .inl (w.1, .inl (u.map (fun _ => true) id))) fun c => .inr (w.1, c),
    le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; ring),
    ?_, fun y => (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => core_arithmetic_eq_lem_12940 _ _).mul (TensorLiouvilleNs178.propIndicator _), fun x => ?_⟩
  · refine (TensorLiouvilleNs122.mul (card_prod_eq_lem_10 fun j => TensorLiouvilleNs122.val (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (j, .inr (true, 0))))
      (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (j, .inr (false, 0)))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (j, .inr (false, 0))))
      (fun u v _ => sumDef_8 0 (u + v)) fun _ _ _ => core_arithmetic_eq_lem_12940 _ _) (card_eq_lem_458 fun j => tensor_liouville_eq_lem_780
      (card_eq_lem_458 fun v => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (j, .inl v))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (j, .inl (.inl true))))
        (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (j, .inr v))) fun m a b => m = a * b)
      (card_eq_lem_458 fun mvpolyPolyDef_504 => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (j, .inl (.inl true))))
        (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (j, .inl (.inl false)))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (j, .inr mvpolyPolyDef_504)))
        fun a ρ m => (a = 1 → (ρ = 1 ↔ mvpolyPolyDef_504.1 = true) → m = e j mvpolyPolyDef_504.2) ∧ (a ≠ 1 → m = 0)))).mono
      (le_of_eq (by simp; ring)) fun _ => rfl
  let a := fun j => x (j, .inl (.inl true))
  let o := fun j => x (j, .inl (.inl false))
  let M := IsCoreArithmeticEqPred4 fun j k => x (j, .inl k)
  let W : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → ConvexMeasureNs1494 := fun b =>
    ∏ j, sumDef_8 0 (b (j, .inr (true, 0)) + b (j, .inr (false, 0)))
  let P : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → Prop := fun b =>
    (∀ j, (∀ v, b (j, .inl v) = a j * x (j, .inr v)) ∧
      ∀ mvpolyPolyDef_504 : Bool × Fin (k + 1), (a j = 1 →
        (o j = 1 ↔ mvpolyPolyDef_504.1) → b (j, .inr mvpolyPolyDef_504) = e j mvpolyPolyDef_504.2) ∧
        (a j ≠ 1 → b (j, .inr mvpolyPolyDef_504) = 0)) ∧
    ∀ i j, (∀ u : Unit ⊕ WittSubspaceNs754, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) → ∀ w, b (i, w) = b (j, w)
  refine Eq.trans ?_ (Fintype.sum_congr (fun a => W a * propIndicator (P a)) _ fun a =>
    ((congrArg (HMul.hMul (W a)) (tensor_liouville_eq_zero_lem_10 _ _)).symm.trans (mul_assoc _ _ _).symm))
  have hU : ∀ i j, (∀ u : Unit ⊕ WittSubspaceNs754, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) ↔ a i = a j ∧
      ∀ t, x (i, .inl (.inr t)) = x (j, .inl (.inr t)) := fun i j => by simp [Sum.forall, a]
  have fl : ∀ (a c : F) (β : Bool), a ≠ c → ((c = 1 ↔ β) ↔ ¬(a = 1 ↔ β)) := by decide
  have two : ∀ a b c : F, a ≠ b → a ≠ c → b = c := by decide
  have mtr : ∀ i j l, M i j → M i l →
      M j l :=
    fun i j l m m' => ⟨m.2.1, m'.2.1, fun t => (m.2.2 t).symm.trans (m'.2.2 t)⟩
  have polynomial_rings_eq_of_matrix_lem_166 : ∀ b, P b → ∀ i j, M i j → ∀ w, b (i, w) = b (j, w) :=
    fun b hb i j m => hb.2 i j ((hU i j).2 ⟨m.1.trans m.2.1.symm, m.2.2⟩)
  have own : ∀ b, P b → ∀ j, a j = 1 → ∀ (β : Bool) t,
      (o j = 1 ↔ β) → b (j, .inr (β, t)) = e j t :=
    fun b hb j h β t hβ => ((hb.1 j).2 (β, t)).1 h hβ
  have statement_type_bridge : ∀ b, P b → ∀ i j, M i j →
      o i = o j → i = j :=
    fun b hb i j m hr => he (funext fun t => by
      rw [← own b hb i m.1 (decide (o i = 1)) t (by simp), polynomial_rings_eq_of_matrix_lem_166 b hb i j m,
        own b hb j m.2.1 (decide (o i = 1)) t (by simp [hr])])
  rw [CoreArithmeticInjNs2]
  by_cases H : ∀ i, a i = 1 → ∃ μ, M i μ ∧
      o i ≠ o μ
  · choose! μ hμ using H
    obtain ⟨a0, hm, hn⟩ : ∃ a0 : J × (Kv ⊕ Bool × Fin (k + 1)) → F,
        (∀ j v, a0 (j, .inl v) = a j * x (j, .inr v)) ∧ ∀ j β t,
        a0 (j, .inr (β, t)) = if a j = 1 then
          (if (o j = 1 ↔ β) then e j t else e (μ j) t) else 0 :=
      ⟨fun w => w.2.elim (fun v => a w.1 * x (w.1, .inr v)) fun mvpolyPolyDef_504 =>
        if a w.1 = 1 then (if (o w.1 = 1 ↔ mvpolyPolyDef_504.1)
          then e w.1 mvpolyPolyDef_504.2 else e (μ w.1) mvpolyPolyDef_504.2) else 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
    symm
    refine sum_eq_lem_1798 a0 ?_ fun b => ?_
    · exact prod_eq_one fun j _ => by rw [hn, hn]; split_ifs <;> simp [he0, core_arithmetic_eq_lem_20792]
    constructor
    · intro hb
      have other : ∀ i j, M i j →
          o i ≠ o j → j = μ i :=
        fun i j m hr => statement_type_bridge b hb j (μ i) (mtr i j (μ i) m (hμ i m.1).1) (two _ _ _ hr (hμ i m.1).2)
      refine ⟨funext fun ⟨j, w⟩ => ?_, fun i h => ⟨μ i, (hμ i h).1, (hμ i h).2, fun l m => ?_⟩,
        fun i j m v => ?_⟩
      · rcases w with v | ⟨β, t⟩
        · rw [hm]; exact (hb.1 j).1 v
        · rw [hn]; split_ifs with h1 h2
          · exact own b hb j h1 β t h2
          · rw [polynomial_rings_eq_of_matrix_lem_166 b hb j (μ j) (hμ j h1).1]
            exact own b hb _ (hμ j h1).1.2.1 β t ((fl _ _ β (hμ j h1).2).2 h2)
          · exact ((hb.1 j).2 (β, t)).2 h1
      · by_cases hr : o i = o l
        · exact .inl (statement_type_bridge b hb i l m hr).symm
        · exact .inr (other i l m hr)
      · have := polynomial_rings_eq_of_matrix_lem_166 b hb i j m (.inl v)
        have m1 : a i = 1 := m.1
        have log_sum_prod_exists_lem : a j = 1 := m.2.1
        rw [(hb.1 i).1, (hb.1 j).1, m1, log_sum_prod_exists_lem, one_mul, one_mul] at this; exact this
    · rintro ⟨rfl, core_arithmetic_eq_lem_15176, zmodDef_48⟩
      have uniq : ∀ i l, M i l → l = i ∨ l = μ i := fun i l m => by
        obtain ⟨j, -, -, complex_analytic_eq_of_nat_deg_lem⟩ := core_arithmetic_eq_lem_15176 i m.1
        rcases complex_analytic_eq_of_nat_deg_lem (μ i) (hμ i m.1).1 with h | h
        · exact absurd (congrArg o h.symm) (hμ i m.1).2
        · rw [h]; exact complex_analytic_eq_of_nat_deg_lem l m
      refine ⟨fun j => ⟨hm j, fun ⟨β, t⟩ => ⟨fun h1 h2 => by rw [hn, if_pos h1, if_pos h2],
        fun h1 => by rw [hn, if_neg h1]⟩⟩, fun i j hij => ?_⟩
      obtain ⟨ha, core_arithmetic_eq_lem_3266⟩ := (hU i j).1 hij
      rintro (v | ⟨β, t⟩)
      · rw [hm, hm, ha]
        rcases core_arithmetic_eq_zero_lem_560 (a j) with h | h
        · rw [h, zero_mul, zero_mul]
        · rw [zmodDef_48 i j ⟨ha.trans h, h, core_arithmetic_eq_lem_3266⟩ v]
      · rw [hn, hn, ha]
        by_cases h : a j = 1
        · rw [if_pos h, if_pos h]
          have m : M i j := ⟨ha.trans h, h, core_arithmetic_eq_lem_3266⟩
          rcases uniq i j m with rfl | hj
          · rfl
          rcases uniq j i (mtr i j i m ⟨m.1, m.1, fun _ => rfl⟩) with rfl | hi
          · rfl
          have hr : o i ≠ o j := by
            rw [hj]; exact (hμ i m.1).2
          rw [← hj, ← hi]
          by_cases hA : (o i = 1 ↔ β)
          · rw [if_pos hA, if_neg fun hB => (fl _ _ β hr).1 hB hA]
          · rw [if_neg hA, if_pos ((fl _ _ β hr).2 hA)]
        · rw [if_neg h, if_neg h]
  · push_neg at H
    obtain ⟨i, hi, hno⟩ := H
    have h_step_hyp_51252 : M i i := ⟨hi, hi, fun _ => rfl⟩
    refine (core_arithmetic_eq_zero_lem_742 ?_).trans ?_
    · rintro ⟨core_arithmetic_eq_lem_15176, -⟩; obtain ⟨j, m, r, -⟩ := core_arithmetic_eq_lem_15176 i hi; exact r (hno j m)
    obtain ⟨δ, h_step_hyp_46482, h_le_hyp_3512⟩ : ∃ δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F, (∀ j v, δ (j, .inl v) = 0) ∧
        ∀ j β t, δ (j, .inr (β, t)) = if M i j ∧
          ¬(o i = 1 ↔ β) ∧ t = 0 then 1 else 0 :=
      ⟨fun w => w.2.elim (fun _ => 0) fun mvpolyPolyDef_504 => if M i w.1 ∧
        ¬(o i = 1 ↔ mvpolyPolyDef_504.1) ∧ mvpolyPolyDef_504.2 = 0 then 1 else 0,
        fun _ _ => rfl, fun _ _ _ => rfl⟩
    have cls : ∀ b, P b → ∀ j, M i j → j = i :=
      fun b hb j m => (statement_type_bridge b hb i j m (hno j m)).symm
    have hP : ∀ b, P b → P (b + δ) := fun b hb =>
      ⟨fun j => ⟨fun v => by rw [Pi.add_apply, h_step_hyp_46482, add_zero]; exact (hb.1 j).1 v,
        fun ⟨β, t⟩ => ⟨fun h1 h2 => by
          rw [Pi.add_apply, h_le_hyp_3512, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).1 h1 h2
          · exact fun c => c.2.1 (by rwa [hno j c.1]),
        fun h1 => by
          rw [Pi.add_apply, h_le_hyp_3512, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).2 h1
          · exact fun c => h1 c.1.2.1⟩⟩,
      fun i' j' hij w => by
        obtain ⟨ha, core_arithmetic_eq_lem_3266⟩ := (hU i' j').1 hij
        have hm : M i i' ↔ M i j' :=
          ⟨fun m => ⟨m.1, ha.symm.trans m.2.1, fun t => (m.2.2 t).trans (core_arithmetic_eq_lem_3266 t)⟩,
           fun m => ⟨m.1, ha.trans m.2.1, fun t => (m.2.2 t).trans (core_arithmetic_eq_lem_3266 t).symm⟩⟩
        rcases w with v | ⟨β, t⟩
        · rw [Pi.add_apply, Pi.add_apply, h_step_hyp_46482, h_step_hyp_46482, hb.2 i' j' hij]
        · rw [Pi.add_apply, Pi.add_apply, h_le_hyp_3512, h_le_hyp_3512, hb.2 i' j' hij, hm]⟩
    have hW : ∀ b, P b → W (b + δ) = -W b := fun b hb => by
      have hd : ∀ j, j ≠ i → ∀ β, δ (j, .inr (β, 0)) = 0 := fun j hj β => by
        rw [h_le_hyp_3512, if_neg]; exact fun c => hj (cls b hb j c.1)
      have hdi : δ (i, .inr (true, 0)) + δ (i, .inr (false, 0)) = 1 := by
        have z : (0 : F) ≠ 1 := by decide
        rw [h_le_hyp_3512, h_le_hyp_3512]; rcases core_arithmetic_eq_zero_lem_560 (o i) with h | h <;> simp [h, h_step_hyp_51252, z]
      show ∏ j, _ = -∏ j, _
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), ← neg_mul]
      congr 1
      · rw [Pi.add_apply, Pi.add_apply, add_add_add_comm, hdi, core_arithmetic_ne_lem_38]
      · exact prod_congr rfl fun j hj => by
          rw [Pi.add_apply, Pi.add_apply, hd j (ne_of_mem_erase hj), hd j (ne_of_mem_erase hj),
            add_zero, add_zero]
    have mvpoly_poly_det_exists_lem_2 : ∀ a : F, a + a = 0 := by decide
    have hgg : ∀ b : J × (Kv ⊕ Bool × Fin (k + 1)) → F, b + δ + δ = b := fun b => funext fun w => by
      rw [Pi.add_apply, Pi.add_apply, add_assoc, mvpoly_poly_det_exists_lem_2, add_zero]
    symm
    refine sum_ninvolution (fun b => b + δ) (fun b => combinatorics_graph_eq_zero_lem_90 (f := fun b => b + δ) hgg hP hW b)
      (fun b _ h => ?_) (fun _ => mem_univ _) hgg
    have := congrFun h (i, .inr (decide (o i ≠ 1), 0))
    rw [Pi.add_apply, h_le_hyp_3512, if_pos] at this
    · simp at this
    · exact ⟨h_step_hyp_51252, by simp, rfl⟩
lemma combinatorics_graph_prop_lem_1394 {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    TensorLiouvilleNs122 (1000 * card J * (card WittSubspaceNs754 + card Kv + 1) * (σ + 1) ^ 2)
      (Deduction (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv)) :=
  tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_876 _ J WittSubspaceNs754 Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h
    (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun x => by simp only [Deduction, funext_iff]
variable {N k τ v b : ℕ}
lemma combinatorics_graph_prop_lem_60 (matrix_eq_zero_lem_168 : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card WittSubspaceNs754 + card Kv + 2 * k + 4 ≤ b) :
    TensorLiouvilleNs122 (1002 * (N * b * (k + 1) ^ 2)) (CoreArithmeticInjNs2 (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv)) := by
  obtain ⟨A, _, L, r, hA, hL, -, e⟩ := sum_eq_lem_344 (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv) (matrix_eq_zero_lem_168.trans hN)
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (tensor_liouville_prop_of_card_sum_lem (hL.mul (tensor_liouville_eq_lem_614 (combinatorics_graph_prop_lem_1394 (WittSubspaceNs754 := Unit ⊕ WittSubspaceNs754)
    (Kv := Kv ⊕ Bool × Fin (k + 1)) (matrix_eq_zero_lem_168.trans hN)) r))) e) ?_
  have h1 := Nat.mul_le_mul_right ((k + 1) ^ 2) (Nat.mul_le_mul matrix_eq_zero_lem_168 hb)
  have h2 : N * b ≤ N * b * (k + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] at *
  nlinarith

def CoreArithmeticNs636 {n h : ℕ} (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (z : Bool × Fin n × Kv → F) : ConvexMeasureNs1494 :=
  propIndicator (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => matrixDef_726 fun b => z (false, q, matrix_linear_eventually_of_submodule_lem_4 b)) p, i))
private lemma abs_iff_lem_22 {a b x y M : ℕ} (hx : x < M) (hy : y < M) :
    a * M + x < b * M + y ↔ a < b ∨ a = b ∧ x < y := by
  rcases lt_trichotomy a b with h | rfl | h
  · have := Nat.mul_le_mul_right M (show a + 1 ≤ b from h)
    simp only [h, true_or, iff_true]; nlinarith
  · simp
  · have := Nat.mul_le_mul_right M (show b + 1 ≤ a from h)
    simp only [h.not_gt, h.ne', false_or, false_and, iff_false, not_lt]; nlinarith
private lemma core_arithmetic_eq_lem_14326 {N : ℕ} {V : Type} (hN : N ≤ 2 ^ τ) (T : Bool × Fin N → Fin τ → F)
    (hT : ∀ q, T (false, q) = normDef_18 τ q) (v : Bool × Fin N → V → F) :
    (convexMeasureDef_100 (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) ∧
      ∀ i j, IsCoreArithmeticEqPred4 (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) i j →
        ∀ k, v i k = v j k) ↔
    ∃ σ : Fin N ≃ Fin N, ∀ p, T (true, p) = normDef_18 τ (σ p) ∧ v (true, p) = v (false, σ p) := by
  have core_arithmetic_eq_lem_15176 : ∀ q q' : Fin N, normDef_18 τ q = normDef_18 τ q' ↔ q = q' := fun q q' =>
    ⟨fun e => Fin.ext (by rw [← abs_le_lem_134 (q.2.trans_le hN), e, abs_le_lem_134 (q'.2.trans_le hN)]),
      fun e => e ▸ rfl⟩
  have hR : ∀ i j : Bool × Fin N, (cond i.1 (1 : F) 0 = cond j.1 1 0) ↔ i.1 = j.1 := by
    rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ <;> simp
  have hM : ∀ i j, (∀ k, T i k = T j k) ↔ T i = T j := fun i j => funext_iff.symm
  simp only [convexMeasureDef_100, IsCoreArithmeticEqPred4, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, true_and, true_implies,
    ne_eq, hR, hM]
  constructor
  · rintro ⟨h, e⟩
    choose g hg using fun p => h (true, p)
    have hg1 : ∀ p, g p = (false, (g p).2) := fun p => Prod.ext (by simpa using (hg p).2.1) rfl
    have inj : Function.Injective fun p => (g p).2 := fun p p' (h' : (g p).2 = (g p').2) => by
      have := ((hg p).2.2 (true, p') (by rw [(hg p).1, (hg p').1, hg1 p, hg1 p', h'])).resolve_right
        fun c => (hg p).2.1 (by rw [← c])
      exact (Prod.ext_iff.1 this).2.symm
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun p => ?_⟩
    have t : T (true, p) = T (false, (g p).2) := (hg p).1.trans (congrArg T (hg1 p))
    exact ⟨t.trans (hT _), by first | exact e _ _ t | exact funext (e _ _ t)⟩
  · rintro ⟨σ, hσ⟩
    have hG : ∀ j, T j = normDef_18 τ (cond j.1 (σ j.2) j.2) := by
      rintro ⟨(_ | _), q⟩; exacts [hT q, (hσ q).1]
    simp only [hG, core_arithmetic_eq_lem_15176]
    refine ⟨fun i => ⟨(!i.1, cond i.1 (σ i.2) (σ.symm i.2)), ?_⟩, ?_⟩
    · rcases i with ⟨(_ | _), q⟩ <;> refine ⟨by simp, by simp, ?_⟩ <;> rintro ⟨(_ | _), q'⟩ h <;>
        simp_all [σ.injective.eq_iff, Equiv.eq_symm_apply]
    · rintro ⟨(_ | _), x⟩ ⟨(_ | _), y⟩ h <;> intros <;> simp only [cond_true, cond_false, core_arithmetic_eq_lem_15176] at h
      · rw [h]
      · rw [h, (hσ y).2]
      · rw [← h, (hσ x).2]
      · rw [σ.injective h]
lemma combinatorics_graph_exists_lem_174 {n h : ℕ} (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → ConvexMeasureNs1494)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, LinearRecurrenceNs152 (r · i)) ∧
    TensorLiouvilleNs122 (n * (5 * (h + τ) + 3)) L ∧ (∀ x, TensorLiouvilleNs178 (L x)) ∧
    ∀ z, CoreArithmeticNs636 (n := n + 1) matrix_linear_eventually_of_submodule_lem_4 z = ∑ a, L (Sum.elim z a) * CoreArithmeticInjNs2 (r (Sum.elim z a)) := by
  haveI : Nonempty (Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ) :=
    ⟨.inl (true, 0, Classical.arbitrary Kv)⟩
  refine ⟨fun y => propIndicator (∀ p : Fin n, matrixDef_726 (fun b => y (.inl (true, p.castSucc, matrix_linear_eventually_of_submodule_lem_4 b))) * 2 ^ τ +
      matrixDef_726 (fun t => y (.inr (p.castSucc, t))) <
      matrixDef_726 (fun b => y (.inl (true, p.succ, matrix_linear_eventually_of_submodule_lem_4 b))) * 2 ^ τ + matrixDef_726 (fun t => y (.inr (p.succ, t)))),
    fun y IsDerivExistsPred14 => Sum.elim (Sum.elim (fun b => cond b 1 (cond IsDerivExistsPred14.1.1 1 0))
      fun t => cond IsDerivExistsPred14.1.1 (y (.inr (IsDerivExistsPred14.1.2, t))) (normDef_18 τ IsDerivExistsPred14.1.2 t))
      (fun i => y (.inl (IsDerivExistsPred14.1.1, IsDerivExistsPred14.1.2, i))) IsDerivExistsPred14.2,
    ?_, tensor_liouville_eq_lem_548 (card_eq_lem_458 fun p => TensorLiouvilleNs122.tensor_liouville_lt_lem (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
      (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)) (by simp), fun _ => TensorLiouvilleNs178.propIndicator _, fun z => ?_⟩
  · rintro ⟨⟨(_ | _), p⟩, ((_ | _) | t) | i⟩ <;> first | exact LinearRecurrenceNs152.const _ | exact LinearRecurrenceNs152.polynomialRingsDef_42 _
  have hq : ∀ q : Fin (n + 1), (q : ℕ) < 2 ^ τ := fun q => q.2.trans_le hn
  have core_arithmetic_eq_lem_15176 : ∀ q : Fin (n + 1), matrixDef_726 (normDef_18 τ q) = q := fun q => abs_le_lem_134 (hq q)
  simp only [CoreArithmeticNs636, CoreArithmeticInjNs2, tensor_liouville_eq_zero_lem_10, Sum.elim_inl, Sum.elim_inr]
  symm
  refine TensorLiouvilleNs80.sum_eq_lem_2570
    (fun pt => normDef_18 τ (Tuple.sort (fun q => matrixDef_726 fun b => z (false, q, matrix_linear_eventually_of_submodule_lem_4 b)) pt.1) pt.2)
    fun a => ?_
  rw [core_arithmetic_eq_lem_14326 hn (fun j t => cond j.1 (a (j.2, t)) (normDef_18 τ j.2 t)) (fun _ => rfl)
    fun j k => z (j.1, j.2, k)]
  constructor
  · rintro ⟨hl, σ, hσ⟩
    have hk : ∀ p, (matrixDef_726 fun b => z (true, p, matrix_linear_eventually_of_submodule_lem_4 b)) = matrixDef_726 fun b => z (false, σ p, matrix_linear_eventually_of_submodule_lem_4 b) :=
      fun p => congrArg matrixDef_726 (funext fun b => congrFun (hσ p).2 (matrix_linear_eventually_of_submodule_lem_4 b))
    have ht : ∀ p, (matrixDef_726 fun t => a (p, t)) = σ p := fun p => by
      rw [show (fun t => a (p, t)) = normDef_18 τ (σ p) from (hσ p).1, core_arithmetic_eq_lem_15176]
    obtain rfl : σ = Tuple.sort (fun q => matrixDef_726 fun b => z (false, q, matrix_linear_eventually_of_submodule_lem_4 b)) :=
      Tuple.eq_sort_iff'.2 (Fin.strictMono_iff_lt_succ.2 fun p =>
      Prod.Lex.toLex_lt_toLex.2 (by
        have := hl p; rw [hk, hk, ht, ht, abs_iff_lem_22 (hq _) (hq _)] at this; exact this))
    exact ⟨funext fun pt => congrFun (hσ pt.1).1 pt.2, fun p i => congrFun (hσ p).2 i⟩
  · rintro ⟨rfl, hs⟩
    refine ⟨fun p => ?_, Tuple.sort (fun q => matrixDef_726 fun b => z (false, q, matrix_linear_eventually_of_submodule_lem_4 b)),
      fun p => ⟨rfl, funext (hs p)⟩⟩
    have hk : ∀ p, (matrixDef_726 fun b => z (true, p, matrix_linear_eventually_of_submodule_lem_4 b)) =
        matrixDef_726 fun b => z (false, Tuple.sort (fun q => matrixDef_726 fun b => z (false, q, matrix_linear_eventually_of_submodule_lem_4 b)) p, matrix_linear_eventually_of_submodule_lem_4 b) :=
      fun p => congrArg matrixDef_726 (funext fun b => hs p (matrix_linear_eventually_of_submodule_lem_4 b))
    dsimp only
    rw [hk, hk, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, abs_iff_lem_22 (hq _) (hq _)]
    exact Prod.Lex.toLex_lt_toLex.1
      ((Tuple.eq_sort_iff' (f := fun q => matrixDef_726 fun b => z (false, q, matrix_linear_eventually_of_submodule_lem_4 b))).1 rfl
      Fin.castSucc_lt_succ)
lemma combinatorics_graph_exists_lem_340 {n h : ℕ} (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → ConvexMeasureNs1494)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, LinearRecurrenceNs152 (r · i)) ∧ TensorLiouvilleNs122 (n * (5 * (h + τ) + 3)) L ∧
    ∀ z, CoreArithmeticNs636 (n := n + 1) matrix_linear_eventually_of_submodule_lem_4 z = ∑ a, L (Sum.elim z a) * CoreArithmeticInjNs2 (r (Sum.elim z a)) := by
  obtain ⟨L, r, h1, h2, -, h3⟩ := combinatorics_graph_exists_lem_174 matrix_linear_eventually_of_submodule_lem_4 hn; exact ⟨L, r, h1, h2, h3⟩

end
end PlacedTensorLiouville.PlaquetteModels
