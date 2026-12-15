module
public import Proofs.CoreArithmetic.CoreArithmeticNs586CoreArithmeticEqPart4

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {T η : ℕ} {WittSubspaceNs754 Kv : Type}

abbrev coreArithmeticDef_1634 (η : ℕ) (Kv : Type) := (Bool × Bool × F × BitHypercube η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev coreArithmeticDef_1838 (η : ℕ) (WittSubspaceNs754 Kv : Type) := BitHypercube η × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) ⊕ coreArithmeticDef_1634 η Kv
abbrev coreArithmeticDef_354 (η : ℕ) (WittSubspaceNs754 : Type) := BitHypercube η × (Bool ⊕ WittSubspaceNs754) ⊕ Bool × (F × BitHypercube η) × Option (Bool × Fin η)
def coreArithmeticDef_2438 : coreArithmeticDef_354 η WittSubspaceNs754 → coreArithmeticDef_1838 η WittSubspaceNs754 Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def coreArithmeticDef_574 (x : coreArithmeticDef_1838 η WittSubspaceNs754 Kv → F) : Fin 3 → ((F × BitHypercube η) ⊕ F × BitHypercube η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![coreArithmeticDef_924 (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
            fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim tensorLiouvilleDef_16 fun n => tensorLiouvilleDef_16 (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    coreArithmeticDef_924 (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim tensorLiouvilleDef_16 fun n => tensorLiouvilleDef_16 (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    coreArithmeticDef_924 (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim tensorLiouvilleDef_16 fun n => tensorLiouvilleDef_16 (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]

private lemma core_arithmetic_eq_lem_10418 {ι : Type} {c : Prop} [Decidable c] {f g : (ι → F) → F} (hf : LinearRecurrenceNs152 f) (hg : LinearRecurrenceNs152 g) :
    LinearRecurrenceNs152 fun x => if c then f x else g x := by
  by_cases h : c <;> simpa [h]

lemma core_arithmetic_eq_lem_16710 (q p) : LinearRecurrenceNs152 fun x : coreArithmeticDef_1838 η WittSubspaceNs754 Kv → F => coreArithmeticDef_574 x q p := by
  have : Nonempty (coreArithmeticDef_1838 η WittSubspaceNs754 Kv) := ⟨.inl (0, .inl (.inl true))⟩
  fin_cases q <;> refine core_arithmetic_eq_lem_5202 (fun n => ?_) (fun n => ?_) (fun n k => ?_) (fun n k => ?_) p <;>
    rcases n with n | n <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    first
    | exact LinearRecurrenceNs152.polynomialRingsDef_42 _
    | exact LinearRecurrenceNs152.const _
    | exact core_arithmetic_eq_lem_10418 (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.const _)
    | (cases k <;> first | exact LinearRecurrenceNs152.polynomialRingsDef_42 _ | exact LinearRecurrenceNs152.const _)

variable [Fintype WittSubspaceNs754] [Fintype Kv]

def ConvexMeasureNs1974 (G : CoreArithmeticNs1034 T η) (y : BitHypercube T × coreArithmeticDef_1838 η WittSubspaceNs754 Kv → F) : Prop := ∀ (s : Bool) (n : F × BitHypercube η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.mvpolyPolyDef_12 s n.2, .inr ((s, false, n), r))

lemma core_arithmetic_eq_lem_16100 (G : CoreArithmeticNs1034 T η) :
    TensorLiouvilleNs122 (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : BitHypercube T × coreArithmeticDef_1838 η WittSubspaceNs754 Kv → F => propIndicator (ConvexMeasureNs1974 G y) := by
  have h (j : Bool × F × BitHypercube η) := tensor_liouville_eq_lem_780
    (card_eq_lem_458 fun k : Kv => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (ι := BitHypercube T × coreArithmeticDef_1838 η WittSubspaceNs754 Kv) (0, .inr ((j.1, false, j.2), .inl none)))
      (LinearRecurrenceNs152.polynomialRingsDef_42 (0, .inr ((j.1, false, j.2), .inr k))) (LinearRecurrenceNs152.polynomialRingsDef_42 (0, .inr ((j.1, false, j.2), .inl none)))
      fun a b _ => a ≠ 1 → b = 0)
    (card_eq_lem_458 fun r : Option (Bool × Fin η) ⊕ Kv =>
      tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (ι := BitHypercube T × coreArithmeticDef_1838 η WittSubspaceNs754 Kv) (0, .inr ((j.1, true, j.2), r)))
        (LinearRecurrenceNs152.polynomialRingsDef_42 (G.mvpolyPolyDef_12 j.1 j.2.2, .inr ((j.1, false, j.2), r))) (LinearRecurrenceNs152.polynomialRingsDef_42 (0, .inr ((j.1, true, j.2), r)))
        fun a b _ => a = b)
  refine (card_eq_lem_458 h).mono (le_of_eq ?_) fun y => ?_
  · simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, ZMod.card]
    ring
  · simp only [ConvexMeasureNs1974, Prod.forall]

lemma prod_eq_of_sum_lem_50 (G : CoreArithmeticNs1034 T η) (m : (coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F) → Bool → coreArithmeticDef_1572 T η → BitHypercube η) (ok : ∀ c, convexMeasureDef_100 c → G.ConvexMeasureSitesNs2 c (m c))
    (x : BitHypercube T → BitHypercube η × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) : coreArithmeticDef_1132 x = ∑ u : BitHypercube T → coreArithmeticDef_1634 η Kv → F,
      (propIndicator ((fun s (p : PureShimura T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.matrix_linear_prop_of_val_lem_8 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          convexMeasureDef_100 fun (j : coreArithmeticDef_1572 T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, propIndicator (ConvexMeasureNs1974 G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      prodDef_10 fun g p => coreArithmeticDef_574 (Sum.elim (x g) (u g)) p.1 p.2 := by
  rw [coreArithmeticDef_1132, core_arithmetic_eq_lem_22294]
  simp only [prodDef_10, Fin.prod_univ_three, coreArithmeticDef_574, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, core_arithmetic_eq_lem_22440, prod_eq_lem_438, ← prod_eq_lem_524, Sum.elim_inl, Sum.elim_inr]
  let c : coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F := fun j t => x j.1 (j.2, .inl t)
  let v : coreArithmeticDef_1572 T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → PureShimura T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.matrix_linear_prop_of_val_lem_8 c (m c) s p) (matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (G.artinGaloisDef_450 c (m c) s) v p)
  let u₀ : BitHypercube T → coreArithmeticDef_1634 η Kv → F := fun g q =>
    cond q.1.2.1 (G.coreArithmeticDef_2076 q.1.1 (full q.1.1) g q.1.2.2) (full q.1.1 (g, q.1.2.2)) q.2
  refine (TensorLiouvilleNs80.sum_eq_lem_2570 u₀ fun u => ?_).symm
  constructor
  · rintro ⟨⟨⟨h_eq_hyp_7236, h_eq_hyp_6104⟩, hw⟩, hp⟩
    have hc : ∀ s g n t, u g ((s, false, n), .inl t) = G.matrix_linear_prop_of_val_lem_8 c (m c) s (g, n) t := fun s g n t =>
      congrFun (congrFun (congrFun h_eq_hyp_7236 s) (g, n)) t
    have hr : ∀ s g n r, u g ((s, true, n), r) = u (g + G.mvpolyPolyDef_12 s n.2) ((s, false, n), r) := fun s g n r => by
      simpa only [add_zero, Sum.elim_inr] using (hw g s n).2 r
    have h0 : ∀ s g n k, G.matrix_linear_prop_of_val_lem_8 c (m c) s (g, n) none ≠ 1 → u g ((s, false, n), .inr k) = 0 := fun s g n k h => by
      have := (hw g s n).1 k
      simp only [add_zero, Sum.elim_inr, hc] at this
      exact this h
    have key := (CoreArithmeticNs1034.core_arithmetic_eq_zero_lem_42 h_eq_hyp_6104 (ok c h_eq_hyp_6104) v fun s p k => u p.1 ((s, false, p.2), .inr k)).1
      ⟨fun s p h => funext fun k => h0 s p.1 p.2 k h, fun g => ?_, fun g => ?_, fun g => ?_⟩
    rotate_left
    · have := (hp g).1.1
      simp only [hc] at this
      exact this
    · have := (hp g).1.2
      simp only [hr, hc] at this
      exact this
    · have := (hp g).2
      simp only [hr, hc] at this
      exact this
    refine ⟨funext fun g => funext fun q => ?_, h_eq_hyp_6104, key.2⟩
    obtain ⟨⟨s, b, n⟩, r⟩ := q
    have e : ∀ g, u g ((s, false, n), r) = full s (g, n) r := fun g => by
      rcases r with t | k
      · exact hc s g n t
      · exact congrFun (congrFun (key.1 s) (g, n)) k
    cases b
    · exact e g
    · rw [hr]
      exact e _
  · rintro ⟨rfl, h_eq_hyp_6104, hmt⟩
    obtain ⟨h0, h1, h2, h3⟩ :=
      (CoreArithmeticNs1034.core_arithmetic_eq_zero_lem_42 h_eq_hyp_6104 (ok c h_eq_hyp_6104) v fun s => matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (G.artinGaloisDef_450 c (m c) s) v).2 ⟨fun _ => rfl, hmt⟩
    refine ⟨⟨⟨rfl, h_eq_hyp_6104⟩, fun g s n => ⟨fun k h => ?_, fun r => ?_⟩⟩, fun g => ⟨⟨h1 g, h2 g⟩, h3 g⟩⟩
    · simp only [add_zero, Sum.elim_inr] at h ⊢
      exact congrFun (h0 s (g, n) h) k
    · simp only [add_zero, Sum.elim_inr]
      rfl

lemma core_arithmetic_prop_lem_3200 (hc : IsAbsExistsPred126) (WittSubspaceNs754 Kv : Type) [Fintype WittSubspaceNs754] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card WittSubspaceNs754 + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    CoreArithmeticNs3216 (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (coreArithmeticDef_1132 (T := T) (J := BitHypercube η) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_10 (Q := Fin 3) (J := (F × BitHypercube η) ⊕ F × BitHypercube η) (WittSubspaceNs754 := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := core_arithmetic_le_lem_4288 h1
  obtain ⟨m, hm, hpc⟩ := G.core_arithmetic_eq_lem_15636 hc WittSubspaceNs754 (by omega) h2
  have hy : card WittSubspaceNs754 + T ≤ (card WittSubspaceNs754 + T) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hK : card (coreArithmeticDef_354 η WittSubspaceNs754) < x := calc
    card (coreArithmeticDef_354 η WittSubspaceNs754) = 2 ^ η * (2 + card WittSubspaceNs754 + 4 * (2 * η + 1)) := by
      simp [coreArithmeticDef_354, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
      ring
    _ ≤ 2 ^ η * (15 * (card WittSubspaceNs754 + T)) := Nat.mul_le_mul_left _ (by omega)
    _ < 2 ^ η * (10 ^ 16 * (card WittSubspaceNs754 + T) ^ 5) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ hy)) (by positivity)
    _ = 10 ^ 16 * 2 ^ η * (card WittSubspaceNs754 + T) ^ 5 := by ring
    _ ≤ x := h3
  have hle : 10 ^ 16 * (2 ^ T * 2 ^ η) * (card WittSubspaceNs754 + T) ^ 5 ≤ x * 2 ^ T := by
    rw [show 10 ^ 16 * (2 ^ T * 2 ^ η) * (card WittSubspaceNs754 + T) ^ 5 = 2 ^ T * (10 ^ 16 * 2 ^ η * (card WittSubspaceNs754 + T) ^ 5) by ring,
      mul_comm x]
    exact Nat.mul_le_mul_left _ h3
  have h_eq_hyp_7236 := hpc (BitHypercube T × coreArithmeticDef_354 η WittSubspaceNs754) (fun z j t => z (j.1, .inl (j.2, t)))
    (fun z s p t => z (p.1, .inr (s, p.2, t))) (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
  refine ⟨coreArithmeticDef_1634 η Kv, inferInstance, fun y : BitHypercube T → coreArithmeticDef_1838 η WittSubspaceNs754 Kv → F =>
      propIndicator ((fun s (p : PureShimura T η) t => y p.1 (.inr ((s, false, p.2), .inl t))) =
              G.matrix_linear_prop_of_val_lem_8 (fun j t => y j.1 (.inl (j.2, .inl t))) (m fun j t => y j.1 (.inl (j.2, .inl t))) ∧
        convexMeasureDef_100 fun (j : coreArithmeticDef_1572 T η) t => y j.1 (.inl (j.2, .inl t))) * ∏ g, propIndicator (ConvexMeasureNs1974 G fun p => y (g + p.1) p.2),
    fun y p => coreArithmeticDef_574 y p.1 p.2, le_of_eq ?_, ?_, fun y => (TensorLiouvilleNs178.propIndicator _).mul (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.propIndicator _),
    fun _ => core_arithmetic_eq_lem_16710 _ _, fun y => prod_eq_of_sum_lem_50 G m hm y⟩
  · simp [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
    ring
  · exact ((CoreArithmeticNs1730.polynomialRingsDef_20 hT (fun _ => tensor_liouville_eq_lem_548 h_eq_hyp_7236 hle) hK h4).core_arithmetic_eq_lem_22754 coreArithmeticDef_2438).mul (CoreArithmeticNs1730.convexMeasureDef_16 (prod_eq_lem_326 (core_arithmetic_eq_lem_16100 G)))

theorem core_arithmetic_prop_lem_1150 (hc : IsAbsExistsPred126) (T N : ℕ) (J WittSubspaceNs754 Kv : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (matrix_eq_zero_lem_168 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card WittSubspaceNs754 + T) ^ 8 ≤ 2 ^ T) :
    CoreArithmeticNs3216 (100 * N * (card Kv + (card WittSubspaceNs754 + T) ^ 12)) (N * (card WittSubspaceNs754 + T) ^ 10) (100 * N * (card Kv + card WittSubspaceNs754 + T))
      (coreArithmeticDef_1132 (T := T) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_10 (Q := Fin 3) (J := Fin (16 * N)) (WittSubspaceNs754 := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := le_trans Nat.one_le_two_pow h1
  have h_step_hyp_40502 : 4 ≤ (card WittSubspaceNs754 + T) ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hA1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hA2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    omega
  have h_le_hyp_6070 : T / 2 + 1 ≤ Nat.log 2 N + 1 := by
    have := Nat.le_log_of_pow_le (by norm_num) h1
    omega
  have h_step_hyp_33804 : Nat.log 2 N + 1 < T := by
    have h4 : N * 4 ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ h_step_hyp_40502) h2
    have e : 2 ^ T = 2 ^ (T - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega : N ≠ 0) (show N < 2 ^ (T - 1) by omega)
    omega
  generalize Nat.log 2 N + 1 = η at hA1 hA2 h_le_hyp_6070 h_step_hyp_33804
  set y := card WittSubspaceNs754 + T with hy
  have h_step_hyp_5276 : T ≤ y := by omega
  have hx3 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 := calc
    10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
    _ = N * (2 * 10 ^ 16) * y ^ 5 := by ring
    _ ≤ N * y ^ 3 * y ^ 5 := by
      gcongr
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ^ 8 ≤ y) 3)
    _ = N * y ^ 8 := by ring
  refine CoreArithmeticNs3216.mono (((core_arithmetic_prop_lem_2572 ?_).trans (core_arithmetic_prop_lem_3200 hc WittSubspaceNs754 Kv hT h_le_hyp_6070 h_step_hyp_33804.le hx3 h2)).trans (core_arithmetic_prop_lem_2296 ?_ ?_)) ?_ ?_ ?_
  · simp [ZMod.card]
    omega
  · simp [ZMod.card]
    omega
  · simp
    omega
  · have e1 : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := calc
      N * y ^ 8 * T ^ 4 ≤ N * y ^ 8 * y ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_step_hyp_5276 4)
      _ = N * y ^ 12 := by ring
    have e2 : 4 * 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 4 * (2 * N) * (2 * card Kv + 2 * T + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have matrix_linear_eq_lem_9940 : N * T ≤ N * y ^ 12 := Nat.mul_le_mul_left _ (le_trans h_step_hyp_5276 (Nat.le_self_pow (by norm_num) _))
    have matrix_linear_eq_lem_662 : N ≤ N * y ^ 12 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  · simp only [zero_add, add_zero]
    calc N * y ^ 8 * T ^ 2 ≤ N * y ^ 8 * y ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_step_hyp_5276 2)
      _ = N * y ^ 10 := by ring
  · have matrix_linear_eq_lem_8308 : 8 * 2 ^ η * (2 * η + 1 + card Kv) ≤ 8 * (2 * N) * (2 * T + 1 + card Kv) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have core_arithmetic_eq_lem_18972 : N ≤ N * T := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
