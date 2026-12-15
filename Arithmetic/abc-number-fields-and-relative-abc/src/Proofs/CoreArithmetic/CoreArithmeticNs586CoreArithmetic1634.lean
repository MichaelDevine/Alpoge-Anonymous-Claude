module

public import Proofs.CoreArithmetic.CoreArithmeticNs586CoreArithmeticEqPart2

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

lemma core_arithmetic_eq_lem_16710 (q p) : LinearRecurrenceNs152 fun x : coreArithmeticDef_1838 η WittSubspaceNs754 Kv → F => coreArithmeticDef_574 x q p := by
  have : Nonempty (coreArithmeticDef_1838 η WittSubspaceNs754 Kv) := ⟨.inr ((true, true, 0, 0), .inl none)⟩
  fin_cases q <;> refine core_arithmetic_eq_lem_5202 ?_ ?_ ?_ ?_ p <;> rintro (j | j) <;>
    first
    | exact .polynomialRingsDef_42 _
    | exact .const _
    | exact LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => .polynomialRingsDef_42 _) fun _ => .const _
    | exact fun _ => .polynomialRingsDef_42 _
    | exact fun _ => .const _
    | (rintro (_ | t); exacts [.const _, .polynomialRingsDef_42 _])

variable [Fintype WittSubspaceNs754] [Fintype Kv]

def ConvexMeasureNs1974 (G : CoreArithmeticNs1034 T η) (y : BitHypercube T × coreArithmeticDef_1838 η WittSubspaceNs754 Kv → F) : Prop := ∀ (s : Bool) (n : F × BitHypercube η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.mvpolyPolyDef_12 s n.2, .inr ((s, false, n), r))

lemma core_arithmetic_eq_lem_16100 (G : CoreArithmeticNs1034 T η) :
    TensorLiouvilleNs122 (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : BitHypercube T × coreArithmeticDef_1838 η WittSubspaceNs754 Kv → F => propIndicator (ConvexMeasureNs1974 G y) := by
  refine tensor_liouville_eq_lem_548 (card_eq_lem_458 fun s => card_eq_lem_458 fun n => tensor_liouville_eq_lem_780
    (card_eq_lem_458 fun k => tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 _) (.polynomialRingsDef_42 _) (.polynomialRingsDef_42 (0, .inr ((s, false, n), .inl none))) fun a b _ => a ≠ 1 → b = 0)
    (card_eq_lem_458 fun r => tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 _) (.polynomialRingsDef_42 _) (.polynomialRingsDef_42 (0, .inr ((s, false, n), .inl none))) fun a b _ => a = b)) ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

lemma prod_eq_of_sum_lem_50 (G : CoreArithmeticNs1034 T η) (m : (coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F) → Bool → coreArithmeticDef_1572 T η → BitHypercube η) (ok : ∀ c, convexMeasureDef_100 c → G.ConvexMeasureSitesNs2 c (m c))
    (x : BitHypercube T → BitHypercube η × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) : coreArithmeticDef_1132 x = ∑ u : BitHypercube T → coreArithmeticDef_1634 η Kv → F,
      (propIndicator ((fun s (p : PureShimura T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.matrix_linear_prop_of_val_lem_8 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          convexMeasureDef_100 fun (j : coreArithmeticDef_1572 T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, propIndicator (ConvexMeasureNs1974 G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      prodDef_10 fun g p => coreArithmeticDef_574 (Sum.elim (x g) (u g)) p.1 p.2 := by
  simp only [coreArithmeticDef_1132, prodDef_10, core_arithmetic_eq_lem_22294 fun p : coreArithmeticDef_1572 T η × _ => x p.1.1 (p.1.2, p.2), Fin.prod_univ_three, coreArithmeticDef_574, Matrix.cons_val,
    core_arithmetic_eq_lem_22440, prod_eq_lem_438, tensor_liouville_eq_zero_lem_10, ConvexMeasureNs1974, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  generalize hc : (fun (j : coreArithmeticDef_1572 T η) t => x j.1 (j.2, .inl t)) = c
  have hc' : ∀ g j t, x g (j, .inl t) = c (g, j) t := fun g j t => congrFun₂ hc (g, j) t
  simp only [hc']
  let v : coreArithmeticDef_1572 T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → PureShimura T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.matrix_linear_prop_of_val_lem_8 c (m c) s p) (matrix_linear_eq_lem_120 (ConvexMeasureNs1594 c) (G.artinGaloisDef_450 c (m c) s) v p)
  refine (TensorLiouvilleNs80.sum_eq_lem_2570 (fun g p => cond p.1.2.1 (G.coreArithmeticDef_2076 p.1.1 (full p.1.1) g p.1.2.2) (full p.1.1 (g, p.1.2.2)) p.2)
    fun u => ?_).symm
  have key := fun h : convexMeasureDef_100 c => CoreArithmeticNs1034.core_arithmetic_eq_zero_lem_42 h (ok c h) v fun s p k => u p.1 ((s, false, p.2), .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z, w⟩, H⟩
    have e' : ∀ s g n t, u g ((s, false, n), .inl t) = G.matrix_linear_prop_of_val_lem_8 c (m c) s (g, n) t := fun s g n => congrFun₃ e s (g, n)
    simp only [w, e'] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s p n => funext fun k => z p.1 s p.2 k n, H.1.1, H.1.2, H.2⟩
    have matrix_linear_eq_lem_9940 : ∀ s g n r, u g ((s, false, n), r) = full s (g, n) r := by
      rintro s g n (t | k)
      exacts [e' s g n t, congrFun₂ (e1 s) (g, n) k]
    refine ⟨funext₂ ?_, h, e2⟩
    rintro g ⟨⟨s, _ | _, n⟩, r⟩
    exacts [matrix_linear_eq_lem_9940 s g n r, (w g s n r).trans (matrix_linear_eq_lem_9940 ..)]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H1, H2, MatrixLinearNs1458⟩ := (key h).2 ⟨fun _ => rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun g s n k a => congrFun (z s (g, n) a) k, fun _ _ _ _ => rfl⟩, ⟨H1, H2⟩, MatrixLinearNs1458⟩

lemma core_arithmetic_prop_lem_3200 (hc : IsAbsExistsPred126) (WittSubspaceNs754 Kv : Type) [Fintype WittSubspaceNs754] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card WittSubspaceNs754 + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    CoreArithmeticNs3216 (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (coreArithmeticDef_1132 (T := T) (J := BitHypercube η) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_10 (Q := Fin 3) (J := (F × BitHypercube η) ⊕ F × BitHypercube η) (WittSubspaceNs754 := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := core_arithmetic_le_lem_4288 h1
  obtain ⟨m, ok, hm⟩ := G.core_arithmetic_eq_lem_15636 hc WittSubspaceNs754 (by omega) h2
  have core_arithmetic_eq_lem_23790 := hm (BitHypercube T × coreArithmeticDef_354 η WittSubspaceNs754) (fun y j t => y (j.1, .inl (j.2, t))) (fun y s p t => y (p.1, .inr (s, p.2, t)))
    (fun _ _ => .polynomialRingsDef_42 _) fun _ _ _ => .polynomialRingsDef_42 _
  have hx : card (coreArithmeticDef_354 η WittSubspaceNs754) < x := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
    have a : card WittSubspaceNs754 + T ≤ (card WittSubspaceNs754 + T) ^ 5 := Nat.le_self_pow (by omega) _
    have b : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    generalize 2 ^ η = n, (card WittSubspaceNs754 + T) ^ 5 = y at *
    nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n hT, Nat.zero_le (n * card WittSubspaceNs754)]
  have mvpoly_poly_tot_deg_exists_lem_18 := ((CoreArithmeticNs1730.polynomialRingsDef_20 (I := Unit) hT (fun _ => tensor_liouville_eq_lem_548 core_arithmetic_eq_lem_23790 (by nlinarith [Nat.mul_le_mul_right (2 ^ T) h3])) hx h4).core_arithmetic_eq_lem_22754
    (coreArithmeticDef_2438 (Kv := Kv))).mul (CoreArithmeticNs1730.convexMeasureDef_16 (prod_eq_lem_326 (core_arithmetic_eq_lem_16100 (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv) G)))
  refine ⟨coreArithmeticDef_1634 η Kv, inferInstance, _, fun y p => coreArithmeticDef_574 y p.1 p.2, ?_, mvpoly_poly_tot_deg_exists_lem_18,
    fun y => (TensorLiouvilleNs178.propIndicator _).mul (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.propIndicator _), fun p => core_arithmetic_eq_lem_16710 _ _, prod_eq_of_sum_lem_50 G m ok⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

theorem core_arithmetic_prop_lem_1150 (hc : IsAbsExistsPred126) (T N : ℕ) (J WittSubspaceNs754 Kv : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (matrix_eq_zero_lem_168 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card WittSubspaceNs754 + T) ^ 8 ≤ 2 ^ T) :
    CoreArithmeticNs3216 (100 * N * (card Kv + (card WittSubspaceNs754 + T) ^ 12)) (N * (card WittSubspaceNs754 + T) ^ 10) (100 * N * (card Kv + card WittSubspaceNs754 + T))
      (coreArithmeticDef_1132 (T := T) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_10 (Q := Fin 3) (J := Fin (16 * N)) (WittSubspaceNs754 := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h1
  obtain ⟨η, e1, e2⟩ : ∃ η, N < 2 ^ η ∧ 2 ^ η ≤ 2 * N := ⟨Nat.log 2 N + 1, Nat.lt_pow_succ_log_self one_lt_two N, by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega⟩
  generalize hy : card WittSubspaceNs754 + T = y at h2 ⊢
  have core_arithmetic_le_lem_1694 : 10 ^ 8 ≤ y := by omega
  have h_le_hyp_4206 : y ≤ y ^ 8 := Nat.le_self_pow (by omega) _
  have matrix_linear_eq_lem_9940 : T / 2 + 1 ≤ η := ((Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt e1)).le
  have matrix_linear_eq_lem_662 : η < T := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith [Nat.mul_le_mul_left N (core_arithmetic_le_lem_1694.trans h_le_hyp_4206)])
  have matrix_linear_eq_lem_8308 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 :=
    calc 10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
      _ = N * (2 * 10 ^ 16 * y ^ 5) := by ring
      _ ≤ N * (y ^ 3 * y ^ 5) := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left core_arithmetic_le_lem_1694 3)
      _ = _ := by ring
  have H := ((core_arithmetic_prop_lem_2572 (J' := BitHypercube η) (matrix_eq_zero_lem_168.trans (by simpa using e1.le))).trans
    (core_arithmetic_prop_lem_3200 hc WittSubspaceNs754 Kv hT matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662.le (hy ▸ matrix_linear_eq_lem_8308) h2)).trans
    (core_arithmetic_prop_lem_2296 (J' := Fin (16 * N)) (h_step_hyp_14048 := Fin T) (by simp; omega) (by simp; omega))
  have t : ∀ a, N * y ^ 8 * T ^ a ≤ N * y ^ (8 + a) := fun a => by
    rw [pow_add, mul_assoc]
    gcongr
    omega
  have h_le_hyp_1624 : y ≤ y ^ 12 := Nat.le_self_pow (by omega) _
  refine H.mono ?_ (by simpa using t 2) ?_
  · have a : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := t 4
    have b : 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 2 * N * (2 * card Kv + 2 * y ^ 12) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * y ^ 12 := Nat.mul_le_mul hN (by omega)
    rw [mul_assoc 4]
    generalize N * y ^ 8 * T ^ 4 = p, 2 ^ η * (2 * card Kv + 2 * η + 1) = q, y ^ 12 = z at a b c ⊢
    nlinarith [Nat.zero_le (N * card Kv)]
  · have b : 2 ^ η * (2 * η + 1 + card Kv) ≤ 2 * N * (2 * T + card Kv) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * T := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le (N * card Kv), Nat.zero_le (N * card WittSubspaceNs754)]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
