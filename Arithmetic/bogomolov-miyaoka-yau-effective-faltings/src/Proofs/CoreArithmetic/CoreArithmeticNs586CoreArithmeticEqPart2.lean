module

public import Proofs.CoreArithmetic.CoreArithmeticNs586CoreArithmeticNs1034
public import Proofs.CoreArithmetic.CoreArithmeticNs586CoreArithmeticEq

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

variable {T η : ℕ} {ι WittSubspaceNs754 Kv : Type}

lemma core_arithmetic_eq_lem_4170 : card (coreArithmeticDef_1572 T η) = 2 ^ T * 2 ^ η := by simp
lemma card_zmod_eq_lem_34 : card (PureShimura T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  ring

namespace CoreArithmeticNs1034
variable (G : CoreArithmeticNs1034 T η) {m : (ι → F) → coreArithmeticDef_1572 T η → BitHypercube η}
lemma core_arithmetic_eq_lem_460 (hm : ∀ i t, LinearRecurrenceNs152 (m · i t)) (s i t) : LinearRecurrenceNs152 fun x => G.IsCoreArithmeticIffPred60 s (m x) i t :=
  (hm i t).map (· + G.poly_tot_deg_mem_of_mvpoly_lem s i.1 t)
lemma core_arithmetic_eq_lem_3808 [Nonempty ι] (hm : ∀ i t, LinearRecurrenceNs152 (m · i t)) (i t) : LinearRecurrenceNs152 fun x => G.mid (m x) i t := by
  simp only [core_arithmetic_eq_lem_7170]
  exact LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => hm i _) fun _ => .const _

def IsCoreArithmeticEqPred2 (col : (coreArithmeticDef_1572 T η → BitHypercube T) → coreArithmeticDef_1572 T η → BitHypercube η) (s : Bool) : coreArithmeticDef_1572 T η → BitHypercube η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma core_arithmetic_eq_lem_15636 (hc : IsAbsExistsPred126) (WittSubspaceNs754 : Type) [Fintype WittSubspaceNs754] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F) → Bool → coreArithmeticDef_1572 T η → BitHypercube η, (∀ c, convexMeasureDef_100 c → G.ConvexMeasureSitesNs2 c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F) (o : (ι → F) → Bool → PureShimura T η → Option (Bool × Fin η) → F),
      (∀ j t, LinearRecurrenceNs152 (c · j t)) → (∀ s p t, LinearRecurrenceNs152 (o · s p t)) →
      TensorLiouvilleNs122 (10 ^ 16 * (2 ^ T * 2 ^ η) * (card WittSubspaceNs754 + T) ^ 5) fun x => propIndicator (o x = G.matrix_linear_prop_of_val_lem_8 (c x) (m (c x)) ∧ convexMeasureDef_100 (c x)) := by
  have matrix_eq_zero_lem_168 : 2 ^ T * 2 ^ η ≤ 2 ^ (2 * T) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨col, h1, h2⟩ := core_arithmetic_eq_lem_12236 hc (coreArithmeticDef_1572 T η) WittSubspaceNs754 (Fin T) (σ := 2 * T) (η := η) (core_arithmetic_eq_lem_4170.trans_le matrix_eq_zero_lem_168) (by omega)
  have ok : ∀ c, convexMeasureDef_100 c → G.ConvexMeasureSitesNs2 c (G.IsCoreArithmeticEqPred2 (col c)) := fun c h => by
    have n0 := (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
    refine ⟨?_, ?_⟩ <;> rintro (_ | _)
    exacts [(h2 c _ h).1, (h2 c _ h).1, n0, (h2 c _ h).2 _ (core_arithmetic_eq_lem_14602 n0)]
  refine ⟨fun c => G.IsCoreArithmeticEqPred2 (col c), ok, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo true (0, 0, 0) none).choose⟩
  let B := Option Bool × coreArithmeticDef_1572 T η × Fin η
  have lb : ∀ b j t, LinearRecurrenceNs152 fun x : ι ⊕ B → F => x (.inr (b, j, t)) := fun _ _ _ => .polynomialRingsDef_42 _
  have h_step_hyp_27024 : ∀ j t, LinearRecurrenceNs152 fun x : ι ⊕ B → F => c (fun i => x (.inl i)) j t := fun j t => (lc j t).core_arithmetic_eq_lem_22754 Sum.inl
  let m : (ι ⊕ B → F) → Bool → coreArithmeticDef_1572 T η → BitHypercube η := fun x s j t => x (.inr (some s, j, t))
  have artin_galois_le_lem_820 : ∀ s j t, LinearRecurrenceNs152 fun x => G.core_arithmetic_mem_lem_2 (m x) s j t := by
    rintro (_ | _) j t
    exacts [.const _, G.core_arithmetic_eq_lem_3808 (lb _) j t]
  have lp : ∀ (s : Bool) (j : coreArithmeticDef_1572 T η) t, LinearRecurrenceNs152 fun x => cond s (G.IsCoreArithmeticIffPred60 false (m x false) j) j.2 t := by
    rintro (_ | _) j t
    exacts [.const _, G.core_arithmetic_eq_lem_460 (lb _) _ j t]
  have hM : 3 * (2 ^ T * 2 ^ η) ≤ 2 ^ (2 * T + 2) := by rw [pow_add]; omega
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780
    (card_eq_lem_458 fun s : Bool => h1 _ _ (fun x => G.core_arithmetic_mem_lem_2 (m x) s) (fun x => m x s) h_step_hyp_27024 (artin_galois_le_lem_820 s) (lb (some s)))
    (core_arithmetic_eq_lem_22788 (b := 10 * (card WittSubspaceNs754 + T)) (convexMeasureDef_462 := fun x => G.IsCoreArithmeticIffPred60 true (m x true)) h_step_hyp_27024 (G.core_arithmetic_eq_lem_460 (lb _) _)
      (lb none) (core_arithmetic_eq_lem_4170.le.trans (by omega)) hM (by simp; omega)))
    (card_eq_lem_458 fun s : Bool => core_arithmetic_eq_lem_7608 (b := 10 * (card WittSubspaceNs754 + T)) (ν := fun x => G.artinGaloisDef_450 (c fun i => x (.inl i)) (m x) s)
      (val := fun x i => IsCoreArithmeticEqPred1324 (cond s (G.IsCoreArithmeticIffPred60 false (m x false) i) i.2) fun t => x (.inr (none, i, t))) injDef_120
      (fun j => h_step_hyp_27024 j (.inl true)) (fun j => core_arithmetic_eq_lem_24164 (artin_galois_le_lem_820 s j) (h_step_hyp_27024 j _) (G.core_arithmetic_eq_lem_460 (lb _) s j))
      (fun j => core_arithmetic_eq_lem_14458 (lp s j) (lb none j)) (fun p t => (lo s p t).core_arithmetic_eq_lem_22754 Sum.inl)
      ((congrArg₂ (· + ·) core_arithmetic_eq_lem_4170 card_zmod_eq_lem_34).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => p.1.elim (lead (c x) (G.IsCoreArithmeticIffPred60 true (G.IsCoreArithmeticEqPred2 (col (c x)) true)) p.2.1 p.2.2)
      fun s => G.IsCoreArithmeticEqPred2 (col (c x)) s p.2.1 p.2.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, core_arithmetic_iff_lem_174]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, matrix_linear_eq_lem_9940⟩
      have e : m (Sum.elim x b) = G.IsCoreArithmeticEqPred2 (col (c x)) := by
        have e0 : m (Sum.elim x b) false = col (c x) Prod.fst := e1 false
        funext s
        cases s
        · exact e0
        · exact (e1 true).trans (congrArg (fun y => col (c x) (G.mid y)) e0)
      rw [e] at e2 matrix_linear_eq_lem_9940
      refine ⟨funext ?_, funext fun s => ?_, h⟩
      · rintro ⟨_ | s, j, t⟩
        exacts [congrFun₂ e2 j t, congrFun₃ e s j t]
      · simpa only [matrix_linear_prop_of_val_lem_8, ← e2] using (core_arithmetic_iff_of_inj_lem inj_eq_lem_226 ((ok _ h).core_arithmetic_eq_lem_18408 s)).1 (matrix_linear_eq_lem_9940 s)
    · rintro ⟨rfl, e, h⟩
      refine ⟨⟨?_, rfl, h⟩, fun s => (core_arithmetic_iff_of_inj_lem inj_eq_lem_226 ((ok _ h).core_arithmetic_eq_lem_18408 s)).2 (congrFun e s)⟩
      rintro (_ | _) <;> rfl
  · simp only [B, Fintype.card_prod (Option Bool), Fintype.card_prod (coreArithmeticDef_1572 T η), core_arithmetic_eq_lem_4170, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option]
    have a1 : (card WittSubspaceNs754 + T + 2 * T + 1) ^ 5 ≤ (4 * (card WittSubspaceNs754 + T)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card WittSubspaceNs754 + T) ^ 3 ≤ (card WittSubspaceNs754 + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card WittSubspaceNs754 + T) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card WittSubspaceNs754 + T) ^ 5 = y, (card WittSubspaceNs754 + T) ^ 3 = z, (card WittSubspaceNs754 + T + 2 * T + 1) ^ 5 = w,
      2 ^ T * 2 ^ η = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]
end CoreArithmeticNs1034

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
