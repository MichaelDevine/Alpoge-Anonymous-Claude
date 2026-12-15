module
public import Proofs.CoreArithmetic.CoreArithmeticNs586CoreArithmeticNs1034Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs586CoreArithmeticEqPart3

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

lemma core_arithmetic_eq_lem_4170 : card (coreArithmeticDef_1572 T η) = 2 ^ T * 2 ^ η := by
  simp
lemma card_zmod_eq_lem_34 : card (PureShimura T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp; ring

private lemma combinatorics_graph_eq_lem_4444 {ι B : Type} {f : (ι → F) → F} (h : LinearRecurrenceNs152 f) : LinearRecurrenceNs152 fun y : ι ⊕ B → F => f fun i => y (.inl i) :=
  let ⟨i, φ, e⟩ := h; ⟨.inl i, φ, fun y => e _⟩
private lemma core_arithmetic_eq_lem_16812 {ι B : Type} (b : B) : LinearRecurrenceNs152 fun y : ι ⊕ B → F => y (.inr b) := ⟨.inr b, id, fun _ => rfl⟩
private lemma inj_lt_lem_4 {ι : Type} [Nonempty ι] (a : F) : LinearRecurrenceNs152 fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

namespace CoreArithmeticNs1034
variable (G : CoreArithmeticNs1034 T η) {m : (ι → F) → coreArithmeticDef_1572 T η → BitHypercube η}
lemma core_arithmetic_eq_lem_460 (hm : ∀ i t, LinearRecurrenceNs152 (m · i t)) (s i t) : LinearRecurrenceNs152 fun x => G.IsCoreArithmeticIffPred60 s (m x) i t :=
  (hm i t).map (· + G.poly_tot_deg_mem_of_mvpoly_lem s i.1 t)
lemma core_arithmetic_eq_lem_3808 [Nonempty ι] (hm : ∀ i t, LinearRecurrenceNs152 (m · i t)) (i t) : LinearRecurrenceNs152 fun x => G.mid (m x) i t := by
  simp only [core_arithmetic_eq_lem_7170]
  exact LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => hm i (G.φ t)) fun _ => ⟨Classical.arbitrary ι, fun _ => i.1 t, fun _ => rfl⟩

def IsCoreArithmeticEqPred2 (col : (coreArithmeticDef_1572 T η → BitHypercube T) → coreArithmeticDef_1572 T η → BitHypercube η) (s : Bool) : coreArithmeticDef_1572 T η → BitHypercube η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma core_arithmetic_eq_lem_15636 (hc : IsAbsExistsPred126) (WittSubspaceNs754 : Type) [Fintype WittSubspaceNs754] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F) → Bool → coreArithmeticDef_1572 T η → BitHypercube η, (∀ c, convexMeasureDef_100 c → G.ConvexMeasureSitesNs2 c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → coreArithmeticDef_1572 T η → Bool ⊕ WittSubspaceNs754 → F) (o : (ι → F) → Bool → PureShimura T η → Option (Bool × Fin η) → F),
      (∀ j t, LinearRecurrenceNs152 (c · j t)) → (∀ s p t, LinearRecurrenceNs152 (o · s p t)) →
      TensorLiouvilleNs122 (10 ^ 16 * (2 ^ T * 2 ^ η) * (card WittSubspaceNs754 + T) ^ 5) fun x => propIndicator (o x = G.matrix_linear_prop_of_val_lem_8 (c x) (m (c x)) ∧ convexMeasureDef_100 (c x)) := by
  obtain ⟨col, hpc, hcol⟩ := core_arithmetic_eq_lem_12236 hc (coreArithmeticDef_1572 T η) WittSubspaceNs754 (Fin T) (σ := 2 * T) (η := η)
    (by rw [core_arithmetic_eq_lem_4170, two_mul, pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hη))
    (by omega)
  have h_step_hyp_7150 : ∀ c, convexMeasureDef_100 c → G.ConvexMeasureSitesNs2 c (G.IsCoreArithmeticEqPred2 (col c)) := by
    intro c core_arithmetic_eq_lem_15176
    have h0 : WittSubspaceNs1054 c Prod.fst (col c Prod.fst) :=
      (hcol c _ core_arithmetic_eq_lem_15176).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
    refine ⟨fun s i a => ?_, fun s => ?_⟩ <;> cases s
    · exact (hcol c _ core_arithmetic_eq_lem_15176).1 i a
    · exact (hcol c _ core_arithmetic_eq_lem_15176).1 i a
    · exact h0
    · exact (hcol c _ core_arithmetic_eq_lem_15176).2 _ (G.core_arithmetic_eq_lem_14602 h0)
  refine ⟨fun c => G.IsCoreArithmeticEqPred2 (col c), h_step_hyp_7150, ?_⟩
  intro ι c o polynomial_rings_eq_lem_148 artin_galois_prop_lem_1672
  have : Nonempty ι := let ⟨i, _⟩ := polynomial_rings_eq_lem_148 0 (.inl true); ⟨i⟩
  let f : (ι → F) → Option Bool × coreArithmeticDef_1572 T η × Fin η → F := fun x b =>
    b.1.elim (lead (c x) (G.IsCoreArithmeticIffPred60 true (G.IsCoreArithmeticEqPred2 (col (c x)) true)) b.2.1 b.2.2) fun s => G.IsCoreArithmeticEqPred2 (col (c x)) s b.2.1 b.2.2
  have hc' : ∀ j t, LinearRecurrenceNs152 fun y : ι ⊕ (Option Bool × coreArithmeticDef_1572 T η × Fin η) → F => c (fun i => y (.inl i)) j t :=
    fun j t => combinatorics_graph_eq_lem_4444 (polynomial_rings_eq_lem_148 j t)
  have hm : ∀ s i t, LinearRecurrenceNs152 fun y : ι ⊕ (Option Bool × coreArithmeticDef_1572 T η × Fin η) → F => y (.inr (some s, i, t)) :=
    fun s i t => core_arithmetic_eq_lem_16812 _
  have hsrc : ∀ s j t, LinearRecurrenceNs152 fun y : ι ⊕ (Option Bool × coreArithmeticDef_1572 T η × Fin η) → F =>
      G.core_arithmetic_mem_lem_2 (fun s i t => y (.inr (some s, i, t))) s j t := by
    intro s j t; cases s
    · exact inj_lt_lem_4 _
    · exact G.core_arithmetic_eq_lem_3808 (m := fun (y : ι ⊕ (Option Bool × coreArithmeticDef_1572 T η × Fin η) → F) i t => y (.inr (some false, i, t))) (hm false) j t
  have h_step_hyp_14942 : ∀ s i t, LinearRecurrenceNs152 fun y : ι ⊕ (Option Bool × coreArithmeticDef_1572 T η × Fin η) → F =>
      G.IsCoreArithmeticIffPred60 s (fun i t => y (.inr (some s, i, t))) i t :=
    fun s => G.core_arithmetic_eq_lem_460 (m := fun (y : ι ⊕ (Option Bool × coreArithmeticDef_1572 T η × Fin η) → F) i t => y (.inr (some s, i, t))) (hm s) s
  have H1 := card_eq_lem_458 (ι := (ι ⊕ (Option Bool × coreArithmeticDef_1572 T η × Fin η))) (J := Bool) fun s => hpc (ι ⊕ (Option Bool × coreArithmeticDef_1572 T η × Fin η)) (fun y => c fun i => y (.inl i))
    (fun y => G.core_arithmetic_mem_lem_2 (fun s i t => y (.inr (some s, i, t))) s) (fun y i t => y (.inr (some s, i, t)))
    hc' (hsrc s) (hm s)
  have H2 := core_arithmetic_eq_lem_22788 (ι := (ι ⊕ (Option Bool × coreArithmeticDef_1572 T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2) (b := 10 * (card WittSubspaceNs754 + T))
    (c := fun y => c fun i => y (.inl i)) (convexMeasureDef_462 := fun y => G.IsCoreArithmeticIffPred60 true fun i t => y (.inr (some true, i, t)))
    (w := fun y i t => y (.inr (none, i, t))) hc' (h_step_hyp_14942 true) (fun i t => core_arithmetic_eq_lem_16812 _)
    (by rw [core_arithmetic_eq_lem_4170]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_fin]; omega)
  have MatrixLinearNs1458 := card_eq_lem_458 (ι := (ι ⊕ (Option Bool × coreArithmeticDef_1572 T η × Fin η))) (J := Bool) fun s => core_arithmetic_eq_lem_7608 (ι := (ι ⊕ (Option Bool × coreArithmeticDef_1572 T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2)
    (b := 10 * (card WittSubspaceNs754 + T)) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y => G.artinGaloisDef_450 (c fun i => y (.inl i)) (fun s i t => y (.inr (some s, i, t))) s)
    (val := fun y i => IsCoreArithmeticEqPred1324 (cond s (G.IsCoreArithmeticIffPred60 false (fun i t => y (.inr (some false, i, t))) i) i.2)
      fun t => y (.inr (none, i, t)))
    injDef_120 (out := fun y => o (fun i => y (.inl i)) s) (fun i => hc' i _)
    (fun i => core_arithmetic_eq_lem_24164 (hsrc s i) (hc' i _) (h_step_hyp_14942 s i))
    (fun i r => core_arithmetic_eq_lem_14458 (fun t => by cases s; exacts [inj_lt_lem_4 _, h_step_hyp_14942 false i t]) (fun t => core_arithmetic_eq_lem_16812 _) r)
    (fun p t => combinatorics_graph_eq_lem_4444 (artin_galois_prop_lem_1672 s p t)) (le_of_eq (by rw [core_arithmetic_eq_lem_4170, card_zmod_eq_lem_34]; ring))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool]; omega)
  have H := card_eq_lem_180 (q := fun x => o x = G.matrix_linear_prop_of_val_lem_8 (c x) (G.IsCoreArithmeticEqPred2 (col (c x))) ∧ convexMeasureDef_100 (c x)) (H1.core_arithmetic_eq_lem_264 (H2.core_arithmetic_eq_lem_264 MatrixLinearNs1458)) f ?_
  · refine H.mono ?_ fun _ => rfl
    simp only [Fintype.card_bool, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      ZMod.card]
    have hu : card WittSubspaceNs754 + T + 2 * T + 1 ≤ 4 * (card WittSubspaceNs754 + T) := by omega
    have h5 : (card WittSubspaceNs754 + T + 2 * T + 1) ^ 5 ≤ 4 ^ 5 * (card WittSubspaceNs754 + T) ^ 5 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hu 5
    have h3 : (card WittSubspaceNs754 + T) ^ 3 ≤ (card WittSubspaceNs754 + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : η ≤ (card WittSubspaceNs754 + T) ^ 5 :=
      hη.trans ((by omega : T ≤ card WittSubspaceNs754 + T).trans (Nat.le_self_pow (by norm_num) _))
    rw [mul_pow]
    have polynomial_rings_le_lem_1056 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h5
    have a3 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h3
    have a1 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h1
    generalize 2 ^ T * 2 ^ η = N at polynomial_rings_le_lem_1056 a3 a1 ⊢
    generalize (card WittSubspaceNs754 + T + 2 * T + 1) ^ 5 = Z at polynomial_rings_le_lem_1056 ⊢
    generalize (card WittSubspaceNs754 + T) ^ 5 = X at polynomial_rings_le_lem_1056 a3 a1 ⊢
    generalize (card WittSubspaceNs754 + T) ^ 3 = Y at a3 ⊢
    nlinarith [Nat.zero_le (N * X)]
  intro x b
  constructor
  · rintro ⟨hcs, h_diff_hyp_84, mvpoly_poly_supp_mem_lem_114⟩
    obtain ⟨hw, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_iff_lem_174.1 h_diff_hyp_84
    have e0 : (fun i t => b (some false, i, t)) = col (c x) Prod.fst := hcs false
    have e1 : (fun i t => b (some true, i, t)) = col (c x) (G.mid fun i t => b (some false, i, t)) := hcs true
    have ht : (fun i t => b (some true, i, t)) = G.IsCoreArithmeticEqPred2 (col (c x)) true := by rw [e1, e0]; rfl
    have hmp : ∀ s i t, b (some s, i, t) = G.IsCoreArithmeticEqPred2 (col (c x)) s i t := by
      intro s i t; cases s
      · exact congrFun (congrFun e0 i) t
      · exact congrFun (congrFun ht i) t
    have hw' : (fun i t => b (none, i, t)) = lead (c x) (G.IsCoreArithmeticIffPred60 true (G.IsCoreArithmeticEqPred2 (col (c x)) true)) := by
      rw [← ht]; exact hw
    have hwp : ∀ i t, b (none, i, t) = lead (c x) (G.IsCoreArithmeticIffPred60 true (G.IsCoreArithmeticEqPred2 (col (c x)) true)) i t :=
      fun i t => congrFun (congrFun hw' i) t
    refine ⟨funext fun ⟨o', i, t⟩ => ?_, funext fun s => ?_, core_arithmetic_eq_lem_15176⟩
    · cases o' <;> simp only [f, Option.elim, hmp, hwp]
    · have hs := mvpoly_poly_supp_mem_lem_114 s
      simp only [Sum.elim_inl, Sum.elim_inr, hmp, hwp] at hs
      exact (core_arithmetic_iff_of_inj_lem inj_eq_lem_226 fun i j a a' e => (h_step_hyp_7150 _ core_arithmetic_eq_lem_15176).core_arithmetic_eq_lem_18408 s i j a a' e).1 hs
  · rintro ⟨rfl, ho, core_arithmetic_eq_lem_15176⟩
    refine ⟨fun s => by cases s <;> rfl, core_arithmetic_iff_lem_174.2 ⟨rfl, core_arithmetic_eq_lem_15176⟩, fun s => ?_⟩
    refine (core_arithmetic_iff_of_inj_lem inj_eq_lem_226 fun i j a a' e => (h_step_hyp_7150 _ core_arithmetic_eq_lem_15176).core_arithmetic_eq_lem_18408 s i j a a' e).2 ?_
    change o x s = _
    rw [ho]
    rfl
