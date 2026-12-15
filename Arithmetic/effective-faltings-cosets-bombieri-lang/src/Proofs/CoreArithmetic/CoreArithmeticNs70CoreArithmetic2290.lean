module

public import Proofs.CoreArithmetic.CoreArithmeticNs70NatDegExists
public import Proofs.CombinatoricsGraph.CoreArithmeticNs70Prime258
public import Proofs.CombinatoricsGraph.PlaquetteModelsSum8

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {J WittSubspaceNs754 Kg : Type} [Fintype J]

def coreArithmeticDef_2290 (d : J → Bool ⊕ WittSubspaceNs754 → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def coreArithmeticDef_1878 (d : J → Bool ⊕ WittSubspaceNs754 → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def IsCoreArithmeticLePred376 (w : ℕ) (d : J → Bool ⊕ WittSubspaceNs754 → F) (z : J × Bool) : WittSubspaceNs754 ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then normDef_18 w (cond z.2 1 0) i else normDef_18 w (primeDef_258 z.1 + 2) i

lemma core_arithmetic_prop_lem_1498 {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ WittSubspaceNs754 → F} {π : J → J} (h : MatrixLinearNs92 d π) :
    CoreArithmeticNs1920 (IsCoreArithmeticLePred376 w d) (coreArithmeticDef_1878 d) (coreArithmeticDef_2290 d π) := by
  have IsIdealIffPred14 : ∀ a b, a < card J + 2 → b < card J + 2 → ((fun i => normDef_18 w a i) = (fun i => normDef_18 w b i) ↔ a = b) :=
    fun a b ha hb => ⟨fun e => by rw [← abs_le_lem_134 (ha.trans_le hw), show normDef_18 w a = normDef_18 w b from e, abs_le_lem_134 (hb.trans_le hw)],
      fun e => by rw [e]⟩
  have small : ∀ b : Bool, cond b 1 0 < 2 := by decide
  rintro ⟨i, a⟩ ⟨j, b⟩
  have := combinatorics_graph_lt_lem_472 i; have := combinatorics_graph_lt_lem_472 j; have := small a; have := small b
  simp only [IsCoreArithmeticLePred376, coreArithmeticDef_1878, coreArithmeticDef_2290, Sum.elim_eq_iff]
  by_cases hi : d i (.inl true) = 1 <;> by_cases hj : d j (.inl true) = 1 <;>
    simp only [hi, hj, ite_true, ite_false, Prod.mk.injEq] <;> rw [IsIdealIffPred14 _ _ (by omega) (by omega)]
  · obtain ⟨r, m⟩ := (h i).2.2 hi
    have m := m j
    simp only [IsCoreArithmeticEqPred4, hi, hj, true_and, ← funext_iff] at m
    rw [m]
    refine ⟨fun ⟨⟨e, c⟩, r'⟩ => ⟨e.resolve_left fun q => r' (by rw [q]), ?_⟩, fun ⟨e, c⟩ => ?_⟩
    · revert c; cases a <;> cases b <;> simp
    · exact ⟨⟨.inr e, by rw [c]⟩, e ▸ r⟩
  · exact iff_of_false (fun e => by omega) fun e => hj (((h i).2.2 hi).2 j |>.2 (.inr e.1)).2.1
  · exact iff_of_false (fun e => by omega) fun e => hi (e.1 ▸ hj)
  · rw [add_left_inj, inj_lt_lem_36.eq_iff]
    refine ⟨fun ⟨⟨_, e⟩, c⟩ => ⟨e.symm, ?_⟩, fun ⟨e, c⟩ => ⟨⟨by rw [e], e.symm⟩, ?_⟩⟩
    · revert c; cases a <;> cases b <;> simp
    · subst c; cases a <;> simp

omit [Fintype J] in
lemma core_arithmetic_eq_lem_13456 {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, matrixDef_726 (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    CoreArithmeticNs1920 (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := fun x y => by
  have := ZMod.val_lt (p x 0); have := ZMod.val_lt (p y 0)
  beta_reduce
  rw [← h, ← hp, ← hp, core_arithmetic_eq_lem_25116, core_arithmetic_eq_lem_25116, ← inj_eq_lem_192.eq_iff, Ne, ← (ZMod.val_injective 2).eq_iff]
  omega

omit [Fintype J] in
lemma core_arithmetic_le_of_inj_lem_6 {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have fst : ∀ j, ¬ (σ (j, false)).2 = true → ((σ (j, false)).1, false) = σ (j, false) := fun j h =>
    Prod.ext rfl (Bool.eq_false_iff.2 h).symm
  have a := card_sdiff_add_card_eq_card (show A ⊆ C from fun j h => (hA j h).1)
  have b := card_filter_add_card_filter_not (s := A) fun j => (σ (j, false)).2 = true
  have c : #{j ∈ A | (σ (j, false)).2 = true} ≤ 1 := card_le_one.2 fun i hi j hj =>
    h1 i (hA i (mem_filter.1 hi).1).1 j (hA j (mem_filter.1 hj).1).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have d : #{j ∈ A | ¬ (σ (j, false)).2 = true} ≤ #(C \ A) := by
    refine card_le_card_of_injOn (fun j => (σ (j, false)).1) (fun j hj => ?_) fun i hi j hj e => ?_
    · obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := mem_filter.1 hj
      refine mem_sdiff.2 ⟨hC j (hA j mvpolyPolyDef_950).1, fun h => ?_⟩
      have := (hA _ h).2
      rw [fst j core_arithmetic_eq_lem_9840, hs, (hA j mvpolyPolyDef_950).2] at this
      simp at this
    · refine congrArg Prod.fst (hσ ?_ : (i, false) = (j, false))
      rw [← fst i (mem_filter.1 hi).2, ← fst j (mem_filter.1 hj).2, show (σ (i, false)).1 = _ from e]
  omega

variable [Fintype WittSubspaceNs754] [Fintype Kg]

def sum_eq_lem_20 (c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype WittSubspaceNs754] in
lemma core_arithmetic_iff_lem_446 (c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F) (i j : J) : matrixDef_726 (sum_eq_lem_20 c i) = matrixDef_726 (sum_eq_lem_20 c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [inj_eq_lem_192.eq_iff, funext_iff, (Fintype.equivFin _).surjective.forall]
  simp [sum_eq_lem_20]

def injDef_82 (z : J × Bool) : ℕ := cond z.2 (card J) 0 + primeDef_258 z.1
lemma inj_eq_lem_408 : (injDef_82 : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have := combinatorics_graph_lt_lem_472 i; have := combinatorics_graph_lt_lem_472 j
  cases a <;> cases b <;> simp only [injDef_82, cond] at h
  exacts [by rw [inj_lt_lem_36 (show primeDef_258 i = primeDef_258 j by omega)], by omega, by omega, by rw [inj_lt_lem_36 (show primeDef_258 i = primeDef_258 j by omega)]]
lemma core_arithmetic_lt_lem_358 (z : J × Bool) : injDef_82 z < 2 * card J := by
  have := combinatorics_graph_lt_lem_472 z.1
  unfold injDef_82
  cases z.2 <;> simp only [cond] <;> omega

lemma exp_eventually_lem_18 {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have := Nat.two_pow_pos σ
  rw [pow_add]; omega

lemma core_arithmetic_prop_lem_3182 {σ : ℕ} (matrix_eq_zero_lem_168 : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, nat_deg_exists_lem_2 (fun z => matrixDef_726 (sum_eq_lem_20 c z.1) * 2 ^ (σ + 2) + injDef_82 z) x / 2 =
      nat_deg_exists_lem_2 (fun z => matrixDef_726 (sum_eq_lem_20 c z.1) * 2 ^ (σ + 2) + injDef_82 z) y / 2 ∧
      nat_deg_exists_lem_2 (fun z => matrixDef_726 (sum_eq_lem_20 c z.1) * 2 ^ (σ + 2) + injDef_82 z) x % 2 ≠
      nat_deg_exists_lem_2 (fun z => matrixDef_726 (sum_eq_lem_20 c z.1) * 2 ^ (σ + 2) + injDef_82 z) y % 2 ↔ y = ν c x) :
    CoreArithmeticNs170 (fun x : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J → F => MatrixLinearNs92 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card WittSubspaceNs754 + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      fourCycleEndpoints (coreArithmeticDef_2290 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, tensor_liouville_eq_lem_76, fun x _ => by simp [funext_iff]⟩
  let ι := (J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2))
  let c := fun (x : ι → F) i => x (.inl (.inl i))
  let d := fun (x : ι → F) j k => x (.inl (.inl (j, .inl k)))
  let u := fun (x : ι → F) z k => x (.inr (z, k))
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by simpa [mul_comm] using (exp_eventually_lem_18 matrix_eq_zero_lem_168).1
  have hd : ∀ z : J × Bool, injDef_82 z < 2 ^ (σ + 2) := fun z => (core_arithmetic_lt_lem_358 z).trans (exp_eventually_lem_18 matrix_eq_zero_lem_168).1
  have f1 : IsTensorLiouvilleEqPred58 _ fun x => propIndicator (∀ z, u x z (.inl false) = coreArithmeticDef_1878 (d x) z) := card_eq_lem_458 fun z =>
    tensor_liouville_eq_lem_718 (g := (d · z.1 (.inl true))) (k := (d · z.1 (.inl false))) (.polynomialRingsDef_42 _) (.polynomialRingsDef_42 _) (.polynomialRingsDef_42 _)
      fun o a r => o = if a = 1 then r else cond z.2 1 0
  have f2 := core_arithmetic_eq_of_inj_lem_80 hX inj_eq_lem_408 hd (k := fun x z => sum_eq_lem_20 (c x) z.1) (p := fun x z i => u x z (.inr i))
    (fun _ _ => .polynomialRingsDef_42 _) fun _ _ => .polynomialRingsDef_42 _
  have linear_recurrence_eq_lem_228 := combinatorics_graph_eq_lem_752 hX (T := fun x => IsCoreArithmeticLePred376 (σ + 2) (d x)) (S := fun x z (i : Fin (σ + 1)) => u x z (.inr i.succ))
    (r := fun x z => u x z (.inl false)) (r' := fun x z => u x z (.inr 0)) (o := fun x z => u x z (.inl true))
    (by
      rintro z (k | i)
      exacts [.polynomialRingsDef_42 _, LinearRecurrenceNs152.map (Φ := (d · z.1 (.inl true))) (.polynomialRingsDef_42 _) fun a => if a = 1 then _ else _])
    (fun _ _ => .polynomialRingsDef_42 _) (fun _ => .polynomialRingsDef_42 _) (fun _ => .polynomialRingsDef_42 _) (fun _ => .polynomialRingsDef_42 _)
    (fun x => coreArithmeticDef_2290 (d x) (π (c x))) fun x => ν (c x)
  have linear_recurrence_eq_lem_836 : IsTensorLiouvilleEqPred58 _ fun x : ι → F => propIndicator (∀ j, x (.inl (.inr j)) = u x (j, false) (.inl true) + d x j (.inl false)) :=
    card_eq_lem_458 fun j => tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 _) (.polynomialRingsDef_42 _) (.polynomialRingsDef_42 _) fun o a r => o = a + r
  refine (CoreArithmeticNs170.elim ((CoreArithmeticNs170.convexMeasureDef_16 (tensor_liouville_eq_lem_780 f1 f2) fun _ _ => .rfl).core_arithmetic_eq_lem_264 ((linear_recurrence_eq_lem_228.mono le_rfl (fun x h => ⟨?_, ?_⟩)
    fun _ _ => .rfl).core_arithmetic_eq_lem_264 (CoreArithmeticNs170.convexMeasureDef_16 linear_recurrence_eq_lem_836 fun _ _ => .rfl)))
    (fun x t => t.2.elim (fun b => cond b (fourCycleEndpoints (coreArithmeticDef_2290 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (ν fun i => x (.inl i)) t.1) (coreArithmeticDef_1878 (fun j k => x (.inl (j, .inl k))) t.1))
      (normDef_18 (σ + 2) (nat_deg_exists_lem_2 (fun z => matrixDef_726 (sum_eq_lem_20 (fun i => x (.inl i)) z.1) * 2 ^ (σ + 2) + injDef_82 z) t.1)))
    fun x b h => ?_).mono ?_ (fun _ h => h) fun _ _ => .rfl
  · rw [funext h.2.1]; exact core_arithmetic_prop_lem_1498 (exp_eventually_lem_18 matrix_eq_zero_lem_168).2 h.1
  · exact core_arithmetic_eq_lem_13456 h.2.2 (hν _)
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
    generalize card J = n, card WittSubspaceNs754 = k, card Kg = g
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : 3000 * (n * 2) * (2 + g + 2 * (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        3000 * (n * 2) * (7 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a2 : 20000 * (n * 2) * (k + (σ + 2) + (σ + 1) + (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        20000 * (n * 2) * (6 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a3 : n * (σ + 1) ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero β))
    rw [← hβ]
    nlinarith [Nat.zero_le (n * σ)]
  simp only [c, d, u, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨funext ?_, funext fun j => by rw [h4, h3]⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨z, (_ | _) | i⟩
    exacts [h1 z, h3 z, congrFun (core_arithmetic_eq_lem_9354 (h2 z)) i]
  · subst h1
    exact ⟨⟨fun _ => rfl, fun z => abs_le_lem_134 ((core_arithmetic_le_lem_4280 _ z).trans_lt hX)⟩, fun _ => rfl, congrFun h2⟩

lemma convex_measure_prop_lem {σ : ℕ} (matrix_eq_zero_lem_168 : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F) → J → F,
    CoreArithmeticNs2252 (10 ^ 8 * card J * (card WittSubspaceNs754 + card Kg + σ + 1) ^ 3) t ∧ ∀ c, convexMeasureDef_100 (fun j k => c (j, .inl k)) →
      (∀ i j, IsCoreArithmeticEqPred4 (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨0, tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => by simp [funext_iff], fun c _ => ⟨fun i => isEmptyElim i, by simp⟩⟩
  choose π hπ using fun c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F => core_arithmetic_eq_lem_90 fun j k => c (j, .inl k)
  choose ν val_fld_3136 h_eq_hyp_9326 h_le_hyp_15272 using fun c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F => core_arithmetic_iff_of_inj_lem_6 (fun j => matrixDef_726 (sum_eq_lem_20 c j)) inj_eq_lem_408
    (W := 2 ^ (σ + 2)) (fun z => (core_arithmetic_lt_lem_358 z).trans (exp_eventually_lem_18 matrix_eq_zero_lem_168).1) fun i j => by
      have := combinatorics_graph_lt_lem_472 i
      simp only [injDef_82, cond]; omega
  have matrix_det_le_of_prod_lem_2 : IsTensorLiouvilleEqPred58 _ fun c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F => propIndicator (convexMeasureDef_100 fun j k => c (j, .inl k)) :=
    tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_614 (combinatorics_graph_prop_lem_60 (Kv := Empty) le_rfl matrix_eq_zero_lem_168 le_rfl) fun p => (p.1, p.2.map id Empty.elim)) fun c => by
      simp [CoreArithmeticInjNs2]
  have core_arithmetic_eq_lem_23790 := CoreArithmeticNs170.matrix_linear_eq_lem_60 (g := fun c j => fourCycleEndpoints (coreArithmeticDef_2290 (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) +
    c (j, .inl (.inl false))) matrix_det_le_of_prod_lem_2 ((core_arithmetic_prop_lem_3182 matrix_eq_zero_lem_168 π ν val_fld_3136).mono le_rfl (fun _ h => hπ _ h) fun _ _ => .rfl)
  refine ⟨_, core_arithmetic_eq_lem_13576 core_arithmetic_eq_lem_23790 ?_, fun c hc => ?_⟩
  · have := Fintype.card_pos (α := J)
    simp only [Fintype.card_empty]
    generalize card J = n, card WittSubspaceNs754 = k, card Kg = g at *
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : n * (k + 0 + 2 * σ + 4) * (σ + 1) ^ 2 ≤ n * (4 * β) * β ^ 2 := by gcongr <;> omega
    have a2 : n * 1 ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [← hβ]
    nlinarith
  have m1 := core_arithmetic_prop_lem_1498 (exp_eventually_lem_18 matrix_eq_zero_lem_168).2 (hπ c hc)
  have log_sum_prod_exists_lem := core_arithmetic_eq_lem_13456 (w := σ + 1) (fun z => abs_le_lem_134 ((core_arithmetic_le_lem_4280 _ z).trans_lt
    (by simpa [mul_comm] using (exp_eventually_lem_18 matrix_eq_zero_lem_168).1))) (val_fld_3136 c)
  have fl := combinatorics_graph_eq_lem_5464 m1.core_arithmetic_eq_lem_6448 m1.matrix_linear_ne_zero_of_matrix_lem_2 log_sum_prod_exists_lem.core_arithmetic_eq_lem_6448 log_sum_prod_exists_lem.matrix_linear_ne_zero_of_matrix_lem_2
  simp only [ite_eq_left hc]
  refine ⟨fun i j m => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨r, e⟩ := (hπ c hc i).2.2 m.1
    rcases (e j).1 m with rfl | rfl
    · rfl
    have := (fl (i, false)).1
    rw [coreArithmeticDef_2290, ite_eq_left m.1] at this
    have two : ∀ s a b : F, a ≠ b → s + a = s + 1 + b := by decide
    exact this ▸ two _ _ _ r
  · refine core_arithmetic_le_of_inj_lem_6 (v := v - ρ) (Function.Involutive.injective log_sum_prod_exists_lem.core_arithmetic_eq_lem_6448) (fun z => (fl z).2) (fun j h => ?_)
      (fun i a j b => ?_) fun j h => ?_ <;> simp only [mem_filter, mem_univ, true_and] at *
    · have := (core_arithmetic_iff_lem_446 c _ _).1 (h_eq_hyp_9326 c (j, false))
      simpa only [this.1, this.2] using h
    · refine h_le_hyp_15272 c i j ((core_arithmetic_iff_lem_446 c _ _).2 ⟨?_, fun t => (a.2.2 t).trans (b.2.2 t).symm⟩)
      rintro (_ | _)
      exacts [a.2.1.trans b.2.1.symm, a.1.trans b.1.symm]
    · exact ⟨h.1, by rw [← h.2, h.1.2.1, add_sub_cancel_right]⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
