module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs70NatDegExists
public import Proofs.CombinatoricsGraph.CoreArithmeticNs70Prime258Part2
public import Proofs.CoreArithmetic.PlaquetteModelsSum8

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
  obtain ⟨absMeasurableDef, htv⟩ : ∃ absMeasurableDef : J × Bool → ℕ,
      ∀ z, absMeasurableDef z = if d z.1 (.inl true) = 1 then cond z.2 1 0 else primeDef_258 z.1 + 2 := ⟨_, fun _ => rfl⟩
  have hlt : ∀ z, absMeasurableDef z < 2 ^ w := by
    intro z
    have := combinatorics_graph_lt_lem_472 z.1
    rw [htv]
    split_ifs
    · cases z.2 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    · omega
  have hdt : ∀ z, IsCoreArithmeticLePred376 w d z = Sum.elim (fun k => d z.1 (.inr k)) (normDef_18 w (absMeasurableDef z)) := by
    intro z
    funext u
    rcases u with k | i
    · rfl
    · simp only [IsCoreArithmeticLePred376, htv, Sum.elim_inr]
      split_ifs <;> rfl
  have h_step_hyp_2698 : ∀ x y, IsCoreArithmeticLePred376 w d x = IsCoreArithmeticLePred376 w d y ↔ (∀ k, d x.1 (.inr k) = d y.1 (.inr k)) ∧ absMeasurableDef x = absMeasurableDef y := by
    intro x y
    rw [hdt, hdt]
    constructor
    · intro e
      refine ⟨fun k => congrFun e (.inl k), ?_⟩
      rw [← abs_le_lem_134 (hlt x), ← abs_le_lem_134 (hlt y)]
      exact congrArg matrixDef_726 (funext fun i => congrFun e (.inr i))
    · rintro ⟨h1, h2⟩
      rw [h2]
      funext u
      rcases u with k | i
      · exact h1 k
      · rfl
  unfold CoreArithmeticNs1920
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [h_step_hyp_2698, htv, htv]
  obtain ⟨-, -, hact⟩ := h i
  by_cases polynomial_rings_eq_lem_3548 : d i (.inl true) = 1 <;> by_cases derivMvpolyPolyDef_2 : d j (.inl true) = 1 <;>
    simp only [coreArithmeticDef_1878, coreArithmeticDef_2290, polynomial_rings_eq_lem_3548, derivMvpolyPolyDef_2, ↓reduceIte]
  · obtain ⟨hr, hm⟩ := hact polynomial_rings_eq_lem_3548
    have hc : cond a 1 0 = cond b 1 0 ↔ a = b := by cases a <;> cases b <;> decide
    rw [hc, Prod.mk.injEq]
    have h_le_hyp_3750 := hm j
    simp only [IsCoreArithmeticEqPred4, polynomial_rings_eq_lem_3548, derivMvpolyPolyDef_2, true_and] at h_le_hyp_3750
    constructor
    · rintro ⟨⟨ht, rfl⟩, coeff_ne_zero_of_val_lem⟩
      rcases h_le_hyp_3750.1 ht with rfl | rfl
      · exact absurd rfl coeff_ne_zero_of_val_lem
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨h_le_hyp_3750.2 (Or.inr rfl), rfl⟩, hr⟩
  · have hpi : d (π i) (.inl true) = 1 := (((hact polynomial_rings_eq_lem_3548).2 (π i)).2 (Or.inr rfl)).2.1
    constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases a <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at derivMvpolyPolyDef_2
      exact absurd hpi derivMvpolyPolyDef_2
  · constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases b <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at derivMvpolyPolyDef_2
      exact absurd derivMvpolyPolyDef_2 polynomial_rings_eq_lem_3548
  · constructor
    · rintro ⟨⟨-, hix⟩, hr⟩
      obtain rfl := inj_lt_lem_36 (by omega : primeDef_258 i = primeDef_258 j)
      refine Prod.ext rfl ?_
      cases a <;> cases b <;> simp_all
    · intro e
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨⟨fun _ => rfl, rfl⟩, ?_⟩
      cases a <;> decide

omit [Fintype J] in
lemma core_arithmetic_eq_lem_13456 {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, matrixDef_726 (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    CoreArithmeticNs1920 (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := by
  unfold CoreArithmeticNs1920
  intro x y
  show (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ∧ p x 0 ≠ p y 0 ↔ y = σ x
  have e1 : (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ↔
      matrixDef_726 (fun i : Fin w => p x i.succ) = matrixDef_726 (fun i => p y i.succ) := inj_eq_lem_192.eq_iff.symm
  have e2 : p x 0 ≠ p y 0 ↔ (p x 0).val ≠ (p y 0).val := (ZMod.val_injective 2).ne_iff.symm
  have hx := core_arithmetic_eq_lem_25116 (p x)
  have hy := core_arithmetic_eq_lem_25116 (p y)
  rw [hp] at hx hy
  have matrixDef_332 := ZMod.val_lt (p x 0)
  have ay := ZMod.val_lt (p y 0)
  rw [e1, e2, ← h x y]
  omega

omit [Fintype J] in
lemma core_arithmetic_le_of_inj_lem_6 {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have coeff_ne_zero_of_val_lem : ∀ a : F, a + 1 ≠ a := by decide
  have hsub : A ⊆ C := fun j hj => (hA j hj).1
  have ht : #(A.filter fun j => (σ (j, false)).2 = true) ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    exact h1 i (hA i hi.1).1 j (hA j hj.1).1 hi.2 hj.2
  have hf : #(A.filter fun j => ¬ (σ (j, false)).2 = true) ≤ #(C \ A) := by
    refine Finset.card_le_card_of_injOn (fun j => (σ (j, false)).1) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter] at hj
      have e : σ (j, false) = ((σ (j, false)).1, false) := Prod.ext rfl (Bool.eq_false_iff.2 hj.2)
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hC j (hA j hj.1).1, fun hm => coeff_ne_zero_of_val_lem v ?_⟩)
      have := hs (j, false)
      rw [e, (hA _ hm).2, (hA j hj.1).2] at this
      exact this.symm
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
      have e : σ (i, false) = σ (j, false) :=
        Prod.ext hij ((Bool.eq_false_iff.2 hi.2).trans (Bool.eq_false_iff.2 hj.2).symm)
      exact (Prod.mk.inj (hσ e)).1
  have e1 := Finset.card_sdiff_add_card_eq_card hsub
  have e2 := Finset.card_filter_add_card_filter_not (s := A) (fun j => (σ (j, false)).2 = true)
  omega

variable [Fintype WittSubspaceNs754] [Fintype Kg]

def sum_eq_lem_20 (c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype WittSubspaceNs754] in
lemma core_arithmetic_iff_lem_446 (c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F) (i j : J) : matrixDef_726 (sum_eq_lem_20 c i) = matrixDef_726 (sum_eq_lem_20 c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [inj_eq_lem_192.eq_iff]
  constructor
  · intro h
    refine ⟨fun b => ?_, fun t => ?_⟩
    · simpa [sum_eq_lem_20] using congrFun h (Fintype.equivFin _ (.inl b))
    · simpa [sum_eq_lem_20] using congrFun h (Fintype.equivFin _ (.inr t))
  · rintro ⟨h1, h2⟩
    funext u
    obtain ⟨v, rfl⟩ := (Fintype.equivFin (Bool ⊕ Kg)).surjective u
    rcases v with b | t <;> simp [sum_eq_lem_20, h1, h2]

def injDef_82 (z : J × Bool) : ℕ := cond z.2 (card J) 0 + primeDef_258 z.1
lemma inj_eq_lem_408 : (injDef_82 : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := combinatorics_graph_lt_lem_472 i
  have hj := combinatorics_graph_lt_lem_472 j
  cases a <;> cases b <;> simp only [injDef_82, Bool.cond_true, Bool.cond_false] at h
  · rw [inj_lt_lem_36 (by omega : primeDef_258 i = primeDef_258 j)]
  · omega
  · omega
  · rw [inj_lt_lem_36 (by omega : primeDef_258 i = primeDef_258 j)]
lemma core_arithmetic_lt_lem_358 (z : J × Bool) : injDef_82 z < 2 * card J := by
  have := combinatorics_graph_lt_lem_472 z.1
  cases h : z.2 <;> simp [injDef_82, h] <;> omega

lemma exp_eventually_lem_18 {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have h1 := Nat.one_le_two_pow (n := σ)
  rw [pow_add]
  generalize 2 ^ σ = m at *
  norm_num
  omega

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
  have hr := exp_eventually_lem_18 matrix_eq_zero_lem_168
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]; exact hr.1
  have hdl : ∀ y : J × Bool, injDef_82 y < 2 ^ (σ + 2) := fun y => (core_arithmetic_lt_lem_358 y).trans hr.1
  have h1 := card_eq_lem_458 (ι := (J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (y : J × Bool) (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false)) =
      coreArithmeticDef_1878 (fun j k => z (.inl (.inl (j, .inl k)))) y) fun y =>
    tensor_liouville_eq_lem_718 (f := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false))) (g := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl true)))))
      (k := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a g k => a = if g = 1 then k else cond y.2 1 0
  have h2 := core_arithmetic_eq_of_inj_lem_80 (ι := (J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (h := card (Bool ⊕ Kg)) hX inj_eq_lem_408 hdl (k := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => sum_eq_lem_20 (fun i => z (.inl (.inl i))) y.1)
    (p := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y t => z (.inr (y, .inr t))) (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ _ => ⟨_, id, fun _ => rfl⟩)
  have h3 := combinatorics_graph_eq_lem_752 (ι := (J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (WittSubspaceNs754 := WittSubspaceNs754 ⊕ Fin (σ + 2)) (coreArithmeticDef_2592 := Fin (σ + 1)) hX
    (T := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => IsCoreArithmeticLePred376 (σ + 2) (fun j k => z (.inl (.inl (j, .inl k)))) y)
    (S := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y i => z (.inr (y, .inr i.succ))) (r := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl false)))
    (r' := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inr 0))) (o := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl true)))
    (fun y k => by
      rcases k with k | i
      · exact ⟨_, id, fun _ => rfl⟩
      · exact ⟨_, fun a => if a = 1 then normDef_18 (σ + 2) (cond y.2 1 0) i else normDef_18 (σ + 2) (primeDef_258 y.1 + 2) i,
          fun _ => rfl⟩)
    (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => coreArithmeticDef_2290 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => ν fun i => z (.inl (.inl i)))
  have h4 := card_eq_lem_458 (ι := (J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (j : J) (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j)) = z (.inr ((j, false), .inl true)) +
      z (.inl (.inl (j, .inl (.inl false))))) fun j =>
    tensor_liouville_eq_lem_718 (f := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j))) (g := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr ((j, false), .inl true)))
      (k := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (j, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b c => a = b + c
  have CoreArithmeticNs1206 := CoreArithmeticNs170.convexMeasureDef_16 (P := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => MatrixLinearNs92 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (tensor_liouville_eq_lem_780 h1 h2) fun _ _ => Iff.rfl
  have MatrixLinearNs2338 := h3.mono le_rfl (P' := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => MatrixLinearNs92 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = coreArithmeticDef_1878 (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, matrixDef_726 (fun t => z (.inr (y, .inr t))) = nat_deg_exists_lem_2 (fun y => matrixDef_726 (sum_eq_lem_20 (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + injDef_82 y) y))
    (fun z hz => by
      refine ⟨?_, core_arithmetic_eq_lem_13456 (fun y => hz.2.2 y) (hν _)⟩
      have e : (fun y => z (.inr (y, .inl false))) = coreArithmeticDef_1878 (fun j k => z (.inl (.inl (j, .inl k)))) := funext hz.2.1
      simp only [e]
      exact core_arithmetic_prop_lem_1498 hr.2 hz.1) fun _ _ => Iff.rfl
  have MatrixLinearNs224 := CoreArithmeticNs170.convexMeasureDef_16 (P := fun (z : ((J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => (MatrixLinearNs92 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = coreArithmeticDef_1878 (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, matrixDef_726 (fun t => z (.inr (y, .inr t))) = nat_deg_exists_lem_2 (fun y => matrixDef_726 (sum_eq_lem_20 (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + injDef_82 y) y)) ∧
      ∀ y, z (.inr (y, .inl true)) = fourCycleEndpoints (coreArithmeticDef_2290 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
        (ν fun i => z (.inl (.inl i))) y) h4 fun _ _ => Iff.rfl
  have A := CoreArithmeticNs170.core_arithmetic_eq_lem_264 CoreArithmeticNs1206 (CoreArithmeticNs170.core_arithmetic_eq_lem_264 MatrixLinearNs2338 MatrixLinearNs224)
  have E := CoreArithmeticNs170.elim (P := fun x : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J → F => MatrixLinearNs92 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
    (B := (J × Bool) × (Bool ⊕ Fin (σ + 2))) (q := fun x : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J → F => (fun j => x (.inr j)) = fun j =>
      fourCycleEndpoints (coreArithmeticDef_2290 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false)))) A
    (fun (x : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) ⊕ J → F) (u : (J × Bool) × (Bool ⊕ Fin (σ + 2))) => Sum.elim (fun b => cond b (fourCycleEndpoints (coreArithmeticDef_2290 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
        (ν fun i => x (.inl i)) u.1) (coreArithmeticDef_1878 (fun j k => x (.inl (j, .inl k))) u.1))
      (fun t => normDef_18 (σ + 2) (nat_deg_exists_lem_2 (fun y => matrixDef_726 (sum_eq_lem_20 (fun i => x (.inl i)) y.1) * 2 ^ (σ + 2) + injDef_82 y) u.1) t) u.2)
    (by
      intro x b hx
      constructor
      · rintro ⟨⟨e1, e2⟩, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩
        refine ⟨funext fun log_eventually_fld => ?_, funext fun j => ?_⟩
        · obtain ⟨y, (_ | _) | t⟩ := log_eventually_fld
          · exact e1 y
          · exact matrix_linear_eq_lem_9940 y
          · exact congrFun (core_arithmetic_eq_lem_9354 (e2 y)) t
        · exact (matrix_linear_eq_lem_662 j).trans (congrArg (· + x (.inl (j, .inl (.inl false)))) (matrix_linear_eq_lem_9940 (j, false)))
      · rintro ⟨rfl, hq⟩
        exact ⟨⟨fun y => rfl, fun y => abs_le_lem_134 ((core_arithmetic_le_lem_4280 _ _).trans_lt hX)⟩, fun y => rfl,
          fun j => congrFun hq j⟩)
  refine E.mono ?_ (fun _ h => h) fun _ _ => Iff.rfl
  have key : ∀ a g s : ℕ, 2 * (s + 4) + 3 + 6000 * (g + 2 * s + 7) * (s + 4) ^ 2 +
      40000 * (a + 3 * s + 6) * (s + 4) ^ 2 ≤ 5 * 10 ^ 6 * (a + g + s + 1) ^ 3 := by
    intro a g s
    have hb : 1 ≤ a + g + s + 1 := by omega
    have h4 : s + 4 ≤ 4 * (a + g + s + 1) := by omega
    have h7 : g + 2 * s + 7 ≤ 7 * (a + g + s + 1) := by omega
    have core_arithmetic_eq_lem_23628 : a + 3 * s + 6 ≤ 6 * (a + g + s + 1) := by omega
    generalize a + g + s + 1 = β at *
    have hq : (s + 4) ^ 2 ≤ 16 * β ^ 2 := by nlinarith
    have h_eq_hyp_5750 := Nat.mul_le_mul h7 hq
    have core_arithmetic_eq_lem_18972 := Nat.mul_le_mul core_arithmetic_eq_lem_23628 hq
    have hb2 : β ≤ β ^ 3 := by nlinarith
    nlinarith
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card J) (key (card WittSubspaceNs754) (card Kg) σ)
  nlinarith

lemma convex_measure_prop_lem {σ : ℕ} (matrix_eq_zero_lem_168 : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F) → J → F,
    CoreArithmeticNs2252 (10 ^ 8 * card J * (card WittSubspaceNs754 + card Kg + σ + 1) ^ 3) t ∧ ∀ c, convexMeasureDef_100 (fun j k => c (j, .inl k)) →
      (∀ i j, IsCoreArithmeticEqPred4 (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases Nat.eq_zero_or_pos (card J) with h0 | hpos
  · have : IsEmpty J := Fintype.card_eq_zero_iff.1 h0
    refine ⟨fun _ _ => 0, ?_, fun c _ => ⟨fun i => isEmptyElim i, fun γ ρ v => by simp⟩⟩
    unfold CoreArithmeticNs2252
    refine prod_eq_of_sum_lem_30.2 ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, by simp, by simp,
      fun x => ?_⟩
    simp [propIndicator, funext_iff]
  have hr := exp_eventually_lem_18 matrix_eq_zero_lem_168
  choose π hπ using fun c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F => core_arithmetic_eq_lem_90 (fun j k => c (j, .inl k))
  have hdl : ∀ y : J × Bool, injDef_82 y < 2 ^ (σ + 2) := fun y => (core_arithmetic_lt_lem_358 y).trans hr.1
  have hb : ∀ i j : J, injDef_82 (i, false) < injDef_82 (j, true) := by
    intro i j
    have := combinatorics_graph_lt_lem_472 i
    simp only [injDef_82, Bool.cond_true, Bool.cond_false]
    omega
  choose ν h_le_hyp_8874 h_le_hyp_10708 h_step_hyp_14490 using fun c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F =>
    core_arithmetic_iff_of_inj_lem_6 (fun j => matrixDef_726 (sum_eq_lem_20 c j)) inj_eq_lem_408 hdl hb
  have hpp := core_arithmetic_prop_lem_3182 matrix_eq_zero_lem_168 π ν h_le_hyp_8874
  have h_eq_hyp_6104 : IsTensorLiouvilleEqPred58 (1002 * (card J * (card WittSubspaceNs754 + card Empty + 2 * σ + 4) * (σ + 1) ^ 2))
      fun c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F => propIndicator (convexMeasureDef_100 fun j k => c (j, .inl k)) := by
    refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_614 (combinatorics_graph_prop_lem_60 (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Empty) le_rfl matrix_eq_zero_lem_168 le_rfl)
      fun p => (p.1, Sum.elim Sum.inl Empty.elim p.2)) fun c => ?_
    simp only [CoreArithmeticInjNs2]
    congr 1
    exact propext ⟨fun h => ⟨h, fun _ _ _ k => k.elim⟩, And.left⟩
  have h_le_hyp_7034 := CoreArithmeticNs170.matrix_linear_eq_lem_60 (P := fun c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F => convexMeasureDef_100 fun j k => c (j, .inl k))
    (g := fun c j => fourCycleEndpoints (coreArithmeticDef_2290 (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) + c (j, .inl (.inl false)))
    h_eq_hyp_6104 (hpp.mono le_rfl (fun z hz => hπ _ hz) fun _ _ => Iff.rfl)
  refine ⟨_, core_arithmetic_eq_lem_13576 h_le_hyp_7034 ?_, fun c core_arithmetic_eq_lem_15176 => ?_⟩
  · have key : ∀ n a g s : ℕ, 1 ≤ n → 10 * (1002 * (n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2) +
        5 * 10 ^ 6 * n * (a + g + s + 1) ^ 3 + n) + 3 ≤ 10 ^ 8 * n * (a + g + s + 1) ^ 3 := by
      intro n a g s hn
      have h4 : a + 0 + 2 * s + 4 ≤ 4 * (a + g + s + 1) := by omega
      have h1 : s + 1 ≤ a + g + s + 1 := by omega
      have hb : 1 ≤ a + g + s + 1 := by omega
      generalize a + g + s + 1 = β at *
      have hq : (s + 1) ^ 2 ≤ β ^ 2 := Nat.pow_le_pow_left h1 2
      have e := Nat.mul_le_mul h4 hq
      have h_mem_hyp_4052 : 1 ≤ β ^ 3 := Nat.one_le_pow _ _ hb
      have hnb : n ≤ n * β ^ 3 := Nat.le_mul_of_pos_right n h_mem_hyp_4052
      have e2 : n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2 ≤ n * (4 * β ^ 3) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left n (by nlinarith)
      nlinarith
    rw [Fintype.card_empty]
    exact key _ _ _ _ hpos
  simp only [core_arithmetic_eq_lem_15176, ↓reduceIte]
  have hI := hπ c core_arithmetic_eq_lem_15176
  have hmt := core_arithmetic_prop_lem_1498 hr.2 hI
  have h_lt_hyp_1986 : ∀ z, ν c z ≠ z := fun z e => ((h_le_hyp_8874 c z (ν c z)).2 rfl).2 (by rw [e])
  have h_step_hyp_9526 : Function.Involutive (ν c) := fun x =>
    ((h_le_hyp_8874 c (ν c x) x).1 (let h := (h_le_hyp_8874 c x (ν c x)).2 rfl; ⟨h.1.symm, Ne.symm h.2⟩)).symm
  have h_eq_hyp_6898 := combinatorics_graph_eq_lem_5464 (fun x => hmt.core_arithmetic_eq_lem_6448 x) hmt.matrix_linear_ne_zero_of_matrix_lem_2 h_step_hyp_9526 h_lt_hyp_1986
  refine ⟨fun i j hij => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨-, -, hact⟩ := hI i
    rcases ((hact hij.1).2 j).1 hij with rfl | rfl
    · rfl
    · have hd : coreArithmeticDef_2290 (fun j k => c (j, .inl k)) (π c) (i, false) = (π c i, false) := by
        simp [coreArithmeticDef_2290, hij.1]
      have hs := (h_eq_hyp_6898 (i, false)).1
      rw [hd] at hs
      have two : ∀ a b : F, a ≠ b → b = a + 1 := by decide
      have h_eq_hyp_3774 := two _ _ (hact hij.1).1
      have core_arithmetic_eq_lem_9458 : ∀ a b : F, a + b = a + 1 + (b + 1) := by decide
      rw [hs]
      exact (core_arithmetic_eq_lem_9458 _ _).trans (congrArg _ h_eq_hyp_3774.symm)
  · have artin_galois_eq_lem_6348 : ∀ i j, (c (i, .inl (.inl true)) = 1 ∧ c (i, .inl (.inl false)) = ρ ∧ ∀ k, c (i, .inr k) = γ k) →
        (matrixDef_726 (sum_eq_lem_20 c i) = matrixDef_726 (sum_eq_lem_20 c j) ↔
          c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) := by
      rintro i j ⟨a, r, g⟩
      rw [core_arithmetic_iff_lem_446]
      constructor
      · rintro ⟨hb, ht⟩
        exact ⟨(hb true).symm.trans a, (hb false).symm.trans r, fun k => (ht k).symm.trans (g k)⟩
      · rintro ⟨a', r', g'⟩
        refine ⟨fun b => ?_, fun k => (g k).trans (g' k).symm⟩
        cases b
        · exact r.trans r'.symm
        · exact a.trans a'.symm
    refine core_arithmetic_le_of_inj_lem_6 (σ := ν c) (s := fourCycleEndpoints (coreArithmeticDef_2290 (fun j k => c (j, .inl k)) (π c)) (ν c)) (v := v - ρ)
      h_step_hyp_9526.injective (fun z => (h_eq_hyp_6898 z).2) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (artin_galois_eq_lem_6348 j _ hj).1 (h_le_hyp_10708 c (j, false)).symm
    · intro i hi j hj hti matrix_linear_eq_lem_4026
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact h_step_hyp_14490 c i j ((artin_galois_eq_lem_6348 i j hi).2 hj) hti matrix_linear_eq_lem_4026
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rw [← hj.2, hj.1.2.1]
      ring

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
