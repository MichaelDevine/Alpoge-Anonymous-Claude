module
public import Proofs.Finset.FinsetCard28
public import Proofs.Finset.FinsetCard29
public import Proofs.Finset.FinsetCardSum78

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs135
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {J AuxStruct224 Kg : Type} [Fintype J]

def auxDef_11019 (d : J → Bool ⊕ AuxStruct224 → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def auxDef_8957 (d : J → Bool ⊕ AuxStruct224 → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def auxDef_10472 (w : ℕ) (d : J → Bool ⊕ AuxStruct224 → F) (z : J × Bool) : AuxStruct224 ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then aux_sym_7789 w (cond z.2 1 0) i else aux_sym_7789 w (aux_sym_9982 z.1 + 2) i

lemma of_card_lem_33 {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ AuxStruct224 → F} {π : J → J} (h : AuxNs262 d π) :
    aux_sym_5046 (auxDef_10472 w d) (auxDef_8957 d) (auxDef_11019 d π) := by
  obtain ⟨aux_sym_5955, htv⟩ : ∃ aux_sym_5955 : J × Bool → ℕ,
      ∀ z, aux_sym_5955 z = if d z.1 (.inl true) = 1 then cond z.2 1 0 else aux_sym_9982 z.1 + 2 := ⟨_, fun _ => rfl⟩
  have hlt : ∀ z, aux_sym_5955 z < 2 ^ w := by
    intro z
    have := card_lt_lem_19 z.1
    rw [htv]
    split_ifs
    · cases z.2 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    · omega
  have hdt : ∀ z, auxDef_10472 w d z = Sum.elim (fun k => d z.1 (.inr k)) (aux_sym_7789 w (aux_sym_5955 z)) := by
    intro z
    funext u
    rcases u with k | i
    · rfl
    · simp only [auxDef_10472, htv, Sum.elim_inr]
      split_ifs <;> rfl
  have h_step_2330 : ∀ x y, auxDef_10472 w d x = auxDef_10472 w d y ↔ (∀ k, d x.1 (.inr k) = d y.1 (.inr k)) ∧ aux_sym_5955 x = aux_sym_5955 y := by
    intro x y
    rw [hdt, hdt]
    constructor
    · intro e
      refine ⟨fun k => congrFun e (.inl k), ?_⟩
      rw [← aux_sym_845 (hlt x), ← aux_sym_845 (hlt y)]
      exact congrArg aux_sym_8261 (funext fun i => congrFun e (.inr i))
    · rintro ⟨h1, h2⟩
      rw [h2]
      funext u
      rcases u with k | i
      · exact h1 k
      · rfl
  unfold aux_sym_5046
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [h_step_2330, htv, htv]
  obtain ⟨-, -, hact⟩ := h i
  by_cases aux_sym_5436 : d i (.inl true) = 1 <;> by_cases aux_sym_10368 : d j (.inl true) = 1 <;>
    simp only [auxDef_8957, auxDef_11019, aux_sym_5436, aux_sym_10368, ↓reduceIte]
  · obtain ⟨hr, hm⟩ := hact aux_sym_5436
    have hc : cond a 1 0 = cond b 1 0 ↔ a = b := by cases a <;> cases b <;> decide
    rw [hc, Prod.mk.injEq]
    have h_step_13601 := hm j
    simp only [auxDef_73, aux_sym_5436, aux_sym_10368, true_and] at h_step_13601
    constructor
    · rintro ⟨⟨ht, rfl⟩, aux_sym_8036⟩
      rcases h_step_13601.1 ht with rfl | rfl
      · exact absurd rfl aux_sym_8036
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨h_step_13601.2 (Or.inr rfl), rfl⟩, hr⟩
  · have hpi : d (π i) (.inl true) = 1 := (((hact aux_sym_5436).2 (π i)).2 (Or.inr rfl)).2.1
    constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases a <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at aux_sym_10368
      exact absurd hpi aux_sym_10368
  · constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases b <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at aux_sym_10368
      exact absurd aux_sym_10368 aux_sym_5436
  · constructor
    · rintro ⟨⟨-, hix⟩, hr⟩
      obtain rfl := aux_injective_lem_331 (by omega : aux_sym_9982 i = aux_sym_9982 j)
      refine Prod.ext rfl ?_
      cases a <;> cases b <;> simp_all
    · intro e
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨⟨fun _ => rfl, rfl⟩, ?_⟩
      cases a <;> decide

omit [Fintype J] in
lemma aux_lem_17369 {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, aux_sym_8261 (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    aux_sym_5046 (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := by
  unfold aux_sym_5046
  intro x y
  show (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ∧ p x 0 ≠ p y 0 ↔ y = σ x
  have e1 : (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ↔
      aux_sym_8261 (fun i : Fin w => p x i.succ) = aux_sym_8261 (fun i => p y i.succ) := aux_injective_lem_145.eq_iff.symm
  have e2 : p x 0 ≠ p y 0 ↔ (p x 0).val ≠ (p y 0).val := (ZMod.val_injective 2).ne_iff.symm
  have hx := aux_eq_lem_16202 (p x)
  have hy := aux_eq_lem_16202 (p y)
  rw [hp] at hx hy
  have aux_sym_3354 := ZMod.val_lt (p x 0)
  have ay := ZMod.val_lt (p y 0)
  rw [e1, e2, ← h x y]
  omega

omit [Fintype J] in
lemma aux_sym_4168 {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have aux_sym_8036 : ∀ a : F, a + 1 ≠ a := by decide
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
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hC j (hA j hj.1).1, fun hm => aux_sym_8036 v ?_⟩)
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

variable [Fintype AuxStruct224] [Fintype Kg]

def aux_sym_110 (c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype AuxStruct224] in
lemma aux_iff_lem_842 (c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) (i j : J) : aux_sym_8261 (aux_sym_110 c i) = aux_sym_8261 (aux_sym_110 c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [aux_injective_lem_145.eq_iff]
  constructor
  · intro h
    refine ⟨fun b => ?_, fun t => ?_⟩
    · simpa [aux_sym_110] using congrFun h (Fintype.equivFin _ (.inl b))
    · simpa [aux_sym_110] using congrFun h (Fintype.equivFin _ (.inr t))
  · rintro ⟨h1, h2⟩
    funext u
    obtain ⟨v, rfl⟩ := (Fintype.equivFin (Bool ⊕ Kg)).surjective u
    rcases v with b | t <;> simp [aux_sym_110, h1, h2]

def cardDef_90 (z : J × Bool) : ℕ := cond z.2 (card J) 0 + aux_sym_9982 z.1
lemma aux_injective_lem_303 : (cardDef_90 : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := card_lt_lem_19 i
  have hj := card_lt_lem_19 j
  cases a <;> cases b <;> simp only [cardDef_90, Bool.cond_true, Bool.cond_false] at h
  · rw [aux_injective_lem_331 (by omega : aux_sym_9982 i = aux_sym_9982 j)]
  · omega
  · omega
  · rw [aux_injective_lem_331 (by omega : aux_sym_9982 i = aux_sym_9982 j)]
lemma card_lt_lem_14 (z : J × Bool) : cardDef_90 z < 2 * card J := by
  have := card_lt_lem_19 z.1
  cases h : z.2 <;> simp [cardDef_90, h] <;> omega

lemma aux_sym_7415 {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have h1 := Nat.one_le_two_pow (n := σ)
  rw [pow_add]
  generalize 2 ^ σ = m at *
  norm_num
  omega

lemma card_eq_lem_168 {σ : ℕ} (aux_sym_5952 : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, aux_sym_233 (fun z => aux_sym_8261 (aux_sym_110 c z.1) * 2 ^ (σ + 2) + cardDef_90 z) x / 2 =
      aux_sym_233 (fun z => aux_sym_8261 (aux_sym_110 c z.1) * 2 ^ (σ + 2) + cardDef_90 z) y / 2 ∧
      aux_sym_233 (fun z => aux_sym_8261 (aux_sym_110 c z.1) * 2 ^ (σ + 2) + cardDef_90 z) x % 2 ≠
      aux_sym_233 (fun z => aux_sym_8261 (aux_sym_110 c z.1) * 2 ^ (σ + 2) + cardDef_90 z) y % 2 ↔ y = ν c x) :
    AuxStruct26 (fun x : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J → F => AuxNs262 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card AuxStruct224 + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      aux_sym_389 (auxDef_11019 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  have hr := aux_sym_7415 aux_sym_5952
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]; exact hr.1
  have hdl : ∀ y : J × Bool, cardDef_90 y < 2 ^ (σ + 2) := fun y => (card_lt_lem_14 y).trans hr.1
  have h1 := card_lem_107 (ι := (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (y : J × Bool) (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false)) =
      auxDef_8957 (fun j k => z (.inl (.inl (j, .inl k)))) y) fun y =>
    aux_sym_8141 (f := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false))) (g := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl true)))))
      (k := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a g k => a = if g = 1 then k else cond y.2 1 0
  have h2 := card_eq_lem_122 (ι := (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (h := card (Bool ⊕ Kg)) hX aux_injective_lem_303 hdl (k := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => aux_sym_110 (fun i => z (.inl (.inl i))) y.1)
    (p := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y t => z (.inr (y, .inr t))) (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ _ => ⟨_, id, fun _ => rfl⟩)
  have h3 := card_eq_lem_28 (ι := (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (AuxStruct224 := AuxStruct224 ⊕ Fin (σ + 2)) (aux_sym_9807 := Fin (σ + 1)) hX
    (T := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => auxDef_10472 (σ + 2) (fun j k => z (.inl (.inl (j, .inl k)))) y)
    (S := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y i => z (.inr (y, .inr i.succ))) (r := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl false)))
    (r' := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inr 0))) (o := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl true)))
    (fun y k => by
      rcases k with k | i
      · exact ⟨_, id, fun _ => rfl⟩
      · exact ⟨_, fun a => if a = 1 then aux_sym_7789 (σ + 2) (cond y.2 1 0) i else aux_sym_7789 (σ + 2) (aux_sym_9982 y.1 + 2) i,
          fun _ => rfl⟩)
    (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => auxDef_11019 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => ν fun i => z (.inl (.inl i)))
  have h4 := card_lem_107 (ι := (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (j : J) (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j)) = z (.inr ((j, false), .inl true)) +
      z (.inl (.inl (j, .inl (.inl false))))) fun j =>
    aux_sym_8141 (f := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j))) (g := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr ((j, false), .inl true)))
      (k := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (j, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b c => a = b + c
  have aux_sym_3159 := AuxStruct26.aux_decl_157 (P := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => AuxNs262 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (aux_lem_26413 h1 h2) fun _ _ => Iff.rfl
  have aux_sym_8971 := h3.mono le_rfl (P' := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => AuxNs262 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = auxDef_8957 (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, aux_sym_8261 (fun t => z (.inr (y, .inr t))) = aux_sym_233 (fun y => aux_sym_8261 (aux_sym_110 (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + cardDef_90 y) y))
    (fun z hz => by
      refine ⟨?_, aux_lem_17369 (fun y => hz.2.2 y) (hν _)⟩
      have e : (fun y => z (.inr (y, .inl false))) = auxDef_8957 (fun j k => z (.inl (.inl (j, .inl k)))) := funext hz.2.1
      simp only [e]
      exact of_card_lem_33 hr.2 hz.1) fun _ _ => Iff.rfl
  have aux_sym_705 := AuxStruct26.aux_decl_157 (P := fun (z : ((J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => (AuxNs262 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = auxDef_8957 (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, aux_sym_8261 (fun t => z (.inr (y, .inr t))) = aux_sym_233 (fun y => aux_sym_8261 (aux_sym_110 (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + cardDef_90 y) y)) ∧
      ∀ y, z (.inr (y, .inl true)) = aux_sym_389 (auxDef_11019 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
        (ν fun i => z (.inl (.inl i))) y) h4 fun _ _ => Iff.rfl
  have A := AuxStruct26.aux_decl_400 aux_sym_3159 (AuxStruct26.aux_decl_400 aux_sym_8971 aux_sym_705)
  have E := AuxStruct26.elim (P := fun x : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J → F => AuxNs262 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
    (B := (J × Bool) × (Bool ⊕ Fin (σ + 2))) (q := fun x : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J → F => (fun j => x (.inr j)) = fun j =>
      aux_sym_389 (auxDef_11019 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false)))) A
    (fun (x : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J → F) (u : (J × Bool) × (Bool ⊕ Fin (σ + 2))) => Sum.elim (fun b => cond b (aux_sym_389 (auxDef_11019 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
        (ν fun i => x (.inl i)) u.1) (auxDef_8957 (fun j k => x (.inl (j, .inl k))) u.1))
      (fun t => aux_sym_7789 (σ + 2) (aux_sym_233 (fun y => aux_sym_8261 (aux_sym_110 (fun i => x (.inl i)) y.1) * 2 ^ (σ + 2) + cardDef_90 y) u.1) t) u.2)
    (by
      intro x b hx
      constructor
      · rintro ⟨⟨e1, e2⟩, aux_sym_7858, aux_sym_755⟩
        refine ⟨funext fun aux_sym_7049 => ?_, funext fun j => ?_⟩
        · obtain ⟨y, (_ | _) | t⟩ := aux_sym_7049
          · exact e1 y
          · exact aux_sym_7858 y
          · exact congrFun (aux_sym_4108 (e2 y)) t
        · exact (aux_sym_755 j).trans (congrArg (· + x (.inl (j, .inl (.inl false)))) (aux_sym_7858 (j, false)))
      · rintro ⟨rfl, hq⟩
        exact ⟨⟨fun y => rfl, fun y => aux_sym_845 ((aux_le_lem_6615 _ _).trans_lt hX)⟩, fun y => rfl,
          fun j => congrFun hq j⟩)
  refine E.mono ?_ (fun _ h => h) fun _ _ => Iff.rfl
  have key : ∀ a g s : ℕ, 2 * (s + 4) + 3 + 6000 * (g + 2 * s + 7) * (s + 4) ^ 2 +
      40000 * (a + 3 * s + 6) * (s + 4) ^ 2 ≤ 5 * 10 ^ 6 * (a + g + s + 1) ^ 3 := by
    intro a g s
    have hb : 1 ≤ a + g + s + 1 := by omega
    have h4 : s + 4 ≤ 4 * (a + g + s + 1) := by omega
    have h7 : g + 2 * s + 7 ≤ 7 * (a + g + s + 1) := by omega
    have aux_sym_10106 : a + 3 * s + 6 ≤ 6 * (a + g + s + 1) := by omega
    generalize a + g + s + 1 = β at *
    have hq : (s + 4) ^ 2 ≤ 16 * β ^ 2 := by nlinarith
    have h_step_33036 := Nat.mul_le_mul h7 hq
    have aux_sym_8197 := Nat.mul_le_mul aux_sym_10106 hq
    have hb2 : β ≤ β ^ 3 := by nlinarith
    nlinarith
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card J) (key (card AuxStruct224) (card Kg) σ)
  nlinarith

lemma aux_decl_82 {σ : ℕ} (aux_sym_5952 : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) → J → F,
    aux_sym_6047 (10 ^ 8 * card J * (card AuxStruct224 + card Kg + σ + 1) ^ 3) t ∧ ∀ c, aux_sym_1152 (fun j k => c (j, .inl k)) →
      (∀ i j, auxDef_73 (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases Nat.eq_zero_or_pos (card J) with h0 | hpos
  · have : IsEmpty J := Fintype.card_eq_zero_iff.1 h0
    refine ⟨fun _ _ => 0, ?_, fun c _ => ⟨fun i => isEmptyElim i, fun γ ρ v => by simp⟩⟩
    unfold aux_sym_6047
    refine card_sum_iff_lem_2.2 ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, by simp, by simp,
      fun x => ?_⟩
    simp [aux_sym_294, funext_iff]
  have hr := aux_sym_7415 aux_sym_5952
  choose π hπ using fun c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F => aux_decl_130 (fun j k => c (j, .inl k))
  have hdl : ∀ y : J × Bool, cardDef_90 y < 2 ^ (σ + 2) := fun y => (card_lt_lem_14 y).trans hr.1
  have hb : ∀ i j : J, cardDef_90 (i, false) < cardDef_90 (j, true) := by
    intro i j
    have := card_lt_lem_19 i
    simp only [cardDef_90, Bool.cond_true, Bool.cond_false]
    omega
  choose ν h_step_31800 h_step_38248 h_step_12780 using fun c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F =>
    aux_lem_12883 (fun j => aux_sym_8261 (aux_sym_110 c j)) aux_injective_lem_303 hdl hb
  have hpp := card_eq_lem_168 aux_sym_5952 π ν h_step_31800
  have h_step_35170 : auxDef_9346 (1002 * (card J * (card AuxStruct224 + card Empty + 2 * σ + 4) * (σ + 1) ^ 2))
      fun c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F => aux_sym_294 (aux_sym_1152 fun j k => c (j, .inl k)) := by
    refine aux_lem_33111 (aux_lem_20789 (of_card_lem_8 (J := J) (AuxStruct224 := AuxStruct224) (Kv := Empty) le_rfl aux_sym_5952 le_rfl)
      fun p => (p.1, Sum.elim Sum.inl Empty.elim p.2)) fun c => ?_
    simp only [aux_sym_7730]
    congr 1
    exact propext ⟨fun h => ⟨h, fun _ _ _ k => k.elim⟩, And.left⟩
  have h_step_25190 := AuxStruct26.aux_sym_134 (P := fun c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F => aux_sym_1152 fun j k => c (j, .inl k))
    (g := fun c j => aux_sym_389 (auxDef_11019 (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) + c (j, .inl (.inl false)))
    h_step_35170 (hpp.mono le_rfl (fun z hz => hπ _ hz) fun _ _ => Iff.rfl)
  refine ⟨_, aux_lem_17531 h_step_25190 ?_, fun c aux_sym_6589 => ?_⟩
  · have key : ∀ n a g s : ℕ, 1 ≤ n → 10 * (1002 * (n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2) +
        5 * 10 ^ 6 * n * (a + g + s + 1) ^ 3 + n) + 3 ≤ 10 ^ 8 * n * (a + g + s + 1) ^ 3 := by
      intro n a g s hn
      have h4 : a + 0 + 2 * s + 4 ≤ 4 * (a + g + s + 1) := by omega
      have h1 : s + 1 ≤ a + g + s + 1 := by omega
      have hb : 1 ≤ a + g + s + 1 := by omega
      generalize a + g + s + 1 = β at *
      have hq : (s + 1) ^ 2 ≤ β ^ 2 := Nat.pow_le_pow_left h1 2
      have e := Nat.mul_le_mul h4 hq
      have h_step_52102 : 1 ≤ β ^ 3 := Nat.one_le_pow _ _ hb
      have hnb : n ≤ n * β ^ 3 := Nat.le_mul_of_pos_right n h_step_52102
      have e2 : n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2 ≤ n * (4 * β ^ 3) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left n (by nlinarith)
      nlinarith
    rw [Fintype.card_empty]
    exact key _ _ _ _ hpos
  simp only [aux_sym_6589, ↓reduceIte]
  have hI := hπ c aux_sym_6589
  have hmt := of_card_lem_33 hr.2 hI
  have h_step_47822 : ∀ z, ν c z ≠ z := fun z e => ((h_step_31800 c z (ν c z)).2 rfl).2 (by rw [e])
  have h_step_8371 : Function.Involutive (ν c) := fun x =>
    ((h_step_31800 c (ν c x) x).1 (let h := (h_step_31800 c x (ν c x)).2 rfl; ⟨h.1.symm, Ne.symm h.2⟩)).symm
  have h_step_39582 := aux_eq_lem_14287 (fun x => hmt.aux_sym_2919 x) hmt.aux_sym_82 h_step_8371 h_step_47822
  refine ⟨fun i j hij => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨-, -, hact⟩ := hI i
    rcases ((hact hij.1).2 j).1 hij with rfl | rfl
    · rfl
    · have hd : auxDef_11019 (fun j k => c (j, .inl k)) (π c) (i, false) = (π c i, false) := by
        simp [auxDef_11019, hij.1]
      have hs := (h_step_39582 (i, false)).1
      rw [hd] at hs
      have two : ∀ a b : F, a ≠ b → b = a + 1 := by decide
      have h_step_21397 := two _ _ (hact hij.1).1
      have aux_sym_4175 : ∀ a b : F, a + b = a + 1 + (b + 1) := by decide
      rw [hs]
      exact (aux_sym_4175 _ _).trans (congrArg _ h_step_21397.symm)
  · have aux_sym_6793 : ∀ i j, (c (i, .inl (.inl true)) = 1 ∧ c (i, .inl (.inl false)) = ρ ∧ ∀ k, c (i, .inr k) = γ k) →
        (aux_sym_8261 (aux_sym_110 c i) = aux_sym_8261 (aux_sym_110 c j) ↔
          c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) := by
      rintro i j ⟨a, r, g⟩
      rw [aux_iff_lem_842]
      constructor
      · rintro ⟨hb, ht⟩
        exact ⟨(hb true).symm.trans a, (hb false).symm.trans r, fun k => (ht k).symm.trans (g k)⟩
      · rintro ⟨a', r', g'⟩
        refine ⟨fun b => ?_, fun k => (g k).trans (g' k).symm⟩
        cases b
        · exact r.trans r'.symm
        · exact a.trans a'.symm
    refine aux_sym_4168 (σ := ν c) (s := aux_sym_389 (auxDef_11019 (fun j k => c (j, .inl k)) (π c)) (ν c)) (v := v - ρ)
      h_step_8371.injective (fun z => (h_step_39582 z).2) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (aux_sym_6793 j _ hj).1 (h_step_38248 c (j, false)).symm
    · intro i hi j hj hti aux_sym_3332
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact h_step_12780 c i j ((aux_sym_6793 i j hi).2 hj) hti aux_sym_3332
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rw [← hj.2, hj.1.2.1]
      ring

end
end aux_sym_4249.AuxNs385.AuxNs135
