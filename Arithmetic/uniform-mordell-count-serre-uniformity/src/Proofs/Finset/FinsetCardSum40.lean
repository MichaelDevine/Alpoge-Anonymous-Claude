module

public import Proofs.Topology.ZmodFilterLog

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
section
variable {J AuxStruct224 Kv : Type}
def auxDef_73 (c : J → Bool ⊕ AuxStruct224 → F) (i j : J) : Prop :=
  c i (.inl true) = 1 ∧ c j (.inl true) = 1 ∧ ∀ k, c i (.inr k) = c j (.inr k)
def aux_sym_1152 (c : J → Bool ⊕ AuxStruct224 → F) : Prop := ∀ i, c i (.inl true) = 1 →
  ∃ j, auxDef_73 c i j ∧ c i (.inl false) ≠ c j (.inl false) ∧ ∀ k, auxDef_73 c i k → k = i ∨ k = j
def aux_sym_7730 (x : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) : aux_sym_7418 := aux_sym_294 (aux_sym_1152 (fun j k => x (j, .inl k)) ∧
  ∀ i j, auxDef_73 (fun j k => x (j, .inl k)) i j → ∀ k, x (i, .inr k) = x (j, .inr k))
def AuxNs288 (x : J × (AuxStruct224 ⊕ Kv) → F) : aux_sym_7418 :=
  aux_sym_294 (∀ i j, (∀ k, x (i, .inl k) = x (j, .inl k)) → ∀ k, x (i, .inr k) = x (j, .inr k))
end
def auxDef_157 : Prop := ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (i a k : ℕ), card J ≤ 2 ^ i * a → a ≤ 2 ^ k →
  ∃ (J' : Type) (_ : Fintype J') (ν : (J → F) → J → J'), card J' ≤ c * (i + 1) * a ∧
  (∀ S, wt S ≤ a → Set.InjOn (ν S) {j | S j = 1}) ∧
  aux_sym_5976 (c * (i + 1) * (2 ^ i * a) * (card Kv + k + i + 1)) fun x : J ⊕ (J ⊕ J') × Kv → F =>
    aux_sym_294 (wt (fun j => x (.inl j)) ≤ a ∧ ∀ p k, x (.inr (.inr p, k)) =
      ∑ j, aux_sym_294 (x (.inl j) = 1 ∧ ν (fun j => x (.inl j)) j = p) * x (.inr (.inl j, k)))
section
variable {J J' T T' V : Type}

def AuxNs262 (c : J → Bool ⊕ T → F) (π : J → J) : Prop := ∀ i, π (π i) = i ∧ (c i (.inl true) ≠ 1 → π i = i) ∧
  (c i (.inl true) = 1 → c i (.inl false) ≠ c (π i) (.inl false) ∧ ∀ k, auxDef_73 c i k ↔ k = i ∨ k = π i)
lemma aux_decl_130 (c : J → Bool ⊕ T → F) : ∃ π, aux_sym_1152 c → AuxNs262 c π := by
  by_cases h : aux_sym_1152 c
  swap; · exact ⟨id, (absurd · h)⟩
  choose π a b e using h
  refine ⟨fun i => if h : _ then π i h else i, fun _ i => ?_⟩
  by_cases h : c i (.inl true) = 1
  swap; · simp [h]
  have m := a i h
  simp only [dif_pos h, dif_pos m.2.1]
  refine ⟨((e _ m.2.1 i ⟨m.2.1, h, fun k => (m.2.2 k).symm⟩).resolve_left fun o => b i h (by rw [← o])).symm,
    (absurd h ·), fun _ => ⟨b i h, fun k => ⟨e i h k, ?_⟩⟩⟩
  rintro (rfl | rfl); exacts [⟨h, h, fun _ => rfl⟩, m]
lemma AuxNs262.aux_sym_60 {c : J → Bool ⊕ T → F} {π} (h : AuxNs262 c π) (c' : J → Bool ⊕ T' → F)
    (a : ∀ i, c' i (.inl true) = 1 → c i (.inl true) = 1 ∧ c' (π i) (.inl true) = 1)
    (b : ∀ i, c' i (.inl false) = c i (.inl false))
    (t : ∀ i j, (∀ k, c' i (.inr k) = c' j (.inr k)) ↔ ∀ k, c i (.inr k) = c j (.inr k)) : aux_sym_1152 c' ∧ ∀ x : J → V → F,
    (∀ i j, auxDef_73 c' i j → ∀ k, x i k = x j k) ↔ ∀ i, c' i (.inl true) = 1 → ∀ k, x i k = x (π i) k := by
  have aux_sym_5336 : ∀ i, c' i (.inl true) = 1 → auxDef_73 c' i (π i) := fun i m =>
    ⟨m, (a i m).2, (t ..).2 ((((h i).2.2 (a i m).1).2 _).2 (.inr rfl)).2.2⟩
  have aux_sym_5555 : ∀ i k, auxDef_73 c' i k → k = i ∨ k = π i := fun i k m =>
    (((h i).2.2 (a i m.1).1).2 _).1 ⟨(a i m.1).1, (a k m.2.1).1, (t ..).1 m.2.2⟩
  refine ⟨fun i m => ⟨_, aux_sym_5336 i m, by rw [b, b]; exact ((h i).2.2 (a i m).1).1, aux_sym_5555 i⟩,
    fun x => ⟨fun e i m => e _ _ (aux_sym_5336 i m), fun e i j m => ?_⟩⟩
  rcases aux_sym_5555 i j m with rfl | rfl; exacts [fun _ => rfl, e i m.1]

lemma prod_eq_lem_110 {K : Type} [Fintype K] {I : K → Type} (y : ∀ κ, I κ × ((Bool ⊕ T) ⊕ V) → F) (y' : J × ((Bool ⊕ T') ⊕ V) → F)
    (ν : ∀ κ, I κ → J) (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ κ i, y κ (i, .inl (.inl true)) = 1 ∧ ν κ i = j)
    (h : ∀ κ i, y κ (i, .inl (.inl true)) = 1 → (∀ b, y' (ν κ i, .inl (.inl b)) = y κ (i, .inl (.inl b))) ∧
      (∀ k, y' (ν κ i, .inr k) = y κ (i, .inr k)) ∧ (∀ κ' j, auxDef_73 (fun j k => y' (j, .inl k)) (ν κ i) (ν κ' j) → κ = κ') ∧
      ∀ j, y κ (j, .inl (.inl true)) = 1 → (ν κ i = ν κ j → i = j) ∧ ((∀ k, y' (ν κ i, .inl (.inr k)) =
        y' (ν κ j, .inl (.inr k))) ↔ ∀ k, y κ (i, .inl (.inr k)) = y κ (j, .inl (.inr k)))) : aux_sym_7730 y' = ∏ κ, aux_sym_7730 (y κ) := by
  have aux_sym_5336 : ∀ κ i j, auxDef_73 (fun j k => y κ (j, .inl k)) i j → auxDef_73 (fun j k => y' (j, .inl k)) (ν κ i) (ν κ j) :=
    fun κ i j m => ⟨((h κ i m.1).1 _).trans m.1, ((h κ j m.2.1).1 _).trans m.2.1, ((h κ i m.1).2.2.2 j m.2.1).2.2 m.2.2⟩
  have aux_sym_5555 : ∀ κ i j, y κ (i, .inl (.inl true)) = 1 → auxDef_73 (fun j k => y' (j, .inl k)) (ν κ i) j →
      ∃ k, ν κ k = j ∧ auxDef_73 (fun j k => y κ (j, .inl k)) i k := fun κ i j a m => by
    obtain ⟨κ', k, b, rfl⟩ := h0 j m.2.1
    obtain rfl := (h κ i a).2.2.1 _ _ m
    exact ⟨k, rfl, a, b, ((h κ i a).2.2.2 k b).2.1 m.2.2⟩
  simp only [aux_sym_7730, prod_eq_lem_128]
  refine aux_eq_lem_4920 ⟨fun H κ => ⟨fun i a => ?_, fun i j m k => ?_⟩, fun H => ⟨fun i b => ?_, fun i j n k => ?_⟩⟩
  · obtain ⟨j, n, r, u⟩ := H.1 (ν κ i) (((h κ i a).1 _).trans a)
    obtain ⟨j, rfl, m⟩ := aux_sym_5555 κ i j a n
    exact ⟨j, m, by simpa only [(h κ i a).1, (h κ j m.2.1).1] using r, fun k e => (u _ (aux_sym_5336 κ i k e)).imp
      ((h κ k e.2.1).2.2.2 i a).1 ((h κ k e.2.1).2.2.2 j m.2.1).1⟩
  · simpa only [(h κ i m.1).2.1, (h κ j m.2.1).2.1] using H.2 _ _ (aux_sym_5336 κ i j m) k
  · obtain ⟨κ, i, a, rfl⟩ := h0 i b
    obtain ⟨j, m, r, u⟩ := (H κ).1 i a
    refine ⟨_, aux_sym_5336 κ i j m, by simpa only [(h κ i a).1, (h κ j m.2.1).1] using r, fun k n => ?_⟩
    obtain ⟨k, rfl, e⟩ := aux_sym_5555 κ i k a n
    exact (u k e).imp (congrArg _) (congrArg _)
  · obtain ⟨κ, i, a, rfl⟩ := h0 i n.1
    obtain ⟨j, rfl, m⟩ := aux_sym_5555 κ i j a n
    simpa only [(h κ i m.1).2.1, (h κ j m.2.1).2.1] using (H κ).2 _ _ m k

variable [Fintype J] {π : J → J} {R : J → Prop} (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
include h
@[to_additive] lemma prod_pair {M : Type} [CommMonoid M] (g : J → M) :
    ∏ j, g j = ∏ j : {j // R j}, (g j * if π j = j then 1 else g (π j)) := by
  rw [← prod_subtype (univ.filter R) (by simp) fun j => g j * if π j = j then 1 else g (π j), prod_mul_distrib,
    ← prod_filter_mul_prod_filter_not univ R, prod_ite, prod_const_one, one_mul]
  exact congrArg _ (prod_nbij' π π (by simp; grind) (by simp; grind) (by grind) (by grind) (by grind))
lemma aux_sym_111 [Fintype V] (f : J → V → aux_sym_7418) : ∑ u : J → V, aux_sym_294 (∀ j, u j = u (π j)) * ∏ j, f j (u j) =
    ∏ j : {j // R j}, ∑ v, f j v * if π j = j then 1 else f (π j) v := by
  rw [← sum_prod_eq_lem_34]
  refine (sum_of_injOn (fun (v : {j // R j} → V) j => if c : R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_) fun v _ => ?_).symm
  · exact mul_eq_zero_of_left (aux_sym_7818 fun e => n ⟨fun j => u j, by simp, funext fun j => by grind⟩) _
  · rw [prod_pair h, aux_eq_lem_4920 (iff_true_intro (by grind)), aux_eq_lem_14101, one_mul]
    exact prod_congr rfl fun j _ => by grind

end

end
end aux_sym_4249.AuxNs385
