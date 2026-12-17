module

public import Proofs.Finset.FinsetCardOptionLe7
public import Proofs.Finset.FinsetCardSum81

@[expose] public section

namespace aux_sym_4249.AuxNs385.aux_sym_4546
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

abbrev AuxStruct297 (AuxStruct224 Kv : Type) := (Bool ⊕ AuxStruct224) ⊕ Kv
abbrev aux_sym_47 {AuxStruct224 Kv : Type} : AuxStruct297 AuxStruct224 Kv := .inl (.inl true)

section
variable {J P V AuxStruct224 Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma aux_eq_lem_13963 (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) :
    aux_sym_864 S ν v (ν i) = v i := by
  rw [aux_sym_864, Fintype.sum_eq_single i fun j hj => by
    rw [aux_sym_7818 fun e => hj (h e.1 hi e.2), zero_mul]]
  simp [hi]

lemma aux_eq_zero_lem_1375 {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : aux_sym_864 S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [aux_sym_7818 fun e => h ⟨j, e⟩, zero_mul]

lemma aux_eq_lem_9141 {x : P × AuxStruct297 AuxStruct224 Kv → F} (h : ∀ i, x (i, aux_sym_47) ≠ 1) : aux_sym_7730 x = 1 :=
  aux_eq_lem_2840 ⟨fun i hi => absurd hi (h i), fun i _ m => absurd m.1 (h i)⟩

lemma aux_eq_lem_4496 (x : J × AuxStruct297 AuxStruct224 Kv → F) (hS : ∀ i, S i = x (i, aux_sym_47))
    (h : Set.InjOn ν {i | S i = 1}) :
    aux_sym_7730 (fun p : P × AuxStruct297 AuxStruct224 Kv => aux_sym_864 S ν (fun i => x (i, p.2)) p.1) = aux_sym_7730 x := by
  rw [prod_eq_lem_110 (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p hp => by_contra fun n =>
    zero_ne_one ((aux_eq_zero_lem_1375 (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans
      hp)) fun _ i hi => ?_, Fintype.prod_unique]
  have e := aux_eq_lem_13963 h ((hS _).trans hi)
  exact ⟨fun _ => e _, fun _ => e _, fun _ _ _ => rfl, fun j hj =>
    ⟨h ((hS _).trans hi) ((hS _).trans hj), forall_congr' fun _ => by
      dsimp only; rw [e, aux_eq_lem_13963 h ((hS _).trans hj)]⟩⟩

lemma prod_eq_lem_43 [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F)
    (Φ : (V → F) → aux_sym_7418) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => aux_sym_864 S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h)
    (fun _ _ => mem_univ _) (fun p _ hp => ?_) fun i hi => ?_).symm
  · rw [← h0]; congr 1; funext c
    exact aux_eq_zero_lem_1375 (fun ⟨i, a, b⟩ => hp ⟨i, by simpa using a, b⟩) _
  · congr 1; funext c; exact (aux_eq_lem_13963 h (by simpa using hi) (Y · c)).symm
end

lemma card_le_lem_415 : ∃ c, ∀ (a j k κ : ℕ) (J AuxStruct224 Kv : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × AuxStruct297 AuxStruct224 Kv → F) → J₁ × AuxStruct297 AuxStruct224 Kv → F),
      card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, AuxNs2220 a κ (wt fun i => x (i, aux_sym_47)) → aux_sym_7730 (Y x) = aux_sym_7730 x) ∧
      aux_sym_6047 (c * (j + 1) ^ 2 * 2 ^ j * a * (card AuxStruct224 + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => aux_sym_294 (AuxNs2220 a κ (wt fun i => x (i, aux_sym_47)))) (Y x) := by
  obtain ⟨c, hc⟩ := aux_sym_281
  refine ⟨60 * c + 300, fun a j k κ J AuxStruct224 Kv _ _ _ aux_sym_5952 ha a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  have hJ' : card J ≤ 2 ^ i * (2 ^ κ * a) := aux_sym_5952.trans_eq (by rw [pow_add]; ring)
  obtain ⟨J₁, _, ν, c1, c2, aux_sym_10146⟩ := hc J (AuxStruct297 AuxStruct224 Kv) i (2 ^ κ * a) (κ + k) hJ'
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ ha)
  refine ⟨J₁, inferInstance, fun x => if AuxNs2220 a κ (wt fun i => x (i, aux_sym_47)) then
      fun q => aux_sym_864 (fun i => x (i, aux_sym_47)) (ν fun i => x (i, aux_sym_47)) (fun i => x (i, q.2)) q.1
    else 0, ?_, fun x hx => ?_, ?_⟩
  · exact c1.trans (by rw [← mul_assoc]; gcongr <;> omega)
  · simp only [hx, ↓reduceIte]; exact aux_eq_lem_4496 x (fun _ => rfl) (c2 _ hx.le)
  unfold aux_sym_6047
  refine aux_sym_5976.mono (aux_sym_5976.mul (card_eq_lem_118 (act := fun z i => z (.inl (i, aux_sym_47)))
    (o := fun z => z (.inr (.inl ()))) (fun _ => aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 _) aux_sym_5952 ha hκ)
    (aux_eq_lem_4352 (aux_sym_9419.aux_sym_353 (.inr (.inl ())))
    (aux_lem_20789 aux_sym_10146 (Sum.elim (fun j => .inl (j, aux_sym_47)) fun q => Sum.elim (fun j => .inl (j, q.2))
      (fun p => .inr (.inr (p, q.2))) q.1))
    (card_eq_lem_35 (f := fun z q => z (.inr (.inr q))) (g := fun _ _ => 0) (fun _ => aux_sym_9419.aux_sym_353 _)
      fun _ => (aux_sym_9419.aux_sym_353 (.inr (.inl ()))).map fun _ => 0))) ?_ fun z => ?_
  · have e1 : card J₁ ≤ c * (κ + i + 1) * (2 ^ i * (2 ^ κ * a)) :=
      c1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left c (by omega))
        (Nat.le_mul_of_pos_left _ (by positivity)))
    have e2 : 0 < 2 ^ i * (2 ^ κ * a) := by positivity
    have hM : κ + i + k + 1 + (card AuxStruct224 + card Kv) ≤ (κ + i + 1) * (card AuxStruct224 + card Kv + k + 1) := by
      nlinarith [Nat.zero_le ((κ + i) * (card AuxStruct224 + card Kv + k))]
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    calc _ ≤ (60 * c + 300) * ((κ + i + 1) * ((2 ^ i * (2 ^ κ * a)) *
          ((κ + i + 1) * (card AuxStruct224 + card Kv + k + 1)))) := ?_
      _ = _ := by ring
    generalize 2 ^ i * (2 ^ κ * a) = N at hJ' e1 e2 ⊢
    generalize (κ + i + 1) * (card AuxStruct224 + card Kv + k + 1) = M at hM ⊢
    calc _ ≤ 50 * (2 * N) * (2 * M) + (10 * (c * (κ + i + 1) * N * (3 * M)) +
          10 * (c * (κ + i + 1) * N * (3 * M))) := by gcongr <;> omega
      _ ≤ _ := by nlinarith [Nat.le_mul_of_pos_left (N * M) (show 0 < κ + i + 1 by omega),
        Nat.zero_le (N * M)]
  · have key : ∀ g h : Unit ⊕ J₁ × AuxStruct297 AuxStruct224 Kv → F,
        g = h ↔ g (.inl ()) = h (.inl ()) ∧ ∀ q, g (.inr q) = h (.inr q) :=
      fun _ _ => ⟨fun e => e ▸ ⟨rfl, fun _ => rfl⟩, fun ⟨a, b⟩ => funext fun t => by
        rcases t with _ | q; exacts [a, b q]⟩
    simp only [aux_eq_lem_10083, aux_eq_lem_2442, key, Sum.elim_inl, Sum.elim_inr]
    refine aux_eq_lem_4920 ?_
    by_cases hC : AuxNs2220 a κ (wt fun i => z (.inl (i, aux_sym_47))) <;>
      by_cases ho : z (.inr (.inl ())) = 1 <;>
      simp [hC, ho, AuxNs2220.le, aux_sym_864, funext_iff, Prod.forall]

end
end aux_sym_4249.AuxNs385.aux_sym_4546
