module

public import Proofs.Finset.FinsetCardOptionLe3
public import Proofs.Finset.FinsetCardSum42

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

lemma aux_eq_lem_13963 (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) : aux_sym_864 S ν v (ν i) = v i := by
  rw [aux_sym_864, Fintype.sum_eq_single i fun j n => mul_eq_zero_of_left (aux_sym_7818 fun o => n (h o.1 hi o.2)) _,
    aux_eq_lem_2840 ⟨hi, rfl⟩, one_mul]

lemma aux_eq_zero_lem_1375 {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : aux_sym_864 S ν v p = 0 :=
  sum_eq_zero fun i _ => mul_eq_zero_of_left (aux_sym_7818 fun o => h ⟨i, o⟩) _

lemma aux_eq_lem_9141 {x : P × AuxStruct297 AuxStruct224 Kv → F} (h : ∀ i, x (i, aux_sym_47) ≠ 1) : aux_sym_7730 x = 1 :=
  aux_eq_lem_2840 ⟨fun i m => absurd m (h i), fun i _ m => absurd m.1 (h i)⟩

lemma aux_eq_lem_4496 (x : J × AuxStruct297 AuxStruct224 Kv → F) (hS : ∀ i, S i = x (i, aux_sym_47)) (h : Set.InjOn ν {i | S i = 1}) :
    aux_sym_7730 (fun p : P × AuxStruct297 AuxStruct224 Kv => aux_sym_864 S ν (fun i => x (i, p.2)) p.1) = aux_sym_7730 x := by
  have q : ∀ i, x (i, aux_sym_47) = 1 → ∀ c, aux_sym_864 S ν (fun i => x (i, c)) (ν i) = x (i, c) :=
    fun i m c => aux_eq_lem_13963 h ((hS i).trans m) _
  refine (prod_eq_lem_110 (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p m => ?_) fun _ i m => ⟨fun _ => q i m _,
    fun _ => q i m _, fun _ _ _ => rfl, fun j m' => ⟨fun o => h ((hS i).trans m) ((hS j).trans m') o,
    by simp only [q i m, q j m']⟩⟩).trans (Fintype.prod_unique _)
  by_contra n
  refine zero_ne_one ((aux_eq_zero_lem_1375 (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans m)

lemma prod_eq_lem_43 [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F) (Φ : (V → F) → aux_sym_7418) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => aux_sym_864 S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h) (by simp) (fun p _ n => ?_) fun i m => ?_).symm
  · rw [← h0]
    exact congrArg Φ (funext fun c => aux_eq_zero_lem_1375 (by simpa using n) _)
  · exact congrArg Φ (funext fun c => (aux_eq_lem_13963 h (mem_filter.1 m).2 (Y · c)).symm)
end

lemma card_le_lem_415 : ∃ c, ∀ (a j k κ : ℕ) (J AuxStruct224 Kv : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × AuxStruct297 AuxStruct224 Kv → F) → J₁ × AuxStruct297 AuxStruct224 Kv → F), card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, AuxNs2220 a κ (wt fun i => x (i, aux_sym_47)) → aux_sym_7730 (Y x) = aux_sym_7730 x) ∧
      aux_sym_6047 (c * (j + 1) ^ 2 * 2 ^ j * a * (card AuxStruct224 + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => aux_sym_294 (AuxNs2220 a κ (wt fun i => x (i, aux_sym_47)))) (Y x) := by
  obtain ⟨c, H⟩ := aux_sym_281
  refine ⟨60 * c + 300, fun a j k κ J AuxStruct224 Kv _ _ _ aux_sym_5952 hk a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨J₁, _, ν, c1, c2, aux_sym_10146⟩ := H J (AuxStruct297 AuxStruct224 Kv) i (2 ^ κ * a) (κ + k) (aux_sym_5952.trans_eq (by ring))
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨J₁, inferInstance, fun x p => if AuxNs2220 a κ (wt fun i => x (i, aux_sym_47)) then
    aux_sym_864 (fun i => x (i, aux_sym_47)) (ν fun i => x (i, aux_sym_47)) (fun i => x (i, p.2)) p.1 else 0,
    c1.trans (by rw [mul_assoc (_ * _)]; gcongr <;> omega), fun x h => ?_, ?_⟩
  · simp only [h, ite_true]
    exact aux_eq_lem_4496 x (fun _ => rfl) (c2 _ h.le)
  have fl : aux_sym_9419 fun x : J × AuxStruct297 AuxStruct224 Kv ⊕ Unit ⊕ J₁ × AuxStruct297 AuxStruct224 Kv → F => x (.inr (.inl ())) := .aux_sym_353 _
  refine ((card_eq_lem_118 (act := fun x i => x (.inl (i, aux_sym_47))) (fun _ => .aux_sym_353 _) fl aux_sym_5952 hk hκ).mul (aux_eq_lem_4352 fl
    (aux_lem_20789 aux_sym_10146 (Sum.elim (fun i => .inl (i, aux_sym_47)) fun p =>
      p.1.elim (fun i => .inl (i, p.2)) fun i => .inr (.inr (i, p.2))))
    (card_eq_lem_35 (f := fun x p => x (.inr (.inr p))) (g := fun _ _ => 0) (fun _ => .aux_sym_353 _) fun _ => .const _))).mono
    ?_ fun x => ?_
  · have e : card (AuxStruct297 AuxStruct224 Kv) = 2 + card AuxStruct224 + card Kv := by simp
    rw [Fintype.card_prod, e]
    have hN : 0 < 2 ^ (κ + i) * a := by positivity
    have h_step_17152 : card J₁ ≤ c * (κ + i + 1) * (2 ^ (κ + i) * a)           := c1.trans (by gcongr; omega)
    rw [show 2 ^ i * (2 ^ κ * a) = 2 ^ (κ + i) * a by ring, mul_assoc      _ (2 ^ _) a]
    generalize 2 ^ (κ + i) * a = N at *
    obtain ⟨M, hM⟩ : ∃ M, M = (κ + i + 1) * (card AuxStruct224 + card Kv + k + 1) := ⟨_, rfl⟩
    have hM' : 2 + card AuxStruct224 + card Kv + (κ + k) + i + 1 ≤ 3 * M := by
      rw [hM]; nlinarith [Nat.zero_le ((κ + i) * (card AuxStruct224 + card Kv + k))]
    have h1 : 50 * (card J + 1) * (κ + i + k + 2) ≤ 50 * (2 * N) * (3 * M) := by gcongr <;> omega
    have h2 : c * (i + 1) * N * (2 + card AuxStruct224 + card Kv + (κ + k) + i + 1) ≤ c * (κ + i + 1) * N * (3 * M) := by
      gcongr; omega
    have h3 : card J₁ * (2 + card AuxStruct224 + card Kv) ≤ c * (κ + i + 1) * N * (3 * M) := Nat.mul_le_mul h_step_17152 (by omega)
    have h4 : N * M ≤ (κ + i + 1) * (N * M) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (60 * c + 300) * (κ + i + 1) ^ 2 * N * (card AuxStruct224 + card Kv + k + 1) =
      (60 * c + 300) * (κ + i + 1) * N * M by rw [hM]; ring]
    linarith
  · rw [aux_eq_lem_10083, aux_eq_lem_2442]
    refine aux_eq_lem_4920 ?_
    simp only [funext_iff, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Prod.forall (α := J₁)]
    refine and_congr_right fun h => ?_
    rw [h, aux_sym_9302]
    by_cases q : AuxNs2220 a κ (wt fun i => x (.inl (i, aux_sym_47)))
    · simp only [q, q.le, ite_true, true_and, not_true, false_imp_iff, and_true, true_imp_iff, aux_sym_864]
    · simp only [q, ite_false, false_imp_iff, true_and, not_false_iff, true_imp_iff]

end
end aux_sym_4249.AuxNs385.aux_sym_4546
