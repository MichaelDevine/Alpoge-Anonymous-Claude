module
public import Proofs.Finset.FinsetCardOption72
import Proofs.Matrix.MatrixExpFinsetEq
import Proofs.ZMod.ZmodFinsetCardLe13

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
namespace AuxNs1185

lemma card_le_lem_141 (P D : Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col : P → D, ∀ d, card D * #{p | col p = d} ≤ card P + card D := by
  have hD : 0 < card D := Fintype.card_pos
  have hle : card P ≤ card (D × Fin (card P / card D + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.lt_mul_div_succ _ hD).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h1 : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (Finset.card_le_card_of_injOn (t := (univ : Finset (Fin (card P / card D + 1))))
      (fun p => (e p).2) (fun _ _ => mem_univ _) ?_).trans (by simp)
    intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact e.injective (Prod.ext (hx.trans hy.symm) hxy)
  have h2 := Nat.mul_div_le (card P) (card D)
  have h3 := Nat.mul_le_mul_left (card D) h1
  rw [mul_add, mul_one] at h3
  show card D * #{p | (e p).1 = d} ≤ card P + card D
  omega

def aux_sym_7575 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma aux_mono_lem_29 (a : ℕ) : Monotone (aux_sym_7575 a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => simp [aux_sym_7575]
  | succ l =>
    simp only [aux_sym_7575]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) 1

lemma aux_le_lem_2402 {a n l : ℕ} (h : aux_sym_7575 a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l with
  | zero => simp
  | succ m =>
    simp only [aux_sym_7575] at h
    have : a * 2 ^ (m + 1) = 2 * (a * 2 ^ m) := by ring
    omega

lemma aux_lem_4866 (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), aux_sym_7575 a m ≤ n ∧ n < aux_sym_7575 a (m + 1) ↔ l = m := by
  by_cases hn : n ≤ 2 ^ j * a
  swap
  · exact ⟨0, fun h => absurd h hn⟩
  have hc : 2 ^ j * a = a * 2 ^ j := mul_comm _ _
  have hex : ∃ l, n < aux_sym_7575 a (l + 1) := ⟨j, by simp only [aux_sym_7575]; omega⟩
  have hj : Nat.find hex ≤ j := Nat.find_min' hex (by simp only [aux_sym_7575]; omega)
  have hlo : aux_sym_7575 a (Nat.find hex) ≤ n := by
    rcases h : Nat.find hex with _ | k
    · simp [aux_sym_7575]
    · exact not_lt.1 (Nat.find_min hex (show k < Nat.find hex by omega))
  refine ⟨⟨Nat.find hex, by omega⟩, fun _ m => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · have := (aux_mono_lem_29 a).reflect_lt (lt_of_le_of_lt h1 (Nat.find_spec hex))
    have := Nat.find_min' hex h2
    ext; simp only; omega
  · rintro rfl
    exact ⟨hlo, Nat.find_spec hex⟩

variable [Val]

lemma card_lt_lem_5 {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → aux_sym_7418} (r : J → ι) (h : aux_sym_5976 s Φ) (h' : aux_sym_5976 s' Ψ)
    (aux_sym_5952 : card J < 2 ^ w) (hn : n < 2 ^ w) :
    aux_sym_5976 (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have : Nonempty (ι ⊕ Option (Fin w)) := ⟨.inr none⟩
  have hW : ∀ x : ι → F, wt (fun j => x (r j)) < 2 ^ w := fun x =>
    lt_of_le_of_lt (card_filter_le _ _) (by rwa [card_univ])
  have h_step_52973 : ∀ q : ι ⊕ Option (Fin w), aux_sym_9419 fun x : ι ⊕ Option (Fin w) → F => x q :=
    fun q => ⟨q, id, fun _ => rfl⟩
  have hconst : ∀ c : F, aux_sym_9419 fun _ : ι ⊕ Option (Fin w) → F => c :=
    fun c => ⟨.inr none, fun _ => c, fun _ => rfl⟩
  have h1 := card_eq_lem_179 (J := J) (a := fun (x : ι ⊕ Option (Fin w) → F) j => x (.inl (r j)))
    (o := fun x i => x (.inr (some i)))
    (fun _ => h_step_52973 _) (fun _ => h_step_52973 _)
  have h2 := ZmodFinsetNs5.aux_iff_lem_1013 w (a := fun (x : ι ⊕ Option (Fin w) → F) i => x (.inr (some i)))
    (b := fun _ => aux_sym_7789 w n) (ci := fun _ => 0)
    (co := fun x => x (.inr none)) (fun _ => h_step_52973 _) (fun _ => hconst _) (hconst 0) (h_step_52973 _)
  have h3 := aux_eq_lem_4352 (b := fun x : ι ⊕ Option (Fin w) → F => x (.inr none)) (h_step_52973 _) (aux_lem_20789 h Sum.inl)
    (aux_lem_20789 h' Sum.inl)
  refine aux_sym_5976.mono (card_sum_lem_7 (B := Option (Fin w)) (aux_sym_5976.mul (aux_lem_26413 h1 h2) h3))
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) fun x => ?_
  have aux_sym_3145 : ¬ ((0 : F) = 1) := by decide
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single (fun o => o.elim (aux_sym_294 (wt (fun j => x (r j)) < n)) (aux_sym_7789 w (wt fun j => x (r j))))]
  · by_cases hc : wt (fun j => x (r j)) < n <;> simp [aux_sym_294, hc, aux_sym_845 (hW x), aux_sym_845 hn, aux_sym_3145]
  · intro y _ hy
    simp only [aux_sym_294]
    rw [ite_eq_right ?_, zero_mul]
    rintro ⟨e1, e2⟩
    apply hy
    funext o
    cases o with
    | none =>
      simp only [Option.elim, aux_sym_845 hn, e1, aux_sym_3145, and_false, or_false] at e2 ⊢
      by_cases hc : wt (fun j => x (r j)) < n
      · simp only [aux_sym_294, hc, ite_true]; exact e2.2 hc
      · simp only [aux_sym_294, hc, ite_false]
        exact (aux_sym_5877 (y none)).resolve_right fun e => hc (e2.1 e)
    | some i => exact congrFun (aux_sym_4108 e1) i
  · simp

theorem aux_sym_10485 : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      AuxNs3215 (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := aux_sym_281
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k aux_sym_5952 hk hD => ?_⟩
  have ha : 1 ≤ a := le_trans Fintype.card_pos hD
  have aux_sym_5406 : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l => by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 l.2), mul_comm]
  have aux_sym_8854 : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l => by
    rw [← aux_sym_5406 l]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hl := fun l : Fin (j + 1) => hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (by rw [aux_sym_5406]; exact aux_sym_5952)
    (le_trans (aux_sym_8854 l) hk)
  choose aux_sym_2813 h_step_35111 h_step_10491 hcard hinj hpc using hl
  choose cl aux_sym_446 using fun l => card_le_lem_141 (aux_sym_2813 l) D
  choose sc aux_sym_9897 using fun n => aux_lem_4866 a j n
  have hwt : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S =>
    le_trans (card_filter_le _ _) (by rw [card_univ]; exact aux_sym_5952)
  have h_step_1599 : ∀ S : J → F, aux_sym_7575 a (sc (wt S)) ≤ wt S ∧ wt S < aux_sym_7575 a ((sc (wt S) : ℕ) + 1) :=
    fun S => (aux_sym_9897 _ (hwt S) _).2 rfl
  have aux_sym_8976 : ∀ S : J → F, wt S ≤ a * 2 ^ ((sc (wt S)) : ℕ) := fun S => by
    have := (h_step_1599 S).2; simp only [aux_sym_7575] at this; omega
  refine ⟨Σ l : Fin (j + 1), aux_sym_2813 l, inferInstance, fun S i => ⟨sc (wt S), h_step_10491 (sc (wt S)) S i⟩,
    fun q => cl q.1 q.2, ?card, ?h_step_44080, ?aux_sym_3630⟩
  case card =>
    rw [Fintype.card_sigma]
    have hg : ∑ l : Fin (j + 1), 2 ^ (l : ℕ) + 1 = 2 ^ (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun l => 2 ^ l)]
      have := geom_sum_mul_add 1 (j + 1)
      norm_num at this
      exact this
    calc ∑ l, card (aux_sym_2813 l) ≤ ∑ l : Fin (j + 1), c * (j + 1) * a * 2 ^ (l : ℕ) := by
          gcongr with l
          calc card (aux_sym_2813 l) ≤ _ := hcard l
            _ ≤ c * (j + 1) * (a * 2 ^ (l : ℕ)) := by gcongr; omega
            _ = _ := by ring
      _ = c * (j + 1) * a * ∑ l : Fin (j + 1), 2 ^ (l : ℕ) := by rw [Finset.mul_sum]
      _ ≤ c * (j + 1) * a * 2 ^ (j + 1) := by gcongr; omega
      _ = 2 * c * ((j + 1) * (2 ^ j * a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 ^ j * a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case aux_sym_3630 =>
    intro S d
    show card D * #{i | S i = 1 ∧ cl (sc (wt S)) (h_step_10491 (sc (wt S)) S i) = d} ≤ _
    have h1 : #{i | S i = 1 ∧ cl (sc (wt S)) (h_step_10491 (sc (wt S)) S i) = d} ≤ #{p | cl (sc (wt S)) p = d} := by
      refine Finset.card_le_card_of_injOn (fun i => h_step_10491 (sc (wt S)) S i) ?_ ?_
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
        exact hi.2
      · intro i hi i' hi' e
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
        exact hinj _ S (aux_sym_8976 S) hi.1 hi'.1 e
    have h3 := aux_le_lem_2402 (h_step_1599 S).1
    calc card D * #{i | S i = 1 ∧ cl (sc (wt S)) (h_step_10491 (sc (wt S)) S i) = d}
        ≤ card D * #{p | cl (sc (wt S)) p = d} := Nat.mul_le_mul_left _ h1
      _ ≤ card (aux_sym_2813 (sc (wt S))) + card D := aux_sym_446 _ d
      _ ≤ c * (j - (sc (wt S) : ℕ) + 1) * (a * 2 ^ ((sc (wt S)) : ℕ)) + a := add_le_add (hcard _) hD
      _ ≤ c * (j + 1) * (2 * wt S + a) + (j + 1) * (2 * wt S + a) := by
          gcongr
          · omega
          · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      _ = (c + 1) * ((j + 1) * (2 * wt S + a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 * wt S + a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case h_step_44080 =>
    refine ⟨fun S _ i hi i' hi' e => hinj _ S (aux_sym_8976 S) hi hi' (eq_of_heq (Sigma.mk.inj_iff.1 e).2), ?_⟩
    set M := (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) with hM
    have hM1 : card J + k + 3 ≤ 4 * M := by
      have e0 : 1 ≤ 2 ^ j * a := le_trans ha (Nat.le_mul_of_pos_left _ (by positivity))
      have e1 : 2 ^ j * a ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e2 : card Kv + k + j + 1 ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have aux_sym_7858 : 2 ^ j * a * (card Kv + k + j + 1) ≤ M := by
        rw [hM, show (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) =
          (j + 1) * (2 ^ j * a * (card Kv + k + j + 1)) by ring]
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h_step_52973 : ∀ q : J ⊕ (J ⊕ (Σ l : Fin (j + 1), aux_sym_2813 l)) × Kv,
        aux_sym_9419 fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), aux_sym_2813 l)) × Kv → F => x q := fun q => ⟨q, id, fun _ => rfl⟩
    have aux_sym_5944 : ∀ l : Fin (j + 1), aux_sym_5976 (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), aux_sym_2813 l)) × Kv → F =>
        aux_sym_294 (∀ (p : aux_sym_2813 l) (aux_sym_2730 : Kv), x (.inr (.inr ⟨l, p⟩, aux_sym_2730)) = 0) := fun l => by
      refine aux_lem_18852 (card_lem_107 fun p => card_lem_107 fun aux_sym_2730 => aux_sym_8141 (h_step_52973 (.inr (.inr ⟨l, p⟩, aux_sym_2730)))
        (h_step_52973 (.inr (.inr ⟨l, p⟩, aux_sym_2730))) (h_step_52973 (.inr (.inr ⟨l, p⟩, aux_sym_2730))) (fun b _ _ => b = 0)) ?_
      calc card (aux_sym_2813 l) * (card Kv * 1) ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by
            refine Nat.mul_le_mul ((hcard l).trans ?_) (by omega)
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (aux_sym_8854 l)
        _ = c * M := by rw [hM]; ring
    have hF : ∀ l : Fin (j + 1), aux_sym_5976 (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), aux_sym_2813 l)) × Kv → F =>
        aux_sym_294 (wt (fun i => x (.inl i)) ≤ a * 2 ^ (l : ℕ) ∧ ∀ (p : aux_sym_2813 l) (aux_sym_2730 : Kv),
          x (.inr (.inr ⟨l, p⟩, aux_sym_2730)) = ∑ i, aux_sym_294 (x (.inl i) = 1 ∧ h_step_10491 l (fun i => x (.inl i)) i = p) *
            x (.inr (.inl i, aux_sym_2730))) := fun l => by
      refine aux_lem_18852 (aux_lem_20789 (hpc l) (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) ?_
      rw [aux_sym_5406 l]
      calc c * (j - (l : ℕ) + 1) * (2 ^ j * a) * (card Kv + k + (j - (l : ℕ)) + 1)
          ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by gcongr <;> omega
        _ = c * M := by rw [hM]; ring
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have h5 := Nat.one_le_two_pow (n := k)
    have hw1 : card J < 2 ^ (k + 2) := by omega
    have aux_sym_5848 : ∀ l : Fin (j + 1), aux_sym_7575 a ((l : ℕ) + 1) < 2 ^ (k + 2) := fun l => by
      have := aux_sym_8854 l; simp only [aux_sym_7575]; omega
    have hw0 : ∀ l : Fin (j + 1), aux_sym_7575 a l < 2 ^ (k + 2) := fun l =>
      lt_of_le_of_lt (aux_mono_lem_29 a (Nat.le_succ _)) (aux_sym_5848 l)
    have hT := fun l : Fin (j + 1) => aux_lem_18852 (card_lt_lem_5 (w := k + 2) (n := aux_sym_7575 a ((l : ℕ) + 1)) Sum.inl
      (card_lt_lem_5 (w := k + 2) (n := aux_sym_7575 a l) Sum.inl (aux_sym_5944 l) (hF l) hw1 (hw0 l)) (aux_sym_5944 l) hw1 (aux_sym_5848 l))
      (s' := (210 * c + 88000) * M) (by
        have e : (210 * c + 88000) * M = 210 * (c * M) + 88000 * M := by ring
        rw [e]; omega)
    refine aux_sym_5976.mono (card_prod_lem_3 hT) (le_of_eq (by rw [Fintype.card_fin, hM]; ring)) fun x => ?_
    have hS := h_step_1599 (fun i => x (.inl i))
    refine (Finset.prod_congr rfl (g := fun l : Fin (j + 1) => (aux_sym_294 (∀ (p : aux_sym_2813 l) (aux_sym_2730 : Kv),
        x (.inr (.inr ⟨l, p⟩, aux_sym_2730)) = aux_sym_864 (fun i => x (.inl i))
          (fun i => (⟨sc (wt fun i => x (.inl i)), h_step_10491 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
            Σ l : Fin (j + 1), aux_sym_2813 l)) (fun i => x (.inr (.inl i, aux_sym_2730))) ⟨l, p⟩) : aux_sym_7418)) fun l _ => ?_).trans ?_
    · by_cases hl : sc (wt fun i => x (.inl i)) = l
      · subst hl
        rw [ite_eq_left hS.2, ite_eq_right (not_lt.2 hS.1)]
        congr 1
        apply propext
        simp only [aux_sym_8976 (fun i => x (.inl i)), true_and, aux_sym_864, Sigma.mk.inj_iff, heq_eq_eq]
      · have hz : ∀ (p : aux_sym_2813 l) (aux_sym_2730 : Kv), aux_sym_864 (fun i => x (.inl i))
            (fun i => (⟨sc (wt fun i => x (.inl i)), h_step_10491 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
              Σ l : Fin (j + 1), aux_sym_2813 l)) (fun i => x (.inr (.inl i, aux_sym_2730))) ⟨l, p⟩ = 0 :=
          fun p aux_sym_2730 => aux_eq_zero_lem_360 fun i _ e => hl (congrArg Sigma.fst e)
        simp only [hz]
        by_cases h1 : wt (fun i => x (.inl i)) < aux_sym_7575 a ((l : ℕ) + 1)
        · rw [ite_eq_left h1, ite_eq_left (not_le.1 fun h => hl ((aux_sym_9897 _ (hwt _) l).1 ⟨h, h1⟩))]
        · rw [ite_eq_right h1]
    · rw [← prod_eq_lem_133]
      congr 1
      apply propext
      simp only [true_and, Sigma.forall]

end AuxNs1185
end
end aux_sym_4249.AuxNs385
