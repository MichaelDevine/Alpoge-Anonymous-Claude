module

public import Proofs.Finset.FinsetCardSum40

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
variable {ι κ J AuxStruct224 Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype AuxStruct224] [Fintype Kv] {s s' : ℕ}
def aux_sym_178 (u f : F) : aux_sym_7418 := if u = 1 then aux_sym_294 (f = 1) else if f = 1 then -1 else 1
lemma aux_eq_zero_lem_313 {α : Type} {P : α → Prop} {f : α → α} {W : α → aux_sym_7418} (e : ∀ a, f (f a) = a) (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * aux_sym_294 (P a) + W (f a) * aux_sym_294 (P (f a)) = 0 := by
  rw [propext (⟨fun o => e a ▸ h _ o, h a⟩ : P (f a) ↔ P a)]
  by_cases q : P a <;> simp [q, w]
lemma sum_lem_179 {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → aux_sym_7418} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * aux_sym_294 (p b) = aux_sym_294 q := by
  simp only [h, ← aux_eq_lem_2442, mul_left_comm (W _), sum_eq_lem_921, w, one_mul]
lemma card_sum_le_lem_9 {k : ℕ} (aux_sym_5952 : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → aux_sym_7418)
    (r : J × ((Unit ⊕ AuxStruct224) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    aux_sym_5976 (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, AuxNs5954 (L x)) ∧ ∀ x : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F,
      aux_sym_7730 x = ∑ a, L (Sum.elim x a) * AuxNs288 fun i => Sum.elim x a (r i) := by
  obtain ⟨e, e0⟩ : ∃ e : J ↪ (Fin (k + 1) → F), ∀ j, e j 0 = 0 := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin k → F) (by simpa using aux_sym_5952)
    exact ⟨⟨fun j => Fin.cons 0 (e j), (Fin.cons_right_injective _).comp e.injective⟩, fun _ => rfl⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, _, fun y => y.2.elim (fun t => .inl (y.1, .inl (t.map (fun _ => true) id)))
    fun t => .inr (y.1, t), by simp [mul_add, add_assoc], aux_lem_18852 (aux_sym_5976.mul (card_prod_lem_3 fun j => aux_sym_5976.val (.aux_sym_353 (.inr (j, .inr (false, 0))))
      (.aux_sym_353 (.inr (j, .inr (true, 0)))) (.aux_sym_353 (.inr (j, .inr (true, 0)))) fun u v _ => aux_sym_178 0 (u + v)) (card_lem_107 fun j => aux_lem_26413 (card_lem_107 fun t => aux_sym_8141 (.aux_sym_353 (.inr (j, .inl t)))
      (.aux_sym_353 (.inl (j, .inl (.inl true)))) (.aux_sym_353 (.inl (j, .inr t))) fun u a v => u = a * v) (card_lem_107 fun t : Bool × _ =>
      aux_sym_8141 (.aux_sym_353 (.inr (j, .inr t))) (.aux_sym_353 (.inl (j, .inl (.inl true)))) (.aux_sym_353 (.inl (j, .inl (.inl false)))) fun u a r =>
      (a = 0 → u = 0) ∧ (a = 1 → decide (r = 1) = t.1 → u = e j t.2)))) (by simp; linarith),
    fun _ => (AuxNs5954.aux_decl_100 fun _ => by unfold aux_sym_178; h_step_20072).mul (AuxNs5954.aux_sym_294 _), fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, AuxNs288, mul_assoc, aux_eq_lem_2442, aux_sym_7730, Sum.forall, Sum.map_inl, Sum.map_inr, id, forall_const, Prod.forall]
  generalize hc : (fun j k => x (j, .inl k)) = c
  simp only [congrFun₂ hc]
  have aux_sym_8154 : ∀ i j, decide (c i (.inl false) = 1) = decide (c j (.inl false) = 1) ↔ c i (.inl false) = c j (.inl false) :=
    fun i j => by generalize c i _ = p, c j _ = q; revert p q; decide
  have ac := fun j => aux_sym_5877 (c j (.inl true))
  by_cases q : ∀ i, c i (.inl true) = 1 → ∃ j, auxDef_73 c i j ∧ c i (.inl false) ≠ c j (.inl false)
  · choose! μ hμ using q
    refine (sum_lem_179 (fun y => c y.1 (.inl true) * y.2.elim (fun t => x (y.1, .inr t)) fun t =>
      e (if decide (c y.1 (.inl false) = 1) = t.1 then y.1 else μ y.1) t.2) (by simp [e0, aux_sym_178]) fun a => ⟨?_, ?_⟩).symm
    · rintro ⟨h1, h2⟩
      have m := fun i j (m : auxDef_73 c i j) => h2 i j ⟨m.1.trans m.2.1.symm, m.2.2⟩
      have u : ∀ i j, auxDef_73 c i j → c i (.inl false) = c j (.inl false) → i = j := fun i j o r => e.injective (funext fun t =>
        (((h1 i).2 _ t).2 o.1 rfl).symm.trans (((m i j o).2 _ t).trans (((h1 j).2 _ t).2 o.2.1 (by rw [r]))))
      refine ⟨funext ?_, fun i o => ⟨_, (hμ i o).1, (hμ i o).2, fun j p => or_iff_not_imp_left.2 fun n =>
        (u _ _ ⟨(hμ i o).1.2.1, p.2.1, fun t => ((hμ i o).1.2.2 t).symm.trans (p.2.2 t)⟩ ?_).symm⟩, fun i j o t => by
        simpa [(h1 _).1, o.1, o.2.1] using (m i j o).1 t⟩
      · rintro ⟨j, t | ⟨b, t⟩⟩
        · exact (h1 j).1 t
        rcases ac j with o | o
        · simp [o, ((h1 j).2 b t).1 o]
        simp only [o, one_mul, Sum.elim_inr]; split_ifs with r
        · exact ((h1 j).2 b t).2 o r
        · exact ((m _ _ (hμ j o).1).2 b t).trans (((h1 _).2 b t).2 (hμ j o).1.2.1 (by have := mt (aux_sym_8154 _ _).1 (hμ j o).2; grind))
      · have := mt (aux_sym_8154 _ _).1 (hμ i o).2; have := mt (aux_sym_8154 _ _).1 (mt (u i j p) (Ne.symm n))
        exact (aux_sym_8154 _ _).1 (by grind)
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨fun j => ⟨fun _ => rfl, fun b t => ⟨fun o => by simp [o], fun o r => by simp [o, r]⟩⟩, fun i j o => ?_⟩
      rcases ac i with r | r
      · simp [← o.1, r]
      have m : auxDef_73 c i j := ⟨r, o.1 ▸ r, o.2⟩
      refine ⟨fun t => by simp [o.1, h2 i j m], fun b t => ?_⟩
      obtain ⟨l, l1, aux_sym_1247, aux_sym_2187⟩ := h1 i r
      rcases aux_sym_2187 j m with rfl | rfl
      · rfl
      have a1 := (aux_sym_2187 _ (hμ i r).1).resolve_left fun p => (hμ i r).2 (by rw [p])
      have a2 := (aux_sym_2187 (μ j) ⟨r, (hμ j m.2.1).1.2.1, fun t => (o.2 t).trans ((hμ j m.2.1).1.2.2 t)⟩).resolve_right
        fun p => (hμ j m.2.1).2 (by rw [p])
      have := mt (aux_sym_8154 _ _).1 aux_sym_1247
      simp only [o.1, a1, a2, Sum.elim_inr]; congr 2; grind
  rw [aux_sym_7818 fun o => q fun i r => (o.1 i r).imp fun _ o => ⟨o.1, o.2.1⟩]
  push Not at q
  obtain ⟨i, aux_sym_7635, aux_sym_4725⟩ := q
  let δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F := fun y => aux_sym_294 (auxDef_73 c i y.1 ∧ y.2 = .inr (!decide (c i (.inl false) = 1), 0))
  have aux_sym_4684 : ∀ a, a + δ + δ = a := fun a => by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
  refine (sum_ninvolution (· + δ) (aux_eq_zero_lem_313 aux_sym_4684 ?_ fun a ⟨h1, h2⟩ => ?_) (fun a _ o => by
    simpa [δ, auxDef_73, aux_sym_7635] using congrFun o (i, .inr (!decide (c i (.inl false) = 1), 0))) (fun _ => mem_univ _) aux_sym_4684).symm
  swap
  · have u : ∀ j, auxDef_73 c i j ↔ j = i := fun j => ⟨fun o => e.injective (funext fun t => (((h1 j).2 _ t).2 o.2.1
      (by rw [aux_sym_4725 j o])).symm.trans (((h2 i j ⟨o.1.trans o.2.1.symm, o.2.2⟩).2 _ t).symm.trans (((h1 i).2 _ t).2 o.1 rfl))),
      by rintro rfl; exact ⟨aux_sym_7635, aux_sym_7635, fun _ => rfl⟩⟩
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
    refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => by simp [δ, u, (mem_erase.1 hj).1])
    simp only [Pi.add_apply, δ, u]
    cases decide (c i (.inl false) = 1) <;> rcases aux_sym_5877 (a (i, .inr (false, 0))) with p | p <;>
      rcases aux_sym_5877 (a (i, .inr (true, 0))) with q | q <;> simp [p, q, aux_sym_178, CharTwo.add_self_eq_zero]
  refine fun a ⟨h1, h2⟩ => ⟨fun j => ⟨fun t => by simp [δ, (h1 j).1], fun b t => ⟨fun o => ?_, fun o r => ?_⟩⟩, fun j l o => ?_⟩
  · simp [δ, auxDef_73, o, ((h1 j).2 b t).1 o]
  · rw [Pi.add_apply, ((h1 j).2 b t).2 o r, add_eq_left]
    exact aux_sym_7818 fun p => by have := (aux_sym_8154 _ _).2 (aux_sym_4725 j p.1); grind
  · simp only [Pi.add_apply, δ, auxDef_73, o.1, o.2, (h2 j l o).1, (h2 j l o).2, implies_true, and_self]
lemma card_sum_le_lem_64 {k : ℕ} (aux_sym_5952 : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → aux_sym_7418)
    (r : J × ((Unit ⊕ AuxStruct224) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    aux_sym_5976 (card J * (card Kv + 2 * k + 3)) L ∧ ∀ x : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F,
      aux_sym_7730 x = ∑ a, L (Sum.elim x a) * AuxNs288 fun i => Sum.elim x a (r i) :=
  let ⟨A, i, L, r, h1, h2, _, h3⟩ := card_sum_le_lem_9 aux_sym_5952
  ⟨A, i, L, r, h1, h2, h3⟩

lemma card_lem_135 {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    aux_sym_5976 (1000 * card J * (card AuxStruct224 + card Kv + 1) * (σ + 1) ^ 2) (AuxNs288 (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv)) :=
  aux_lem_33111 (aux_lem_30474 _ J AuxStruct224 Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h (fun _ _ => .aux_sym_353 _)
    fun _ _ => .aux_sym_353 _) fun x => by simp only [AuxNs288, funext_iff]
variable {N k τ v b : ℕ}
lemma of_card_lem_8 (aux_sym_5952 : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card AuxStruct224 + card Kv + 2 * k + 4 ≤ b) :
    aux_sym_5976 (1002 * (N * b * (k + 1) ^ 2)) (aux_sym_7730 (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv)) := by
  obtain ⟨A, _, L, ρ, a1, a2, a3⟩ := card_sum_le_lem_64 (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv) (k := k) (by omega)
  have := (card J).zero_le
  have := (Nat.mul_le_mul aux_sym_5952 (show card Kv + 2 * k + 3 ≤ b by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos k.succ_pos 2))
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 (a2.mul (aux_lem_18852 (s' := 1000 * N * b * (k + 1) ^ 2) (aux_lem_20789 (card_lem_135 (aux_sym_5952.trans hN)) ρ)
    (by gcongr; simp; omega)))) (by linarith)) a3

def AuxNs1204 {n h : ℕ} (aux_sym_10871 : Fin h → Kv) (z : Bool × Fin n × Kv → F) : aux_sym_7418 :=
  aux_sym_294 (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => aux_sym_8261 fun b => z (false, q, aux_sym_10871 b)) p, i))
lemma sum_eq_lem_336 {n h : ℕ} (aux_sym_10871 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → aux_sym_7418)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, aux_sym_9419 (r · i)) ∧
    aux_sym_5976 (n * (5 * (h + τ) + 3)) L ∧ (∀ x, AuxNs5954 (L x)) ∧
    ∀ z, AuxNs1204 (n := n + 1) aux_sym_10871 z = ∑ a, L (Sum.elim z a) * aux_sym_7730 (r (Sum.elim z a)) := by
  refine ⟨_, fun x y => y.2.elim (Sum.elim (fun b => cond (b || y.1.1) 1 0) fun t => cond y.1.1 (x (.inr (y.1.2, t)))
    (aux_sym_7789 τ y.1.2 t)) fun i => x (.inl (y.1.1, y.1.2, i)), ?_, aux_lem_18852 (card_lem_107 fun p : Fin n => aux_sym_5976.aux_lem_453
    (fun b => .aux_sym_353 (.inl (true, p.castSucc, aux_sym_10871 b))) (fun b => .aux_sym_353 (.inl (true, p.succ, aux_sym_10871 b)))
    (fun b => .aux_sym_353 (.inr (p.castSucc, b))) fun b => .aux_sym_353 (.inr (p.succ, b))) (by simp), fun _ => AuxNs5954.aux_sym_294 _, fun z => ?_⟩
  · rintro ⟨⟨_ | _, p⟩, (_ | _) | _⟩ <;> first | exact .aux_sym_353 _ | exact .const _
  have h_step_17930 : ∀ p : Fin (n + 1), aux_sym_8261 (aux_sym_7789 τ p) = p := fun p => aux_sym_845 (p.2.trans_le hn)
  have aux_sym_6371 : ∀ p q : Fin (n + 1), (∀ t, aux_sym_7789 τ p t = aux_sym_7789 τ q t) ↔ p = q := fun p q =>
    ⟨fun e => Fin.ext (by rw [← h_step_17930, funext e, h_step_17930]), fun e _ => e ▸ rfl⟩
  have lex : ∀ (f : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))), σ = Tuple.sort f ↔ ∀ p : Fin n,
      f (σ p.castSucc) * 2 ^ τ + σ p.castSucc < f (σ p.succ) * 2 ^ τ + σ p.succ := fun f σ => by
    rw [Tuple.eq_sort_iff', Fin.strictMono_iff_lt_succ]
    refine forall_congr' fun p => Prod.Lex.toLex_lt_toLex.trans ?_
    generalize σ p.castSucc = u, σ p.succ = v
    have := u.2; have := v.2
    rcases lt_trichotomy (f u) (f v) with o | o | o
    · simp [o]; nlinarith
    · simp [o]
    · simp [o.ne', o.not_gt]; nlinarith
  simp only [AuxNs1204, aux_sym_7730, aux_eq_lem_2442, Sum.elim_inl, Sum.elim_inr, aux_sym_1152, auxDef_73, Bool.true_or, Bool.false_or, cond_true, true_and,
    forall_const]
  refine (AuxNs385.ZmodFinsetNs5.sum_eq_lem_914 (fun y => aux_sym_7789 τ (Tuple.sort (fun q => aux_sym_8261 fun b => z (false, q, aux_sym_10871 b)) y.1) y.2) fun a =>
    ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩).symm
  · choose σ s1 s2 using fun p => show ∃ q : Fin (n + 1), (∀ t, a (p, t) = aux_sym_7789 τ q t) ∧ ∀ p', (∀ t, a (p, t) = a (p', t)) → p' = p from by
      obtain ⟨⟨_ | _, q⟩, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := h2 (true, p)
      exacts [⟨q, aux_sym_9003, fun p' e => by simpa using aux_sym_2337 (true, p') e⟩, absurd rfl aux_sym_6212]
    have e := fun p => h3 (true, p) (false, σ p) (s1 p)
    rw [← (lex _ (.ofBijective σ (Finite.injective_iff_bijective.1 fun p q o => s2 q p fun t => by rw [s1, s1, o]))).2
      (by simpa only [s1, e, h_step_17930, Equiv.ofBijective_apply] using h1)]
    exact ⟨funext fun y => s1 _ _, e⟩
  · generalize hσ : Tuple.sort (α := ℕ) _ = σ at h1 h2
    subst h1
    refine ⟨by simpa only [h2, h_step_17930] using (lex _ σ).1 hσ.symm, ?_, ?_⟩
    · rintro ⟨_ | _, p⟩
      · exact ⟨(true, σ.symm p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [aux_sym_6371, eq_comm (a := p), σ.eq_symm_apply]⟩
      · exact ⟨(false, σ p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [aux_sym_6371, eq_comm (a := q)]⟩
    · rintro ⟨_ | _, p⟩ ⟨_ | _, q⟩ <;> simp +contextual [aux_sym_6371, h2]
lemma sum_eq_lem_630 {n h : ℕ} (aux_sym_10871 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → aux_sym_7418)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, aux_sym_9419 (r · i)) ∧
    aux_sym_5976 (n * (5 * (h + τ) + 3)) L ∧ ∀ z, AuxNs1204 (n := n + 1) aux_sym_10871 z = ∑ a, L (Sum.elim z a) * aux_sym_7730 (r (Sum.elim z a)) :=
  let ⟨L, r, h1, h2, _, h3⟩ := sum_eq_lem_336 aux_sym_10871 hn
  ⟨L, r, h1, h2, h3⟩

end
end aux_sym_4249.AuxNs385
