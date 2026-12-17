module
public import Proofs.Finset.FinsetCardOptionLe2
public import Proofs.Finset.FinsetCardOptionDefs5

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aux_sym_209

def AuxNs4318 {ι κ : Type} (AuxStruct77 : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → aux_sym_7418, auxDef_9346 s Φ ∧ ∀ x, AuxStruct77 x → ∀ b, Φ (Sum.elim x b) = aux_sym_294 (b = g x)

variable {ι κ μ : Type} {AuxStruct77 : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma aux_sym_6047.on (h : aux_sym_6047 s a) : AuxNs4318 AuxStruct77 s a := by
  exact ⟨_, h, fun _ _ _ => rfl⟩

lemma AuxNs4318.le {a' : (ι → F) → κ → F} (h : AuxNs4318 AuxStruct77 s a) (hs : s ≤ s') (e : ∀ x, AuxStruct77 x → a' x = a x) :
    AuxNs4318 AuxStruct77 s' a' := by
  obtain ⟨Φ, hΦ, he⟩ := h
  exact ⟨Φ, aux_lem_18852 hΦ hs, fun x hx b => by rw [he x hx, e x hx]⟩

lemma AuxNs4318.ext (h : AuxNs4318 AuxStruct77 s a) {Ψ : (κ ⊕ μ → F) → aux_sym_7418} (h' : auxDef_9346 s' Ψ)
    (e : ∀ x, AuxStruct77 x → ∀ b, Ψ (Sum.elim (a x) b) = aux_sym_294 (b = g x)) :
    AuxNs4318 AuxStruct77 (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  refine ⟨fun y => Φ (fun i => y (Sum.map id Sum.inl i)) * Ψ (fun j => y (.inr j)),
    aux_sym_5976.mul (aux_lem_20789 hΦ _) (aux_lem_20789 h' _), fun x hx c => ?_⟩
  have h1 : (fun i => Sum.elim x c (Sum.map id Sum.inl i)) = Sum.elim x fun k => c (.inl k) := by
    funext i; cases i <;> rfl
  have hc : c = Sum.elim (fun k => c (.inl k)) fun m => c (.inr m) := (Sum.elim_comp_inl_inr c).symm
  simp only [h1, he x hx]
  by_cases h2 : (fun k => c (.inl k)) = a x
  · rw [aux_eq_lem_2840 h2, one_mul]
    conv_lhs => rw [show (fun j => Sum.elim x c (Sum.inr j)) = c from rfl, hc, h2, e x hx]
    conv_rhs => rw [hc, h2]
    exact aux_eq_lem_4920 ⟨fun h => by rw [h], fun h => funext fun m => congrFun h (.inr m)⟩
  · rw [aux_sym_7818 h2, zero_mul, aux_sym_7818]
    rintro rfl; exact h2 rfl

lemma AuxNs4318.aux_lem_28680 (h : AuxNs4318 AuxStruct77 s a) {f : (κ → F) → μ → F} (h' : aux_sym_6047 s' f) (e : ∀ x, AuxStruct77 x → g x = f (a x)) :
    AuxNs4318 AuxStruct77 (s + s') fun x => Sum.elim (a x) (g x) := by
  exact h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma AuxNs4318.proj [Fintype κ] [Fintype μ] (h : AuxNs4318 AuxStruct77 s a) (r : μ → κ) :
    AuxNs4318 AuxStruct77 (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := card_sum_lem_7 (B := κ) (aux_sym_5976.mul (aux_lem_20789 hΦ (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr))
    (card_eq_lem_35 (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun z k => z (.inr (r k)))
      (fun _ => aux_sym_9419.aux_sym_353 _) (fun _ => aux_sym_9419.aux_sym_353 _)))
  refine ⟨_, H, fun x hx c => ?_⟩
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (sum_eq_lem_921 (a x) fun b => (aux_sym_294 (c = fun k => b (r k)) : aux_sym_7418))
  have h1 : (fun i => Sum.elim (Sum.elim x c) b (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
      Sum.elim x b := by funext i; cases i <;> rfl
  simp only [h1, he x hx b]; rfl

lemma AuxNs4318.aux_sym_5799 {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : AuxNs4318 AuxStruct77 s a)
    (aux_sym_5119 : (κ → F) → Q → K → F) (aux_sym_5284 : (κ → F) → D → K → F) (aux_sym_10892 : (κ → F) → D → V → F)
    (lq : ∀ j k, aux_sym_9419 (aux_sym_5119 · j k)) (ld : ∀ j k, aux_sym_9419 (aux_sym_5284 · j k)) (lv : ∀ j k, aux_sym_9419 (aux_sym_10892 · j k))
    {key : Z → K → F} (h_step_2030 : key.Injective) (val : (ι → F) → Z → V → F) (aux_sym_3395 : (ι → F) → Q → Z)
    (aux_sym_1289 : (ι → F) → D → Z) (e1 : ∀ x, AuxStruct77 x → ∀ j, aux_sym_5119 (a x) j = key (aux_sym_3395 x j))
    (e2 : ∀ x, AuxStruct77 x → ∀ j, aux_sym_5284 (a x) j = key (aux_sym_1289 x j) ∧ aux_sym_10892 (a x) j = val x (aux_sym_1289 x j))
    (aux_sym_7858 : ∀ x, AuxStruct77 x → ∀ j, ∃ d, aux_sym_1289 x d = aux_sym_3395 x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    AuxNs4318 AuxStruct77 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (aux_sym_3395 x p.1) p.2 := by
  classical
  refine h.ext (Ψ := fun y => aux_sym_294 (∀ j j' : Q ⊕ D,
      Sum.elim (aux_sym_5119 fun i => y (.inl i)) (aux_sym_5284 fun i => y (.inl i)) j =
        Sum.elim (aux_sym_5119 fun i => y (.inl i)) (aux_sym_5284 fun i => y (.inl i)) j' →
      Sum.elim (fun (aux_sym_4775 : Q) v => y (.inr (aux_sym_4775, v))) (aux_sym_10892 fun i => y (.inl i)) j =
        Sum.elim (fun (aux_sym_4775 : Q) v => y (.inr (aux_sym_4775, v))) (aux_sym_10892 fun i => y (.inl i)) j')) ?_ ?_
  · refine aux_lem_18852 (aux_lem_30474 _ (Q ⊕ D) K V σ _ _ (by rw [Fintype.card_sum]; omega) ?_ ?_) ?_
    · rintro (j | j) k
      · exact (lq j k).aux_sym_9758 _
      · exact (ld j k).aux_sym_9758 _
    · rintro (j | j) k
      · exact aux_sym_9419.aux_sym_353 _
      · exact (lv j k).aux_sym_9758 _
    · rw [Fintype.card_sum]
      calc 1000 * (card Q + card D) * (card K + card V + 1) * (σ + 1) ^ 2
          ≤ q * N * q * q ^ 2 := by gcongr
        _ = N * q ^ 4 := by ring
  · intro x hx b
    have hz : ∀ j : Q ⊕ D, Sum.elim (aux_sym_5119 (a x)) (aux_sym_5284 (a x)) j = key (Sum.elim (aux_sym_3395 x) (aux_sym_1289 x) j) := by
      rintro (j | j)
      · exact e1 x hx j
      · exact (e2 x hx j).1
    apply aux_eq_lem_4920
    simp only [Sum.elim_inl, Sum.elim_inr, hz, h_step_2030.eq_iff]
    constructor
    · intro H
      funext ⟨j, v⟩
      obtain ⟨d, hd⟩ := aux_sym_7858 x hx j
      have := congrFun (H (.inl j) (.inr d) (by simp [hd])) v
      simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx d).2] at this
      rw [this, hd]
    · rintro rfl (j | j) (j' | j') h_step_34372 <;>
        simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx _).2] at h_step_34372 ⊢ <;> rw [h_step_34372]

lemma AuxNs4318.aux_decl_172 [Fintype μ] (h : AuxNs4318 AuxStruct77 s g) (hG : aux_sym_6047 s' fun x (_ : Unit) => aux_sym_294 (AuxStruct77 x)) :
    aux_sym_6047 (1 + (s' + (10 * s + 10 * card μ))) fun x k => aux_sym_294 (AuxStruct77 x) * g x k := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := aux_sym_6047.use (hG.aux_sym_9758 (Sum.inl : ι → ι ⊕ μ))
    (aux_eq_lem_4352 (b := fun z : (ι ⊕ μ) ⊕ Unit → F => z (.inr ())) (aux_sym_9419.aux_sym_353 _) (aux_lem_20789 hΦ Sum.inl)
      (card_eq_lem_35 (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun _ _ => 0) (fun _ => aux_sym_9419.aux_sym_353 _)
        (fun _ => aux_sym_9419.const _)))
  refine aux_lem_33111 (aux_lem_18852 H (by simp)) fun y => ?_
  have hy : y = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := (Sum.elim_comp_inl_inr y).symm
  by_cases hg : AuxStruct77 fun i => y (.inl i)
  · simp only [Sum.elim_inr, Sum.elim_inl, aux_eq_lem_2840 hg, ↓reduceIte, one_mul]
    conv_rhs => rw [hy]
    rw [he _ hg]
  · simp only [Sum.elim_inr, Sum.elim_inl, aux_sym_7818 hg, zero_mul]
    rfl

lemma aux_sym_6047.card_le_lem_130 {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, aux_sym_9419 (act · j))
    (aux_sym_5952 : card J < 2 ^ w) : aux_sym_6047 (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => aux_sym_294 (wt (act x) ≤ n) := by
  have hct : ∀ x t, aux_sym_1771 (act x · = 1) t < 2 ^ w := fun x t =>
    (Finset.card_le_univ _).trans_lt (by simpa using aux_sym_5952)
  have hwt : ∀ x, wt (act x) ≤ card J := fun x => (Finset.card_le_univ _).trans (by simp)
  have H := card_lem_40 (B := Fin (card J + 1) × Fin w)
    (p := fun z : (ι ⊕ Unit) ⊕ (Fin (card J + 1) × Fin w) → F => (∀ t, aux_sym_8261 (fun i => z (.inr (t, i))) = aux_sym_1771 (act (fun i => z (.inl (.inl i))) · = 1) t) ∧
      (z (.inl (.inr ())) = 1 ↔ aux_sym_8261 (fun i => z (.inr (Fin.last _, i))) < aux_sym_8261 (aux_sym_7789 w (min n (card J))) ∨
        aux_sym_8261 (fun i => z (.inr (Fin.last _, i))) = aux_sym_8261 (aux_sym_7789 w (min n (card J))) ∧ (1 : F) = 1))
    (aux_lem_26413 (card_eq_lem_134 (fun j => (ha j).aux_sym_9758 _) fun _ _ => aux_sym_9419.aux_sym_353 _)
      (ZmodFinsetNs5.aux_iff_lem_1013 w (fun _ => aux_sym_9419.aux_sym_353 _) (fun _ => aux_sym_9419.const _) (aux_sym_9419.const _) (aux_sym_9419.aux_sym_353 _)))
    (fun (y : ι ⊕ Unit → F) aux_sym_1530 => aux_sym_7789 w (aux_sym_1771 (act (fun i => y (.inl i)) · = 1) aux_sym_1530.1) aux_sym_1530.2)
    (q := fun y : ι ⊕ Unit → F => (fun k => y (.inr k)) = fun _ => aux_sym_294 (wt (act fun i => y (.inl i)) ≤ n)) ?_
  · refine aux_lem_18852 H ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · intro y b
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hb : (∀ t, aux_sym_8261 (fun i => b (t, i)) = aux_sym_1771 (act (fun i => y (.inl i)) · = 1) t) ↔
        b = fun aux_sym_1530 => aux_sym_7789 w (aux_sym_1771 (act (fun i => y (.inl i)) · = 1) aux_sym_1530.1) aux_sym_1530.2 := by
      constructor
      · intro H; funext ⟨t, i⟩; rw [← aux_sym_4108 (H t)]
      · rintro rfl t; exact aux_sym_845 (hct (fun i => y (.inl i)) t)
    rw [← hb]
    refine and_congr_right fun H => ?_
    have hl : aux_sym_8261 (fun i => b (Fin.last _, i)) = wt (act fun i => y (.inl i)) := by
      rw [H, Fin.val_last, card_eq_lem_85]; unfold wt; convert rfl
    have key : wt (act fun i => y (.inl i)) < min n (card J) ∨ wt (act fun i => y (.inl i)) = min n (card J) ↔
        wt (act fun i => y (.inl i)) ≤ n := by have := hwt (fun i => y (.inl i)); omega
    simp only [hl, aux_sym_845 ((min_le_right _ _).trans_lt aux_sym_5952), and_true, key]
    constructor
    · intro h2; funext u; cases u
      by_cases hp : wt (act fun i => y (.inl i)) ≤ n
      · rw [aux_eq_lem_2840 hp]; exact h2.mpr hp
      · rw [aux_sym_7818 hp]
        rcases aux_sym_5877 (y (.inr ())) with h0 | h0
        · exact h0
        · exact absurd (h2.mp h0) hp
    · intro h2
      rw [show y (.inr ()) = _ from congrFun h2 (), aux_sym_9302]

lemma aux_sym_6047.aux_decl_173 [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {aux_sym_5829 : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    aux_sym_6047 (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      aux_sym_294 ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ AuxNs429.aux_sym_8606 σ aux_sym_5829 fun r => x (e r)) := by
  classical
  let aux_sym_7528 : Fin k × Bool → Type := fun aux_sym_6384 => {r : R // aux_sym_5829 r = some (i₀ + aux_sym_6384.1, aux_sym_6384.2)}
  have hR : ∑ aux_sym_6384, card (aux_sym_7528 aux_sym_6384) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, hr⟩ ⟨⟨j', b'⟩, r', hr'⟩ (h : r = r')
    subst h
    rw [hr] at hr'
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_left_cancel_iff] at hr'
    obtain ⟨h1, rfl⟩ := hr'
    obtain rfl : j = j' := Fin.ext h1
    rfl
  have h_step_11609 : card R ≤ card ι := Fintype.card_le_of_embedding e
  have h1 : aux_sym_6047 (∑ aux_sym_6384, 20 * (card (aux_sym_7528 aux_sym_6384) + 1) * (w + 1))
      fun x (aux_sym_6384 : Fin k × Bool) => aux_sym_294 (wt (fun r : aux_sym_7528 aux_sym_6384 => x (e r.1)) ≤ σ) := by
    refine aux_lem_33111 (aux_sym_5976.aux_sym_5300 fun aux_sym_6384 => aux_lem_20789 (aux_sym_6047.card_le_lem_130 (J := aux_sym_7528 aux_sym_6384) σ (act := fun x r => x (e r.1))
      (fun _ => aux_sym_9419.aux_sym_353 _) ((Fintype.card_subtype_le _).trans_lt (by omega)))
        (Sum.elim Sum.inl fun _ => Sum.inr aux_sym_6384)) fun y => ?_
    rw [prod_eq_lem_128]
    exact aux_eq_lem_4920 ⟨fun h aux_sym_6384 => funext fun _ => congrFun h aux_sym_6384, fun h => funext fun aux_sym_6384 => congrFun (h aux_sym_6384) ()⟩
  let act' : (ι ⊕ (Fin k × Bool) → F) → ι ⊕ (Fin k × Bool) → F := fun z =>
    Sum.elim (fun p => if ∃ r, e r = p then 0 else z (.inl p)) fun aux_sym_6384 => 1 + z (.inr aux_sym_6384)
  have h2 := aux_sym_6047.card_le_lem_130 0 (act := act') (w := w) (by
      rintro (p | aux_sym_6384)
      · exact (aux_sym_9419.aux_sym_353 (Sum.inl p)).map fun v => if ∃ r, e r = p then 0 else v
      · exact (aux_sym_9419.aux_sym_353 (Sum.inr aux_sym_6384)).map (1 + ·))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega)
  have H := aux_sym_6047.use (h1.aux_sym_9758 (Sum.inl : ι → ι ⊕ Unit)) (aux_lem_20789 h2
    (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr) fun _ => Sum.inl (Sum.inr ())))
  have h_step_45713 : ∀ (κ : R → F) (aux_sym_6384 : Fin k × Bool),
      aux_sym_4293 aux_sym_5829 κ (i₀ + aux_sym_6384.1, aux_sym_6384.2) = wt (fun r : aux_sym_7528 aux_sym_6384 => κ r.1) := by
    intro κ aux_sym_6384
    unfold aux_sym_4293 wt
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext r; simp [and_comm]
  have h_step_9448 : ∀ {J : Type} [Fintype J] (a : J → F), wt a ≤ 0 ↔ ∀ j, a j ≠ 1 := by
    intro J _ a; unfold wt; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have aux_sym_3145 : ∀ P : Prop, ¬ (1 + (aux_sym_294 P : F) = 1) ↔ P := by
    intro P; by_cases hP : P
    · rw [aux_eq_lem_2840 hP]; simp only [hP, iff_true]; decide
    · rw [aux_sym_7818 hP]; simp only [hP, iff_false, not_not]; decide
  have key : ∀ x : ι → F, wt (act' (Sum.elim x fun aux_sym_6384 => aux_sym_294 (wt (fun r : aux_sym_7528 aux_sym_6384 => x (e r.1)) ≤ σ))) ≤ 0 ↔
      ((∀ p, (¬∃ r, e r = p) → x p = 0) ∧ AuxNs429.aux_sym_8606 σ aux_sym_5829 fun r => x (e r)) := by
    intro x
    rw [h_step_9448, Sum.forall]
    simp only [act', Sum.elim_inl, Sum.elim_inr, aux_sym_3145]
    refine and_congr (forall_congr' fun p => ?_) ?_
    · by_cases hp : ∃ r, e r = p
      · simp [hp]
      · rcases aux_sym_5877 (x p) with h | h <;> simp [hp, h]
    · unfold AuxNs429.aux_sym_8606
      constructor
      · rintro H ⟨m, b⟩
        by_cases hm : i₀ ≤ m ∧ m < i₀ + k
        · obtain ⟨j, rfl⟩ : ∃ j, m = i₀ + j := ⟨m - i₀, by omega⟩
          exact (h_step_45713 (fun r => x (e r)) (⟨j, by omega⟩, b)).trans_le (H _)
        · refine le_of_eq_of_le ?_ (Nat.zero_le σ)
          unfold aux_sym_4293; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro r - ⟨hr, -⟩; exact hm (hl r _ hr)
      · intro H aux_sym_6384; exact (h_step_45713 (fun r => x (e r)) aux_sym_6384).symm.trans_le (H _)
  refine aux_lem_33111 (aux_lem_18852 H ?_) fun y => ?_
  · have hs : ∑ aux_sym_6384, 20 * (card (aux_sym_7528 aux_sym_6384) + 1) * (w + 1) = 20 * (∑ aux_sym_6384, card (aux_sym_7528 aux_sym_6384) + 2 * k) * (w + 1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]; ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hs]
    nlinarith [Nat.mul_le_mul_right (w + 1) (hR.trans h_step_11609), Nat.le_mul_of_pos_right k (Nat.succ_pos w)]
  · apply aux_eq_lem_4920
    simp only [funext_iff, forall_const, Sum.elim_inr, Sum.elim_inl]
    have hz : (fun i => Sum.elim y (fun aux_sym_6384 => aux_sym_294 ((wt fun r : aux_sym_7528 aux_sym_6384 => y (Sum.inl (e r.1))) ≤ σ))
        (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
        Sum.elim (fun i => y (.inl i)) fun aux_sym_6384 => aux_sym_294 ((wt fun r : aux_sym_7528 aux_sym_6384 => y (Sum.inl (e r.1))) ≤ σ) := by
      funext i; cases i <;> rfl
    rw [hz, aux_eq_lem_4920 (key _)]
    exact ⟨fun h => h (), fun h _ => h⟩

end
end aux_sym_4249.AuxNs385
