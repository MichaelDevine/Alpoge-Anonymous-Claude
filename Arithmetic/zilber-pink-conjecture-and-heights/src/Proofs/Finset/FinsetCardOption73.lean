module
public import Proofs.Finset.FinsetCardOption70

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

namespace AuxNs3306
open AuxNs429
variable [Val] {ι J J' R AuxStruct224 P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma sum_lem_168 {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, aux_sym_5976 (s j) fun x => aux_sym_294 (p j x)) :
    aux_sym_5976 (∑ j, s j) fun x => aux_sym_294 (∀ j, p j x) := by
  exact (aux_sym_5976.aux_sym_5300 h).mono le_rfl fun x => prod_eq_lem_128 _

lemma sum_prod_lem_11 {s : J → ℕ} {Θ : J → (zmodDef T → ι → F) → aux_sym_7418} (h : ∀ j, AuxNs5964 (s j) (Θ j)) :
    AuxNs5964 (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, AuxNs5964 (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact aux_lem_11290 (aux_sym_267.loc (aux_lem_2250 (s := 0))) (by simp) fun x => by simp
    | insert a S ha ih =>
      exact aux_lem_11290 (aux_sym_267.mul (h a) ih) (by rw [Finset.sum_insert ha]) fun x => Finset.prod_insert ha
  exact key univ

lemma card_iff_lem_3 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, aux_sym_9419 (a · j)) (ho : aux_sym_9419 o) :
    aux_sym_5976 (5 * card J + 1) fun x => aux_sym_294 (o x = 1 ↔ ∃ j, a x j = 1) := by
  have H := ZmodFinsetNs5.aux_iff_lem_1013 (card J) (a := fun _ _ => 0) (b := fun x i => a x ((Fintype.equivFin J).symm i))
    (ci := fun _ => 0) (co := o) (fun _ => Comp.aux_sym_9419.const 0) (fun i => ha _) (Comp.aux_sym_9419.const 0) ho
  refine aux_lem_33111 H fun x => aux_eq_lem_4920 (iff_congr Iff.rfl ?_)
  have z : ∀ {n} (b : Fin n → F), aux_sym_8261 b = 0 ↔ b = fun _ => 0 := fun b => by
    rw [← aux_injective_lem_145.eq_iff, show aux_sym_8261 (fun _ : Fin _ => (0 : F)) = 0 by simp [aux_sym_4844]]
  rw [show aux_sym_8261 (fun _ : Fin (card J) => (0 : F)) = 0 from (z _).2 rfl]
  simp only [zero_ne_one, and_false, or_false, Nat.pos_iff_ne_zero, ne_eq, z, funext_iff, not_forall]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨Fintype.equivFin J i, by simp [hi]⟩
  · rintro ⟨j, hj⟩; exact ⟨_, (aux_sym_5877 _).resolve_left hj⟩

lemma card_iff_lem_6 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, aux_sym_9419 (a · j)) (ho : aux_sym_9419 o)
    (aux_sym_5952 : card J < 2 ^ w) : aux_sym_5976 (1006 * (card J + w + 1)) fun x => aux_sym_294 (o x = 1 ↔ σ < wt (a x)) := by
  have hm : min σ (card J) < 2 ^ w := lt_of_le_of_lt (min_le_right _ _) aux_sym_5952
  have hW := card_eq_lem_179 (ι := ι ⊕ Fin w) (J := J) (w := w) (a := fun y j => a (fun i => y (.inl i)) j)
    (o := fun y i => y (.inr i)) (fun j => (ha j).aux_sym_9758 _) (fun i => Comp.aux_sym_9419.aux_sym_353 _)
  have hC := ZmodFinsetNs5.aux_iff_lem_1013 w (ι := ι ⊕ Fin w) (a := fun _ => aux_sym_7789 w (min σ (card J))) (b := fun y i => y (.inr i))
    (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i)) (fun _ => Comp.aux_sym_9419.const _)
    (fun _ => Comp.aux_sym_9419.aux_sym_353 _) (Comp.aux_sym_9419.const 0) (ho.aux_sym_9758 _)
  have H := card_lem_40 (q := fun x => o x = 1 ↔ σ < wt (a x)) (aux_lem_26413 hW hC) (fun x => aux_sym_7789 w (wt (a x)))
    fun x b => by
      have hJx : wt (a x) ≤ card J := Finset.card_le_univ _
      have hw : wt (a x) < 2 ^ w := lt_of_le_of_lt hJx aux_sym_5952
      show (aux_sym_8261 b = wt (a x) ∧ (o x = 1 ↔ aux_sym_8261 (aux_sym_7789 w (min σ (card J))) < aux_sym_8261 b ∨
        aux_sym_8261 (aux_sym_7789 w (min σ (card J))) = aux_sym_8261 b ∧ (0 : F) = 1)) ↔ _
      simp only [aux_sym_845 hm, zero_ne_one, and_false, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨aux_sym_4108 h1, h2.trans ?_⟩
        rw [h1]; omega
      · rintro ⟨rfl, h2⟩
        refine ⟨aux_sym_845 hw, h2.trans ?_⟩
        rw [aux_sym_845 hw]; omega
  exact aux_lem_18852 H (by simp only [Fintype.card_fin]; omega)

def aux_sym_386 (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev AuxNs473 (aux_sym_5829 : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // aux_sym_5829 r = some j}

variable {aux_sym_5829 : R → Option (ℕ × Bool)}
lemma aux_lem_31969 (κ : R → F) (j) : aux_sym_4293 aux_sym_5829 κ j = wt fun r : AuxNs473 aux_sym_5829 j => κ r := by
  simp only [aux_sym_4293, wt, ← Fintype.card_subtype]
  exact (Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun r => aux_sym_5829 r = some j) (fun r => κ r = 1))).symm
lemma card_sum_le_lem_36 : ∑ j : Fin k × Bool, card (AuxNs473 aux_sym_5829 (aux_sym_386 i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨i, r, hr⟩ ⟨i', r', hr'⟩ (h : r = r')
  subst h
  have e : aux_sym_386 i₀ i = aux_sym_386 i₀ i' := Option.some_injective _ (hr.symm.trans hr')
  simp only [aux_sym_386, Prod.mk.injEq, add_right_inj] at e
  have hi : i = i' := Prod.ext (Fin.ext e.1) e.2
  subst hi; rfl
lemma aux_sym_2107 (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, aux_sym_4293 aux_sym_5829 κ j = 0) ∨ ∃ i : Fin k × Bool, aux_sym_386 i₀ i = j := by
  by_cases h : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · exact Or.inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (show i₀ + (j.1 - i₀) = j.1 by omega) rfl⟩
  · left; intro κ
    simp only [aux_sym_4293, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro r - ⟨hr, -⟩
    exact h (hl r j hr)
lemma aux_iff_lem_1814 (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ aux_sym_8606 σ aux_sym_5829 κ ↔ ∃ i : Fin k × Bool, σ < aux_sym_4293 aux_sym_5829 κ (aux_sym_386 i₀ i) := by
  simp only [aux_sym_8606, not_forall, not_le]
  constructor
  · rintro ⟨j, hj⟩
    rcases aux_sym_2107 hl j with h | ⟨i, rfl⟩
    · rw [h κ] at hj; exact absurd hj (Nat.not_lt_zero _)
    · exact ⟨i, hj⟩
  · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
lemma sum_iff_lem_9 (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) (aux_sym_386 i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  rcases aux_sym_2107 hl j with h0 | ⟨i, rfl⟩
  · simp [h0]
  · exact h i

lemma le_of_sum_lem_22 {σ₁ N : ℕ} (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ σ) : aux_decl_458 (fun q => ¬ aux_sym_8606 σ₁ aux_sym_5829 (κ q)) ≤ N := by
  have h1 : (σ₁ + 1) * aux_decl_458 (fun q => ¬ aux_sym_8606 σ₁ aux_sym_5829 (κ q)) ≤
      ∑ q, ∑ i : Fin k × Bool, aux_sym_4293 aux_sym_5829 (κ q) (aux_sym_386 i₀ i) := by
    unfold aux_decl_458
    rw [mul_comm, ← smul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ (fun q => ∑ i : Fin k × Bool, aux_sym_4293 aux_sym_5829 (κ q) (aux_sym_386 i₀ i)) _
      fun q hq => ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have hq' : ¬ aux_sym_8606 σ₁ aux_sym_5829 (κ q) := by simpa using hq
    obtain ⟨i, hi⟩ := (aux_iff_lem_1814 hl _).1 hq'
    exact le_trans hi (Finset.single_le_sum (f := fun i => aux_sym_4293 aux_sym_5829 (κ q) (aux_sym_386 i₀ i))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h2 : ∑ q, ∑ i : Fin k × Bool, aux_sym_4293 aux_sym_5829 (κ q) (aux_sym_386 i₀ i) ≤ 2 * k * σ := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ i : Fin k × Bool, σ := Finset.sum_le_sum fun i _ => hκ _
      _ = 2 * k * σ := by simp [mul_comm]
  by_contra H
  push Not at H
  nlinarith

lemma card_iff_lem_5 [Nonempty ι] (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, aux_sym_9419 (κ · r)) (ho : aux_sym_9419 o) :
    aux_sym_5976 (3000 * (card R + (k + 1) * (w + 1))) fun x => aux_sym_294 (o x = 1 ↔ ¬ aux_sym_8606 σ aux_sym_5829 (κ x)) := by
  have H1 := sum_lem_168 (ι := ι ⊕ (Fin k × Bool)) fun i : Fin k × Bool =>
    card_iff_lem_6 (σ := σ) (J := AuxNs473 aux_sym_5829 (aux_sym_386 i₀ i)) (w := w) (a := fun y r => κ (fun j => y (.inl j)) r.1)
      (o := fun y => y (.inr i)) (fun r => (hκ r.1).aux_sym_9758 _) (Comp.aux_sym_9419.aux_sym_353 _)
      (lt_of_le_of_lt (Fintype.card_subtype_le _) hR)
  have H2 := card_iff_lem_3 (ι := ι ⊕ (Fin k × Bool)) (a := fun y i => y (.inr i)) (o := fun y => o fun j => y (.inl j))
    (fun i => Comp.aux_sym_9419.aux_sym_353 _) (ho.aux_sym_9758 _)
  have H := card_lem_40 (q := fun x => o x = 1 ↔ ¬ aux_sym_8606 σ aux_sym_5829 (κ x)) (aux_lem_26413 H1 H2)
    (fun x i => aux_sym_294 (σ < aux_sym_4293 aux_sym_5829 (κ x) (aux_sym_386 i₀ i))) fun x b => by
      show ((∀ i, b i = 1 ↔ σ < wt fun r : AuxNs473 aux_sym_5829 (aux_sym_386 i₀ i) => κ x r) ∧ (o x = 1 ↔ ∃ i, b i = 1)) ↔ _
      simp only [← aux_lem_31969, aux_iff_lem_1814 hl, funext_iff, aux_iff_lem_858]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1).symm⟩
  refine aux_lem_18852 H ?_
  have hs := card_sum_le_lem_36 (aux_sym_5829 := aux_sym_5829) (k := k) (i₀ := i₀)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  nlinarith

lemma card_sum_le_lem_61 {Q : Type} [Fintype Q] (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, aux_sym_9419 (κ · q r)) :
    AuxNs5964 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : zmodDef T → ι → F =>
      aux_sym_294 (∀ j, ∑ q : zmodDef T × Q, aux_sym_4293 aux_sym_5829 (κ (x q.1) q.2) j ≤ σ) := by
  have hb : ∀ i : Fin k × Bool, AuxNs5964 (10 ^ 5 * (card (Q × AuxNs473 aux_sym_5829 (aux_sym_386 i₀ i)) + (T + 1) ^ 2))
      fun x : zmodDef T → ι → F => aux_sym_294 (∑ g, wt (fun p : Q × AuxNs473 aux_sym_5829 (aux_sym_386 i₀ i) => κ (x g) p.1 p.2.1) ≤ σ) :=
    fun i => by
      have hc : card (Q × AuxNs473 aux_sym_5829 (aux_sym_386 i₀ i)) ≤ 2 ^ T := by
        rw [Fintype.card_prod]
        exact le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)) hQ
      exact card_sum_le_lem_45 (ι := ι) (T := T) (J := Q × AuxNs473 aux_sym_5829 (aux_sym_386 i₀ i)) (a := fun x p => κ x p.1 p.2.1)
        (fun p => hκ _ _) σ hc
  have aux_sym_3141 : ∀ {A B : Type} [Fintype A] [Fintype B] (f : A → B → F),
      wt (fun p : A × B => f p.1 p.2) = ∑ a, wt (f a) := by
    intro A B _ _ f
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  refine aux_lem_11290 (sum_prod_lem_11 hb) ?_ fun x => ?_
  · have hs := card_sum_le_lem_36 (aux_sym_5829 := aux_sym_5829) (k := k) (i₀ := i₀)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    nlinarith
  · rw [prod_eq_lem_128]
    refine aux_eq_lem_4920 ((sum_iff_lem_9 hl (fun q : zmodDef T × Q => κ (x q.1) q.2)).trans (forall_congr' fun i => ?_))
    rw [Fintype.sum_prod_type]
    simp only [aux_lem_31969]
    exact iff_of_eq (congrArg (· ≤ σ) (Finset.sum_congr rfl fun g _ =>
      (aux_sym_3141 fun (q : Q) (r : AuxNs473 aux_sym_5829 (aux_sym_386 i₀ i)) => κ (x g) q r).symm))

def aux_sym_293 (e : AuxStruct224 ≃ Fin w) (n : ℕ) (t : AuxStruct224) : F := aux_sym_7789 w n (e t)
lemma aux_iff_lem_1847 (e : AuxStruct224 ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : AuxStruct224 → F) :
    t = aux_sym_293 e n ↔ aux_sym_8261 (fun i => t (e.symm i)) = n := by
  constructor
  · rintro rfl
    simp only [aux_sym_293, Equiv.apply_symm_apply]
    exact aux_sym_845 h
  · intro ht
    funext t'
    simpa [aux_sym_293] using congrFun (aux_sym_4108 ht) (e t')
lemma aux_lem_21362 (e : AuxStruct224 ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, aux_sym_293 e a = aux_sym_293 e b → a = b := by
  intro a ha b hb hab
  have h1 := (aux_iff_lem_1847 e (lt_of_lt_of_le ha h) (aux_sym_293 e a)).1 rfl
  have h2 := (aux_iff_lem_1847 e (lt_of_lt_of_le hb h) (aux_sym_293 e a)).1 hab
  exact h1.symm.trans h2

lemma card_lem_58 [Nonempty ι] [Fintype AuxStruct224] (e : AuxStruct224 ≃ Fin w) (aux_sym_5952 : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ AuxStruct224 → F} {c' : (ι → F) → J' → Bool ⊕ AuxStruct224 → F} (hc : ∀ j t, aux_sym_9419 (c · j t))
    (hc' : ∀ j t, aux_sym_9419 (c' · j t)) :
    aux_sym_5976 (10 * (card J + card J' + 1) * (w + 1)) fun x => aux_sym_294 (auxDef_9843 (aux_sym_293 e) (c x) (c' x)) := by
  have h_step_12115 : card AuxStruct224 = w := by simpa using Fintype.card_congr e
  have Hc := card_eq_lem_134 (ι := ι ⊕ Fin (card J + 1) × Fin w) (J := J) (w := w)
    (act := fun y j => c (fun i => y (.inl i)) j (.inl true)) (r := fun y t k => y (.inr (t, k)))
    (fun j => (hc j _).aux_sym_9758 _) (fun t k => Comp.aux_sym_9419.aux_sym_353 _)
  have Hn : ∀ j : J, aux_sym_5976 (1 + card AuxStruct224) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      aux_sym_294 (c (fun i => y (.inl i)) j (.inl false) = 0 ∧
        ∀ t, c (fun i => y (.inl i)) j (.inr t) = y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) :=
    fun j => aux_lem_26413 (aux_sym_8141 (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c (fun i => y (.inl i)) j (.inl false)) ((hc j _).aux_sym_9758 _)
        (Comp.aux_sym_9419.const 0) (Comp.aux_sym_9419.const 0) fun a _ _ => a = 0)
      (aux_lem_33111 (card_eq_lem_35 (K := AuxStruct224) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c (fun i => y (.inl i)) j (.inr t))
        (g := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) (fun t => (hc j _).aux_sym_9758 _)
        (fun t => Comp.aux_sym_9419.aux_sym_353 _)) fun y => aux_eq_lem_4920 funext_iff.symm)
  have aux_sym_4240 : ∀ j' : J', aux_sym_5976 (1 + (card AuxStruct224 + (5 * w + 1))) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      aux_sym_294 (c' (fun i => y (.inl i)) j' (.inl false) = 1 ∧
        (∀ t, c' (fun i => y (.inl i)) j' (.inr t) = aux_sym_7789 w (auxDef_9288 j') (e t)) ∧
        (c' (fun i => y (.inl i)) j' (.inl true) = 1 ↔
          aux_sym_8261 (aux_sym_7789 w (auxDef_9288 j')) < aux_sym_8261 (fun i => y (.inr (Fin.last _, i))) ∨
          aux_sym_8261 (aux_sym_7789 w (auxDef_9288 j')) = aux_sym_8261 (fun i => y (.inr (Fin.last _, i))) ∧ (0 : F) = 1)) :=
    fun j' => aux_lem_26413 (aux_sym_8141 (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl false)) ((hc' j' _).aux_sym_9758 _)
        (Comp.aux_sym_9419.const 0) (Comp.aux_sym_9419.const 0) fun a _ _ => a = 1)
      (aux_lem_26413 (aux_lem_33111 (card_eq_lem_35 (K := AuxStruct224) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c' (fun i => y (.inl i)) j' (.inr t))
          (g := fun _ t => aux_sym_7789 w (auxDef_9288 j') (e t)) (fun t => (hc' j' _).aux_sym_9758 _) (fun t => Comp.aux_sym_9419.const _))
          fun y => aux_eq_lem_4920 funext_iff.symm)
        (ZmodFinsetNs5.aux_iff_lem_1013 w (a := fun _ => aux_sym_7789 w (auxDef_9288 j')) (b := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) i => y (.inr (Fin.last _, i)))
          (ci := fun _ => 0) (co := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl true)) (fun _ => Comp.aux_sym_9419.const _)
          (fun _ => Comp.aux_sym_9419.aux_sym_353 _) (Comp.aux_sym_9419.const 0) ((hc' j' _).aux_sym_9758 _)))
  have H := card_lem_81 (G := Fin (card J + 1)) (w := w)
    (v := fun x g => aux_sym_1771 (fun j => c x j (.inl true) = 1) g)
    (fun x g => lt_of_le_of_lt (Finset.card_le_univ _) aux_sym_5952)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        ∀ t, c x j (.inr t) = aux_sym_7789 w (n (Fin.castSucc (Fintype.equivFin J j))) (e t)) ∧
      ∀ j', c' x j' (.inl false) = 1 ∧ (∀ t, c' x j' (.inr t) = aux_sym_7789 w (auxDef_9288 j') (e t)) ∧
        (c' x j' (.inl true) = 1 ↔ auxDef_9288 j' < n (Fin.last _)))
    Hc (aux_lem_33111 (aux_lem_26413 (card_lem_107 Hn) (card_lem_107 aux_sym_4240)) fun y => aux_eq_lem_4920 ?_)
  · refine aux_lem_18852 (aux_lem_33111 H fun x => aux_eq_lem_4920 ?_) ?_
    · have hrk : ∀ j, aux_sym_332 (fun j => c x j (.inl true) = 1) j =
          aux_sym_1771 (fun j => c x j (.inl true) = 1) (Fintype.equivFin J j) := fun j => rfl
      have aux_sym_7077 : aux_sym_1771 (fun j => c x j (.inl true) = 1) (card J) = aux_decl_458 fun j => c x j (.inl true) = 1 := by
        rw [card_eq_lem_85]; unfold aux_decl_458; convert rfl
      simp only [auxDef_9843, auxDef_11500, auxDef_1175, funext_iff, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr,
        Bool.cond_true, Bool.cond_false, aux_sym_293, aux_eq_lem_3674, Fin.val_castSucc, Fin.val_last, aux_sym_7077, aux_iff_lem_858, hrk,
        forall_and, and_true]
      tauto
    · simp only [Fintype.card_fin, h_step_12115]
      nlinarith
  · have hb : ∀ g i, y (.inr (g, i)) = aux_sym_7789 w (aux_sym_8261 fun i => y (.inr (g, i))) i := fun g i => congrFun (aux_sym_4108 (a := fun i => y (.inr (g, i))) rfl) i
    have aux_sym_8119 : ∀ j' : J', auxDef_9288 j' < 2 ^ w := fun j' => lt_of_lt_of_le (card_lt_lem_7 j') hJ'
    simp only [aux_sym_845 (aux_sym_8119 _), zero_ne_one, and_false, or_false]
    simp only [← hb]

variable [Fintype P] [Fintype W₀] {aux_sym_3464 : (P ⊕ W₀ → F) → aux_sym_7418} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma card_lem_31 [Nonempty ι] (h : auxDef_9346 s aux_sym_3464) (ha : aux_sym_9419 a) (hp : ∀ i, aux_sym_9419 (p · i)) (hy : ∀ i, aux_sym_9419 (y · i)) :
    aux_sym_5976 (10 * card W₀ + 10 * s) fun x => aux_sym_1607 aux_sym_3464 (a x) (p x) (y x) := by
  have hl : ∀ i, aux_sym_9419 fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact aux_lem_33111 (aux_eq_lem_4352 ha (card_eq_lem_35 hy fun _ => Comp.aux_sym_9419.const 0) ((aux_sym_5976.lift h).comp hl)) fun x => rfl
lemma card_lem_158 [Nonempty ι] (h : auxDef_9346 s aux_sym_3464) (ha : aux_sym_9419 a) (hp : ∀ i, aux_sym_9419 (p · i)) (hy : ∀ i, aux_sym_9419 (y · i)) :
    aux_sym_5976 (10 * s + 10 * (card P + card W₀)) fun x => auxDef_5214 aux_sym_3464 (a x) (p x) (y x) := by
  have hl : ∀ i, aux_sym_9419 fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact aux_lem_33111 (aux_eq_lem_4352 ha ((aux_sym_5976.lift h).comp hl)
    (aux_lem_26413 (card_eq_lem_35 hp fun _ => Comp.aux_sym_9419.const 0) (card_eq_lem_35 hy fun _ => Comp.aux_sym_9419.const 0))) fun x => rfl

end AuxNs3306
end
end aux_sym_4249.AuxNs385
