module

public import Proofs.Finset.FinsetCardSum26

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
    aux_sym_5976 (∑ j, s j) fun x => aux_sym_294 (∀ j, p j x) := aux_lem_33111 (aux_sym_5976.aux_sym_5300 h) fun _ => (prod_eq_lem_128 _).symm

lemma sum_prod_lem_11 {s : J → ℕ} {Θ : J → (zmodDef T → ι → F) → aux_sym_7418} (h : ∀ j, AuxNs5964 (s j) (Θ j)) :
    AuxNs5964 (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, AuxNs5964 (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact aux_lem_11290 (aux_sym_267.loc (aux_lem_2250 (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih => exact aux_lem_11290 (aux_sym_267.mul (h j) ih) (by simp [hj]) fun _ => prod_insert hj
  exact key univ

lemma card_iff_lem_3 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, aux_sym_9419 (a · j)) (ho : aux_sym_9419 o) :
    aux_sym_5976 (5 * card J + 1) fun x => aux_sym_294 (o x = 1 ↔ ∃ j, a x j = 1) := by
  let e := (Fintype.equivFin J).symm
  refine aux_lem_33111 (AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 (card J) (a := fun _ => 0) (fun _ => aux_sym_9419.const _) (fun i => ha (e i)) (aux_sym_9419.const 0) ho)
    fun x => aux_eq_lem_4920 (iff_congr Iff.rfl ?_)
  have z : aux_sym_8261 (0 : Fin (card J) → F) = 0 := by simp [aux_sym_4844]
  simp only [zero_ne_one, and_false, or_false, z, pos_iff_ne_zero]
  rw [← z, aux_injective_lem_145.ne_iff, Function.ne_iff, e.surjective.exists]
  exact exists_congr fun i => by rcases aux_sym_5877 (a x (e i)) with h | h <;> simp [h]

lemma card_iff_lem_6 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, aux_sym_9419 (a · j)) (ho : aux_sym_9419 o)
    (aux_sym_5952 : card J < 2 ^ w) : aux_sym_5976 (1006 * (card J + w + 1)) fun x => aux_sym_294 (o x = 1 ↔ σ < wt (a x)) := by
  have le : ∀ x, wt (a x) ≤ card J := fun x => card_le_univ _
  refine aux_lem_18852 (card_lem_40 (B := Fin w) (aux_lem_26413 (card_eq_lem_179 (fun j => (ha j).aux_sym_9758 Sum.inl) fun i => aux_sym_9419.aux_sym_353 (.inr i))
    (AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 w (fun i => aux_sym_9419.const (aux_sym_7789 w (min σ (card J)) i)) (fun i => aux_sym_9419.aux_sym_353 (.inr i)) (aux_sym_9419.const 0)
      (ho.aux_sym_9758 Sum.inl))) (fun x => aux_sym_7789 w (wt (a x))) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false,
    aux_sym_845 ((min_le_right σ _).trans_lt aux_sym_5952)]
  have e : aux_sym_8261 u = wt (a x) ↔ u = aux_sym_7789 w (wt (a x)) := ⟨aux_sym_4108, fun h => h ▸ aux_sym_845 ((le x).trans_lt aux_sym_5952)⟩
  rw [← e]
  refine and_congr_right fun h => iff_congr Iff.rfl ?_
  have h' : aux_sym_8261 u = wt (a x) := h
  have := le x
  change min σ (card J) < aux_sym_8261 u ↔ σ < wt (a x)
  omega

def aux_sym_386 (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev AuxNs473 (aux_sym_5829 : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // aux_sym_5829 r = some j}

variable {aux_sym_5829 : R → Option (ℕ × Bool)}
lemma aux_lem_31969 (κ : R → F) (j) : aux_sym_4293 aux_sym_5829 κ j = wt fun r : AuxNs473 aux_sym_5829 j => κ r := by
  rw [aux_sym_4293, wt]
  exact (card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext)
    fun r h => by simpa [and_comm] using h).symm
lemma card_sum_le_lem_36 : ∑ j : Fin k × Bool, card (AuxNs473 aux_sym_5829 (aux_sym_386 i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ (rfl : r = r')
  have e := Option.some.inj (h.symm.trans h')
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : j = j' := Prod.ext (Fin.ext (Nat.add_left_cancel e1)) e2
  rfl
lemma aux_sym_2107 (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, aux_sym_4293 aux_sym_5829 κ j = 0) ∨ ∃ i : Fin k × Bool, aux_sym_386 i₀ i = j := by
  by_cases h : ∃ r, aux_sym_5829 r = some j
  · obtain ⟨r, h⟩ := h
    have := hl r j h
    exact .inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (by simp only [aux_sym_386]; omega) rfl⟩
  · exact .inl fun κ => card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ q => h ⟨r, q.1⟩)
lemma aux_iff_lem_1814 (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ aux_sym_8606 σ aux_sym_5829 κ ↔ ∃ i : Fin k × Bool, σ < aux_sym_4293 aux_sym_5829 κ (aux_sym_386 i₀ i) := by
  simp only [aux_sym_8606, not_forall, not_le]
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨i, h⟩ => ⟨_, h⟩⟩
  obtain e | ⟨i, rfl⟩ := aux_sym_2107 hl j
  exacts [absurd h (by simp [e]), ⟨i, h⟩]
lemma sum_iff_lem_9 (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) (aux_sym_386 i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  obtain e | ⟨i, rfl⟩ := aux_sym_2107 hl j
  exacts [by simp [e], h i]

lemma le_of_sum_lem_22 {σ₁ N : ℕ} (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ σ) : aux_decl_458 (fun q => ¬ aux_sym_8606 σ₁ aux_sym_5829 (κ q)) ≤ N := by
  refine Nat.le_of_mul_le_mul_left (c := σ₁ + 1) ?_ σ₁.succ_pos
  calc (σ₁ + 1) * aux_decl_458 (fun q => ¬ aux_sym_8606 σ₁ aux_sym_5829 (κ q))
      ≤ ∑ q, ∑ i : Fin k × Bool, aux_sym_4293 aux_sym_5829 (κ q) (aux_sym_386 i₀ i) := by
        rw [aux_decl_458, card_filter, mul_sum]
        refine sum_le_sum fun q _ => ?_
        split_ifs with a
        · simp
        · obtain ⟨i, hi⟩ := (aux_iff_lem_1814 hl _).1 a
          exact (mul_one _).le.trans (hi.succ_le.trans
            (single_le_sum (f := fun i => aux_sym_4293 aux_sym_5829 (κ q) (aux_sym_386 i₀ i)) (fun _ _ => zero_le) (mem_univ i)))
    _ ≤ ∑ i : Fin k × Bool, σ := by rw [sum_comm]; exact sum_le_sum fun i _ => hκ _
    _ ≤ (σ₁ + 1) * N := by simp; nlinarith

lemma card_iff_lem_5 [Nonempty ι] (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, aux_sym_9419 (κ · r)) (ho : aux_sym_9419 o) :
    aux_sym_5976 (3000 * (card R + (k + 1) * (w + 1))) fun x => aux_sym_294 (o x = 1 ↔ ¬ aux_sym_8606 σ aux_sym_5829 (κ x)) := by
  refine aux_lem_18852 (card_lem_40 (B := Fin k × Bool) (aux_lem_26413 (sum_lem_168 fun i => card_iff_lem_6 (σ := σ)
    (fun r : AuxNs473 aux_sym_5829 (aux_sym_386 i₀ i) => (hκ r).aux_sym_9758 Sum.inl) (aux_sym_9419.aux_sym_353 (.inr i)) ((Fintype.card_subtype_le _).trans_lt hR))
    (card_iff_lem_3 (fun i => aux_sym_9419.aux_sym_353 (.inr i)) (ho.aux_sym_9758 Sum.inl))) (fun x i => aux_sym_294 (σ < aux_sym_4293 aux_sym_5829 (κ x) (aux_sym_386 i₀ i)))
    fun x u => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← aux_lem_31969, funext_iff, aux_iff_lem_858, aux_iff_lem_1814 hl]
    exact and_congr_right fun h => by simp only [h]
  · have := card_sum_le_lem_36 (aux_sym_5829 := aux_sym_5829) (k := k) (i₀ := i₀)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith [Nat.zero_le (k * w)]

lemma card_sum_le_lem_61 {Q : Type} [Fintype Q] (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, aux_sym_9419 (κ · q r)) :
    AuxNs5964 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : zmodDef T → ι → F =>
      aux_sym_294 (∀ j, ∑ q : zmodDef T × Q, aux_sym_4293 aux_sym_5829 (κ (x q.1) q.2) j ≤ σ) := by
  refine aux_lem_11290 (sum_prod_lem_11 fun i : Fin k × Bool => card_sum_le_lem_45 (J := Q × AuxNs473 aux_sym_5829 (aux_sym_386 i₀ i))
    (fun p => hκ p.1 p.2) σ ?_) ?_ fun x => ?_
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans hQ
  · have := Nat.mul_le_mul_left (card Q) (card_sum_le_lem_36 (aux_sym_5829 := aux_sym_5829) (k := k) (i₀ := i₀))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith
  · rw [prod_eq_lem_128, sum_iff_lem_9 hl]
    simp only [aux_lem_31969, wt, card_filter, Fintype.sum_prod_type]

def aux_sym_293 (e : AuxStruct224 ≃ Fin w) (n : ℕ) (t : AuxStruct224) : F := aux_sym_7789 w n (e t)
lemma aux_iff_lem_1847 (e : AuxStruct224 ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : AuxStruct224 → F) :
    t = aux_sym_293 e n ↔ aux_sym_8261 (fun i => t (e.symm i)) = n := by
  refine ⟨fun q => by simpa [q, aux_sym_293] using aux_sym_845 h, fun q => funext fun i => ?_⟩
  simpa [aux_sym_293] using congrFun (aux_sym_4108 q) (e i)
lemma aux_lem_21362 (e : AuxStruct224 ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, aux_sym_293 e a = aux_sym_293 e b → a = b :=
  fun a ha b hb q => ((aux_iff_lem_1847 e (ha.trans_le h) _).1 rfl).symm.trans ((aux_iff_lem_1847 e (hb.trans_le h) _).1 q)

lemma card_lem_58 [Nonempty ι] [Fintype AuxStruct224] (e : AuxStruct224 ≃ Fin w) (aux_sym_5952 : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ AuxStruct224 → F} {c' : (ι → F) → J' → Bool ⊕ AuxStruct224 → F} (hc : ∀ j t, aux_sym_9419 (c · j t))
    (hc' : ∀ j t, aux_sym_9419 (c' · j t)) :
    aux_sym_5976 (10 * (card J + card J' + 1) * (w + 1)) fun x => aux_sym_294 (auxDef_9843 (aux_sym_293 e) (c x) (c' x)) := by
  have lt : ∀ (S : J → Prop) t, aux_sym_1771 S t < 2 ^ w := fun S t => (card_le_univ _).trans_lt aux_sym_5952
  have v : ∀ t, aux_sym_9419 fun x : ι ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  refine (card_lem_81 (G := Fin (card J + 1)) (v := fun x g => aux_sym_1771 (c x · (.inl true) = 1) g) (fun x g => lt _ _)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        aux_sym_8261 (fun i => c x j (.inr (e.symm i))) = n (Fintype.equivFin J j).castSucc) ∧
      ∀ j, (c' x j (.inl false) = 1 ∧ (fun t => c' x j (.inr t)) = aux_sym_293 e (auxDef_9288 j)) ∧
        (c' x j (.inl true) = 1 ↔ auxDef_9288 j < n (.last _)))
    (card_eq_lem_134 (fun j => (hc j _).aux_sym_9758 Sum.inl) fun t i => v (t, i))
    (aux_lem_33111 (aux_lem_26413
      (card_lem_107 fun j => aux_lem_26413 (aux_sym_8141 ((hc j (.inl false)).aux_sym_9758 Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 0)
        (card_eq_lem_35 (fun i => (hc j (.inr (e.symm i))).aux_sym_9758 Sum.inl) fun i => v ((Fintype.equivFin J j).castSucc, i)))
      (card_lem_107 fun j => aux_lem_26413
        (aux_lem_26413 (aux_sym_8141 ((hc' j (.inl false)).aux_sym_9758 Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 1)
          (card_eq_lem_35 (fun t => (hc' j (.inr t)).aux_sym_9758 Sum.inl) fun t => .const (aux_sym_293 e (auxDef_9288 j) t)))
        (AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 w (fun i => .const (aux_sym_7789 w (auxDef_9288 j) i)) (fun i => v (.last _, i)) (.const 0)
          ((hc' j (.inl true)).aux_sym_9758 Sum.inl)))) fun x => ?_)).mono ?_ fun x => aux_eq_lem_4920 ?_
  · simp only [aux_injective_lem_145.eq_iff, zero_ne_one, and_false, or_false, aux_sym_845 ((card_lt_lem_7 _).trans_le hJ')]
  · simp only [Fintype.card_fin, Fintype.card_congr e]
    nlinarith [Nat.zero_le (card J * w), Nat.zero_le (card J' * w)]
  · have e1 : ∀ (S : J → Prop) j, aux_sym_1771 S (Fintype.equivFin J j).castSucc = aux_sym_332 S j := fun _ _ => rfl
    have e2 : ∀ S : J → Prop, aux_sym_1771 S (Fin.last (card J)) = aux_decl_458 S := card_eq_lem_85
    have aux_sym_9148 : ∀ (S : J → Prop) j, aux_sym_332 S j < 2 ^ w := fun S j => lt S (Fintype.equivFin J j)
    simp only [e1, e2, ← fun S j => aux_iff_lem_1847 e (aux_sym_9148 S j) fun t => c x j (.inr t)]
    simp only [auxDef_9843, funext_iff, auxDef_11500, auxDef_1175, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond, aux_eq_lem_3674,
      and_true, aux_iff_lem_858]
    exact and_congr Iff.rfl (forall_congr' fun j => by tauto)

variable [Fintype P] [Fintype W₀] {aux_sym_3464 : (P ⊕ W₀ → F) → aux_sym_7418} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma card_lem_31 [Nonempty ι] (h : auxDef_9346 s aux_sym_3464) (ha : aux_sym_9419 a) (hp : ∀ i, aux_sym_9419 (p · i)) (hy : ∀ i, aux_sym_9419 (y · i)) :
    aux_sym_5976 (10 * card W₀ + 10 * s) fun x => aux_sym_1607 aux_sym_3464 (a x) (p x) (y x) :=
  aux_eq_lem_4352 ha (card_eq_lem_35 hy fun _ => .const 0) ((aux_sym_5976.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
lemma card_lem_158 [Nonempty ι] (h : auxDef_9346 s aux_sym_3464) (ha : aux_sym_9419 a) (hp : ∀ i, aux_sym_9419 (p · i)) (hy : ∀ i, aux_sym_9419 (y · i)) :
    aux_sym_5976 (10 * s + 10 * (card P + card W₀)) fun x => auxDef_5214 aux_sym_3464 (a x) (p x) (y x) :=
  aux_eq_lem_4352 ha ((aux_sym_5976.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
    (aux_lem_26413 (card_eq_lem_35 hp fun _ => .const 0) (card_eq_lem_35 hy fun _ => .const 0))

end AuxNs3306
end
end aux_sym_4249.AuxNs385
