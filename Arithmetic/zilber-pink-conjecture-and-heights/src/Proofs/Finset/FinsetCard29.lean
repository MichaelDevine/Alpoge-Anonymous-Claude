module
public import Proofs.Finset.FinsetCardOption53
public import Proofs.Finset.ExpFinsetCardLe5

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs135
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {ι X AuxStruct224 aux_sym_9807 : Type} [Fintype X]

def aux_sym_9982 (z : X) : ℕ := Fintype.equivFin X z
lemma aux_injective_lem_331 : (aux_sym_9982 : X → ℕ).Injective :=
  Fin.val_injective.comp (Fintype.equivFin X).injective
lemma card_lt_lem_19 (z : X) : aux_sym_9982 z < card X :=
  (Fintype.equivFin X z).isLt

def auxDef_6614 (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, aux_sym_6093 (aux_sym_9982 y) (a (ρ y)) (a y)

lemma card_iff_lem_7 (ρ : Equiv.Perm X) : (∀ y i, auxDef_6614 ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, aux_sym_6093 (aux_sym_9982 y) (b (ρ y)) (b y)) ↔ b = auxDef_6614 ρ) ∧
    ∀ y z, auxDef_6614 ρ y 0 = auxDef_6614 ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, hlt, hiff, huniq, -, -⟩ := aux_decl_229 ρ⁻¹ aux_sym_9982 aux_injective_lem_331 card_lt_lem_19
  have key : ∀ b : X → Fin 3 → ℕ, (∀ y, aux_sym_6093 (aux_sym_9982 y) (b (ρ y)) (b y)) ↔ b = a := by
    intro b
    rw [← hiff b]
    constructor
    · intro h y; simpa using h (ρ⁻¹ y)
    · intro h y; simpa using h (ρ y)
  have hl : auxDef_6614 ρ = a := (key _).1 (Classical.epsilon_spec (p := fun a => ∀ y, aux_sym_6093 (aux_sym_9982 y) (a (ρ y)) (a y))
    ⟨a, (key a).2 rfl⟩)
  subst hl
  have hL := (key (auxDef_6614 ρ)).2 rfl
  have aux_sym_7360 : ∀ n y, auxDef_6614 ρ y 1 = n → ∃ s, ρ.SameCycle y s ∧ auxDef_6614 ρ s 1 = 0 ∧ auxDef_6614 ρ s 0 = auxDef_6614 ρ y 0 := by
    intro n
    induction n with
    | zero => exact fun y h => ⟨y, .refl _ _, h, rfl⟩
    | succ n ih =>
      intro y hy
      obtain ⟨h0, -, h2, h3⟩ := hL y
      by_cases e : auxDef_6614 ρ y 0 = aux_sym_9982 y
      · have := (h2 e).1; omega
      obtain ⟨s, hs, hs1, hs0⟩ := ih (ρ y) (by have := (h3 e).1; omega)
      exact ⟨s, (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).trans hs, hs1, hs0.trans h0.symm⟩
  refine ⟨hlt, key, fun y z h => ?_⟩
  obtain ⟨s, hs, hs1, hs0⟩ := aux_sym_7360 _ y rfl
  obtain ⟨t, ht, aux_sym_799, aux_sym_9449⟩ := aux_sym_7360 _ z rfl
  obtain rfl : s = t := huniq s t (by rw [hs0, aux_sym_9449, h]) (by rw [hs1, aux_sym_799])
  exact hs.trans ht.symm

omit [Fintype X] in
lemma aux_ne_lem_82 {μ σ : X → X} (hμ : μ.Involutive) (h_step_53767 : ∀ z, μ z ≠ z) (h_step_10489 : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => h_step_53767 z h.symm
  | one => exact fun z h => h_step_10489 z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ', Function.iterate_succ] at h
    simp only [Function.comp_apply] at h
    have h' := congrArg σ (hμ.injective h)
    rw [hσ] at h'
    exact ih (μ (σ z)) (by rw [h', hμ])

def aux_sym_389 (μ σ : X → X) (z : X) : F := aux_sym_294 (auxDef_6614 (μ ∘ σ) z 0 < auxDef_6614 (μ ∘ σ) (μ z) 0)

lemma aux_eq_lem_14287 {μ σ : X → X} (hμ : μ.Involutive) (h_step_53767 : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (h_step_10489 : ∀ z, σ z ≠ z)
    (z : X) : aux_sym_389 μ σ (μ z) = aux_sym_389 μ σ z + 1 ∧ aux_sym_389 μ σ (σ z) = aux_sym_389 μ σ z + 1 := by
  let ρ : Equiv.Perm X := (hσ.toPerm σ).trans (hμ.toPerm μ)
  obtain ⟨-, hiff, aux_sym_9897⟩ := card_iff_lem_7 ρ
  have hL := (hiff (auxDef_6614 ρ)).2 rfl
  change (∀ y, aux_sym_6093 (aux_sym_9982 y) (auxDef_6614 (μ ∘ σ) (μ (σ y))) (auxDef_6614 (μ ∘ σ) y)) at hL
  have inv : ∀ y, auxDef_6614 (μ ∘ σ) (μ (σ y)) 0 = auxDef_6614 (μ ∘ σ) y 0 := fun y => (hL y).1.symm
  have aux_sym_3635 : auxDef_6614 (μ ∘ σ) z 0 ≠ auxDef_6614 (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨k, -, hk⟩ := (aux_sym_9897 z (μ z) h).exists_pow_eq'
    rw [Equiv.Perm.coe_pow] at hk
    exact aux_ne_lem_82 hμ h_step_53767 h_step_10489 hσ k z hk
  have e1 : auxDef_6614 (μ ∘ σ) (σ z) 0 = auxDef_6614 (μ ∘ σ) (μ z) 0 := by rw [← inv (σ z), hσ]
  have e2 := inv z
  simp only [aux_sym_389, hμ z, e1, e2]
  rcases lt_or_gt_of_ne aux_sym_3635 with h | h
  · rw [aux_eq_lem_2840 h, aux_sym_7818 (lt_asymm h)]; exact ⟨by decide, by decide⟩
  · rw [aux_sym_7818 (lt_asymm h), aux_eq_lem_2840 h]; exact ⟨by decide, by decide⟩

private lemma aux_iff_lem_1144 {κ : Type} [Nonempty κ] {w e : ℕ} (he : e < 2 ^ w) {a b : (κ → F) → Fin 3 → Fin w → F}
    {c : (κ → F) → F} (ha : ∀ j t, aux_sym_9419 (a · j t)) (hb : ∀ j t, aux_sym_9419 (b · j t)) (hc : aux_sym_9419 c) :
    auxDef_9346 (311 * w + 52) fun y => aux_sym_294 ((c y = 1 ↔ aux_sym_8261 (a y 0) < e) ∧ aux_sym_8261 (a y 0) = aux_sym_8261 (b y 0) ∧
      ((c y = 1 → aux_sym_8261 (a y 1) = aux_sym_8261 (b y 1) + 1 ∧ aux_sym_8261 (b y 2) = aux_sym_8261 (a y 2) + 1) ∧
        (¬ c y = 1 → aux_sym_8261 (a y 0) = e ∧ aux_sym_8261 (a y 1) = 0 ∧ aux_sym_8261 (b y 2) = 0))) := by
  have lc : ∀ r : F, aux_sym_9419 fun _ : κ → F => r := fun r => ⟨Classical.arbitrary κ, fun _ => r, fun _ => rfl⟩
  have aux_sym_5944 : aux_sym_8261 (aux_sym_7789 w 0) = 0 := aux_sym_845 (by positivity)
  have aux_sym_10642 : (0 : F).val = 0 := rfl
  have hv1 : (1 : F).val = 1 := rfl
  have aux_sym_8036 : ¬ (0 : F) = 1 := by decide
  have add : ∀ (p q : (κ → F) → Fin w → F) (k : ℕ) (r : F), k < 2 ^ w → (∀ t, aux_sym_9419 (p · t)) → (∀ t, aux_sym_9419 (q · t)) →
      auxDef_9346 (6 * w + 1) fun y => aux_sym_294 (aux_sym_8261 (p y) = aux_sym_8261 (q y) + k + r.val) := fun p q k r hk hp hq =>
    aux_lem_33111 (aux_eq_lem_3576 w (a := q) (b := fun _ => aux_sym_7789 w k) (c := p) (ci := fun _ => r) hq (fun t => lc _) hp (lc r))
      fun y => by rw [aux_sym_845 hk]
  have cmp := ZmodFinsetNs5.aux_iff_lem_1013 w (a := (a · 0)) (b := fun _ => aux_sym_7789 w e) (ci := fun _ => 0) (co := c) (ha 0)
    (fun t => lc _) (lc 0) hc
  have z := fun t => lc (aux_sym_7789 w 0 t)
  have h3 := aux_lem_26413 (add (a · 1) (b · 1) 0 1 (by positivity) (ha 1) (hb 1))
    (add (b · 2) (a · 2) 0 1 (by positivity) (hb 2) (ha 2))
  have h4 := aux_lem_26413 (add (a · 0) (fun _ => aux_sym_7789 w 0) e 0 he (ha 0) z)
    (aux_lem_26413 (add (a · 1) (fun _ => aux_sym_7789 w 0) 0 0 (by positivity) (ha 1) z)
      (add (b · 2) (fun _ => aux_sym_7789 w 0) 0 0 (by positivity) (hb 2) z))
  have hif := aux_eq_lem_4352 hc h3 h4
  simp only [aux_eq_lem_10083] at hif
  have h0 := add (a · 0) (b · 0) 0 0 (by positivity) (ha 0) (hb 0)
  refine aux_lem_18852 (aux_lem_33111 (aux_lem_26413 cmp (aux_lem_26413 h0 hif)) fun y => aux_eq_lem_4920 ?_) (by omega)
  simp only [aux_sym_845 he, aux_sym_5944, aux_sym_10642, hv1, aux_sym_8036, and_false, or_false, Nat.add_zero, Nat.zero_add]

lemma aux_lem_6770 [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, aux_sym_9419 (a · i))
    (hb : ∀ i, aux_sym_9419 (b · i)) : auxDef_9346 (400 * (w + 1)) fun x =>
      aux_sym_294 (aux_sym_6093 e (fun i => aux_sym_8261 fun t => b x (i, t)) fun i => aux_sym_8261 fun t => a x (i, t)) := by
  have lit : ∀ {g : (ι → F) → F}, aux_sym_9419 g → aux_sym_9419 fun y : ι ⊕ Unit → F => g fun i => y (.inl i) := fun {g} hg => by
    obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have hc : aux_sym_9419 fun y : ι ⊕ Unit → F => y (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  refine aux_lem_18852 (card_lem_40 (aux_iff_lem_1144 he (a := fun y j t => a (fun i => y (.inl i)) (j, t))
    (b := fun y j t => b (fun i => y (.inl i)) (j, t)) (fun j t => lit (ha (j, t))) (fun j t => lit (hb (j, t))) hc)
    (fun x _ => aux_sym_294 (aux_sym_8261 (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp only [Fintype.card_unit]; omega)
  have hu : ∀ v : F, u = (fun _ => v) ↔ u () = v := fun v => ⟨fun h => h ▸ rfl, fun h => funext fun _ => h⟩
  simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_6093, hu]
  generalize aux_sym_8261 (fun t => a x (0, t)) = aux_sym_2105
  generalize aux_sym_8261 (fun t => a x (1, t)) = A1
  generalize aux_sym_8261 (fun t => a x (2, t)) = A2
  generalize aux_sym_8261 (fun t => b x (0, t)) = aux_sym_9577
  generalize aux_sym_8261 (fun t => b x (1, t)) = aux_sym_10729
  generalize aux_sym_8261 (fun t => b x (2, t)) = aux_sym_7296
  rcases aux_sym_5877 (u ()) with h | h <;> by_cases hlt : aux_sym_2105 < e <;> simp [h, hlt, aux_sym_294] <;> omega

private lemma iff_of_card_lem_7 {w : ℕ} (hX : card X < 2 ^ w) {μ σ : X → X} (hμ : μ.Involutive) (hσ : σ.Involutive)
    (o : X → F) (b : Fin 3 × X × Fin 3 × Fin w → F) :
    (((∀ z, (fun q : Fin 3 × Fin w => b (1, z, q.1, q.2)) = fun q => b (0, μ z, q.1, q.2)) ∧
        ∀ z, (fun q : Fin 3 × Fin w => b (2, z, q.1, q.2)) = fun q => b (1, σ z, q.1, q.2)) ∧
      ∀ j, aux_sym_6093 (aux_sym_9982 j) (fun i => aux_sym_8261 fun t => b (2, j, i, t)) (fun i => aux_sym_8261 fun t => b (0, j, i, t)) ∧
        (o j = 1 ↔ (aux_sym_8261 fun t => b (0, j, 0, t)) < (aux_sym_8261 fun t => b (1, j, 0, t)) ∨
          (aux_sym_8261 fun t => b (0, j, 0, t)) = (aux_sym_8261 fun t => b (1, j, 0, t)) ∧ (0 : F) = 1)) ↔
      (b = fun q => aux_sym_7789 w (auxDef_6614 (μ ∘ σ) (![q.2.1, μ q.2.1, μ (σ q.2.1)] q.1) q.2.2.1) q.2.2.2) ∧
        ∀ z, o z = aux_sym_389 μ σ z := by
  obtain ⟨hlt, hiff, -⟩ := card_iff_lem_7 ((hσ.toPerm σ).trans (hμ.toPerm μ))
  change ∀ y i, auxDef_6614 (μ ∘ σ) y i < card X at hlt
  change ∀ c : X → Fin 3 → ℕ, (∀ y, aux_sym_6093 (aux_sym_9982 y) (c (μ (σ y))) (c y)) ↔ c = auxDef_6614 (μ ∘ σ) at hiff
  have aux_sym_8036 : ¬ (0 : F) = 1 := by decide
  have hne' : ¬ (1 : F) = 0 := by decide
  have aux_sym_6589 : ∀ y i, (aux_sym_8261 fun t => aux_sym_7789 w (auxDef_6614 (μ ∘ σ) y i) t) = auxDef_6614 (μ ∘ σ) y i :=
    fun y i => aux_sym_845 ((hlt y i).trans hX)
  have ho : ∀ z, (o z = 1 ↔ auxDef_6614 (μ ∘ σ) z 0 < auxDef_6614 (μ ∘ σ) (μ z) 0) ↔ o z = aux_sym_389 μ σ z := by
    intro z
    unfold aux_sym_389
    rcases aux_sym_5877 (o z) with h | h <;> by_cases c : auxDef_6614 (μ ∘ σ) z 0 < auxDef_6614 (μ ∘ σ) (μ z) 0 <;> simp [h, c, aux_sym_294, aux_sym_8036, hne']
  constructor
  · rintro ⟨⟨f1, f2⟩, aux_sym_3807⟩
    have e1 : ∀ z i t, b (1, z, i, t) = b (0, μ z, i, t) := fun z i t => congrFun (f1 z) (i, t)
    have e2 : ∀ z i t, b (2, z, i, t) = b (0, μ (σ z), i, t) :=
      fun z i t => (congrFun (f2 z) (i, t)).trans (e1 _ _ _)
    have hN : (fun z i => aux_sym_8261 fun t => b (0, z, i, t)) = auxDef_6614 (μ ∘ σ) :=
      (hiff _).1 fun y => by simpa only [e2] using (aux_sym_3807 y).1
    have h0 : ∀ z i, (fun t => b (0, z, i, t)) = aux_sym_7789 w (auxDef_6614 (μ ∘ σ) z i) :=
      fun z i => aux_sym_4108 (congrFun (congrFun hN z) i)
    refine ⟨funext fun ⟨k, z, i, t⟩ => ?_, fun z => (ho z).1 ?_⟩
    · fin_cases k
      · exact congrFun (h0 z i) t
      · exact (e1 z i t).trans (congrFun (h0 _ i) t)
      · exact (e2 z i t).trans (congrFun (h0 _ i) t)
    · have := (aux_sym_3807 z).2
      simp only [e1, congrFun (congrFun hN z) 0, congrFun (congrFun hN (μ z)) 0, aux_sym_8036, and_false, or_false] at this
      exact this
  · rintro ⟨rfl, ho'⟩
    refine ⟨⟨fun z => rfl, fun z => rfl⟩, fun j => ⟨?_, ?_⟩⟩
    · show aux_sym_6093 (aux_sym_9982 j) (fun i => aux_sym_8261 fun t => aux_sym_7789 w (auxDef_6614 (μ ∘ σ) (μ (σ j)) i) t)
        (fun i => aux_sym_8261 fun t => aux_sym_7789 w (auxDef_6614 (μ ∘ σ) j i) t)
      simp only [aux_sym_6589]
      exact (hiff _).2 rfl j
    · show o j = 1 ↔ (aux_sym_8261 fun t => aux_sym_7789 w (auxDef_6614 (μ ∘ σ) j 0) t) < (aux_sym_8261 fun t => aux_sym_7789 w (auxDef_6614 (μ ∘ σ) (μ j) 0) t) ∨
        (aux_sym_8261 fun t => aux_sym_7789 w (auxDef_6614 (μ ∘ σ) j 0) t) = (aux_sym_8261 fun t => aux_sym_7789 w (auxDef_6614 (μ ∘ σ) (μ j) 0) t) ∧ (0 : F) = 1
      simp only [aux_sym_6589, aux_sym_8036, and_false, or_false]
      exact (ho j).2 (ho' j)

lemma card_eq_lem_28 [Fintype AuxStruct224] [Fintype aux_sym_9807] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → AuxStruct224 → F}
    {S : (ι → F) → X → aux_sym_9807 → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, aux_sym_9419 (T · z k)) (hS : ∀ z k, aux_sym_9419 (S · z k))
    (hr : ∀ z, aux_sym_9419 (r · z)) (hr' : ∀ z, aux_sym_9419 (r' · z)) (ho : ∀ z, aux_sym_9419 (o · z)) (μ σ : (ι → F) → X → X) :
    AuxStruct26 (fun x => aux_sym_5046 (T x) (r x) (μ x) ∧ aux_sym_5046 (S x) (r' x) (σ x))
      (20000 * card X * (card AuxStruct224 + card aux_sym_9807 + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = aux_sym_389 (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with hXe | h_step_49382
  · exact AuxStruct26.mono (AuxStruct26.aux_decl_157 (card_lem_107 (s := 0) (p := fun z x => o x z = aux_sym_389 (μ x) (σ x) z) fun z => isEmptyElim z)
      fun _ _ => Iff.rfl) (by simp) (fun _ _ => trivial) fun _ _ => Iff.rfl
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · have := Fintype.card_pos (α := X); rw [pow_zero] at hX; omega
    · exact h
  have hB : Nonempty (ι ⊕ Fin 3 × X × Fin 3 × Fin w) := ⟨.inr (0, Classical.arbitrary X, 0, ⟨0, hw⟩)⟩
  have lit : ∀ {g : (ι → F) → F}, aux_sym_9419 g → aux_sym_9419 fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => g fun i => y (.inl i) :=
    fun {g} hg => by obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have lb : ∀ q, aux_sym_9419 fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => y (.inr q) := fun q => ⟨.inr q, id, fun _ => rfl⟩
  have lc : ∀ c : F, aux_sym_9419 fun _ : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => c :=
    fun c => ⟨Classical.arbitrary _, fun _ => c, fun _ => rfl⟩
  have H1 := card_eq_lem_90 hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => T fun i => y (.inl i)) (r := fun y => r fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (0, z, q.1, q.2))) (o := fun y z q => y (.inr (1, z, q.1, q.2)))
    (fun z k => lit (hT z k)) (fun z => lit (hr z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => μ fun i => y (.inl i)
  have H2 := card_eq_lem_90 hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => S fun i => y (.inl i)) (r := fun y => r' fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (1, z, q.1, q.2))) (o := fun y z q => y (.inr (2, z, q.1, q.2)))
    (fun z k => lit (hS z k)) (fun z => lit (hr' z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => σ fun i => y (.inl i)
  have aux_sym_5587 := card_lem_107 fun z => aux_lem_26413 (aux_lem_6770 ((card_lt_lem_19 z).trans hX) (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) q => y (.inr (0, z, q.1, q.2)))
    (b := fun y q => y (.inr (2, z, q.1, q.2))) (fun _ => lb _) (fun _ => lb _))
    (ZmodFinsetNs5.aux_iff_lem_1013 w (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) t => y (.inr (0, z, 0, t))) (b := fun y t => y (.inr (1, z, 0, t)))
      (ci := fun _ => 0) (co := fun y => o (fun i => y (.inl i)) z) (fun _ => lb _) (fun _ => lb _) (lc 0) (lit (ho z)))
  have H := AuxStruct26.aux_decl_400 (P := fun y => aux_sym_5046 (T fun i => y (.inl i)) (r fun i => y (.inl i)) (μ fun i => y (.inl i)) ∧
      aux_sym_5046 (S fun i => y (.inl i)) (r' fun i => y (.inl i)) (σ fun i => y (.inl i)))
    (AuxStruct26.aux_decl_400 (AuxStruct26.mono H1 le_rfl (fun _ h => h.1) fun _ _ => Iff.rfl) (AuxStruct26.mono H2 le_rfl (fun _ h => h.1.2) fun _ _ => Iff.rfl))
    (AuxStruct26.aux_decl_157 aux_sym_5587 fun _ _ => Iff.rfl)
  refine AuxStruct26.mono (AuxStruct26.elim H (fun x q => aux_sym_7789 w (auxDef_6614 (μ x ∘ σ x) (![q.2.1, μ x q.2.1, μ x (σ x q.2.1)] q.1) q.2.2.1) q.2.2.2)
    ?_) ?_ (fun _ h => h) fun _ _ => Iff.rfl
  · intro x b hP
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact iff_of_card_lem_7 hX (fun z => hP.1.aux_sym_2919 z) (fun z => hP.2.aux_sym_2919 z) (o x) b
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have h1 : 1 ≤ (w + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have key : card X * (414 * w + 401) ≤ card X * (w + 2) ^ 2 * (8000 * w + 12000) := by
      calc card X * (414 * w + 401) ≤ card X * 1 * (8000 * w + 12000) := by rw [mul_one]; gcongr <;> omega
        _ ≤ _ := by gcongr
    nlinarith [key, Nat.zero_le (card X * (w + 2) ^ 2 * card AuxStruct224), Nat.zero_le (card X * (w + 2) ^ 2 * card aux_sym_9807)]

end
end aux_sym_4249.AuxNs385.AuxNs135
