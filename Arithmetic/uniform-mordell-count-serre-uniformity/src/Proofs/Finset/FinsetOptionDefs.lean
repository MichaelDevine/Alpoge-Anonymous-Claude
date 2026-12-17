module

public import Proofs.Convex.ConvexMeasureIntegral
public import Proofs.Finset.FinsetCardLe

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → AuxNs119} {q : A} {ϖ L : ℝ}

structure AuxNs1990 (k : A → AuxNs119) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem AuxNs1990.aux_sym_189 (h : AuxNs1990 k q ϖ) : 0 ≤ ϖ := by linarith [(h.box q).1, h.right]

private def hat (k : A → AuxNs119) (ϖ : ℝ) : A ⊕ Fin 2 → AuxNs119 := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem aux_eq_lem_12469 (h : AuxNs1990 k q ϖ) : aux_sym_9435 (hat k ϖ) - aux_sym_9435 k = ϖ / 2 - integralDef_3 k := by
  have h1 := aux_eq_lem_10265 k (a := -ϖ) (a' := 0) (d := 0) (by simpa using h.box) h.left ⟨q, h.right⟩
  have h0 : (!₂[0, 0] : AuxNs119) = 0 := by ext i; fin_cases i <;> rfl
  rw [neg_zero, h0] at h1
  rw [hat, h1, ← aux_eq_lem_12809]
  ring

private def aux_sym_195 (ξ : E → ℝ) (L : ℝ) (k : A → AuxNs119) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : AuxNs119 :=
  aux_sym_9918 ξ L p.1 + hat k ϖ p.2

private def aux_sym_2084 (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem aux_eq_lem_7903 (v : Bool ⊕ E) : (aux_sym_2084 q v).1 = v := by rcases v with (_ | _) | e <;> rfl

private theorem aux_eq_lem_6607 (h : AuxNs1990 k q ϖ) (v : Bool ⊕ E) :
    aux_sym_195 ξ L k ϖ (aux_sym_2084 q v) = aux_sym_9918 ξ (L + k q 1) v := by
  rcases v with (_ | _) | e
  · exact add_zero _
  · ext i
    fin_cases i <;> simp [aux_sym_195, aux_sym_2084, hat, aux_sym_9918, h.right]
  · exact add_zero _

private theorem aux_eq_lem_5958 : aux_sym_195 ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := zero_add _

private theorem aux_le_lem_2146 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) (hk : AuxNs1990 k q ϖ) :
    auxDef_3963 G (aux_sym_201 T) (aux_sym_195 ξ L k ϖ) (aux_sym_8607 (aux_sym_9018 T) {.inl true}ᶜ (aux_sym_9018 T (.inl false))) ≤
      G.val (aux_sym_2072 (auxDef_8697 T A) fun p => aux_sym_9918 ξ L p.1 + k p.2) + (ϖ / 2 - integralDef_3 k) * logDef_80 T (.inl false) := by
  let := auxDef_5931 h
  have := aux_nonempty_lem_91 h.ne
  have : Nonempty A := ⟨q⟩
  have chain := aux_le_lem_9820 (Γ := Γ) G (aux_sym_201 T) (aux_sym_9918 ξ L) (hat k ϖ) (B := {.inl true}ᶜ) (aux_lem_23718 h)
    (fun v _ => aux_lem_32431 h v) (Sum.elim (fun _ => -1) ξ) (u := .inl false) ?_ (by simp)
  · have start : auxDef_3963 G (aux_sym_201 T) (aux_sym_195 ξ L k ϖ) (aux_sym_8607 (aux_sym_9018 T) {.inl true}ᶜ ⊤) ≤
        auxDef_3963 G (aux_sym_201 T) (fun p : (Bool ⊕ E) × A => aux_sym_9918 ξ L p.1 + k p.2) fun p => aux_sym_9018 T p.1 := by
      refine aux_le_lem_8887 G _ ?_
      rintro ⟨v, a | c⟩
      exacts [.inr ⟨(v, a), rfl, le_rfl⟩, .inl (by simp [aux_sym_8607])]
    rw [aux_eq_lem_15065, ← aux_eq_lem_12469 hk, aux_eq_lem_15495]
    exact chain.trans (add_le_add_left start _)
  · rintro ((_ | _) | e) aux_sym_6589 ((_ | _) | e') hv' hle
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 aux_sym_6589)
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv')
    exacts [le_rfl, aux_sym_8260 h e', absurd ((h.range e).1.trans hle) (by norm_num), aux_le_lem_3202 h hle]

private theorem aux_le_lem_9440 (hξ : ∀ e, 0 ≤ ξ e) (hk : AuxNs1990 k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ aux_sym_10069 (aux_sym_195 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (aux_sym_2084 q)) -
      aux_sym_10069 (aux_sym_195 ξ L k ϖ) (univ.image (aux_sym_2084 q)) := by
  have hH : 0 ≤ L + k q 1 := add_nonneg hL (hk.box q).2.2
  have edge := option_eq_lem_12 (aux_sym_9918 ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [aux_sym_9918, hH, hξ]) !₂[-ϖ, 0] (by simp [hH, hk.aux_sym_189])
  have h1 : aux_sym_10069 (aux_sym_195 ξ L k ϖ) (univ.image (aux_sym_2084 q)) ≤ aux_sym_9435 (aux_sym_9918 ξ (L + k q 1)) := le_of_convex_finset_lem fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact subset_convexHull ℝ _ ⟨v, (aux_eq_lem_6607 hk v).symm⟩
  have h2 : aux_sym_9435 (fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (aux_sym_9918 ξ (L + k q 1))) ≤
      aux_sym_10069 (aux_sym_195 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (aux_sym_2084 q)) := le_of_finset_lem_81 fun o => by
    rcases o with _ | v
    exacts [⟨_, by simp, aux_eq_lem_5958⟩, ⟨aux_sym_2084 q v, by simp, aux_eq_lem_6607 hk v⟩]
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + (-ϖ) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [aux_eq_lem_11415 hH, abs_neg, abs_of_nonneg hk.aux_sym_189] at edge
  linarith

private theorem aux_le_lem_1786 (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : AuxNs1990 k q ϖ) (hL : 0 < L) :
    integralDef_5 k - k q 1 - aux_sym_9435 k * (Y / L) ^ 2 - aux_sym_9435 k * (ϖ / L) ≤
      aux_sym_10069 (aux_sym_195 ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (aux_sym_2084 q))) -
        aux_sym_10069 (aux_sym_195 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (aux_sym_2084 q)) := by
  have : Nonempty A := ⟨q⟩
  have h_step_12701 : L ≤ L + k q 1 := le_add_of_nonneg_right (hk.box q).2.2
  let base : Bool ⊕ E → AuxNs119 := Function.update (aux_sym_9918 ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0]
  have hϖ := hk.aux_sym_189
  have h_step_26704 : ∀ e, -ϖ ≤ ξ e := fun e => (neg_nonpos.2 hϖ).trans (hξ e).1
  have top := option_le_of_norm_lem base (fun a => k a + -k q) (δ := aux_sym_9435 k) (hL.trans_le h_step_12701) hϖ hY
    (by rintro ((_ | _) | e) <;> simp [base, aux_sym_9918, hϖ, hY, hξ, h_step_26704, (neg_nonpos.2 hϖ).trans hY])
    ⟨q, add_neg_cancel _⟩ fun a => ⟨by simpa [hk.right] using (hk.box a).2.1, by
      rw [← sub_eq_add_neg, ← dist_eq_norm, aux_eq_lem_11216]
      exact dist_le_lem_373 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have h1 : aux_sym_10069 (aux_sym_195 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (aux_sym_2084 q)) ≤
      aux_sym_9435 fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base := le_of_convex_finset_lem fun p hp => by
    refine subset_convexHull ℝ _ ?_
    rcases mem_union.1 hp with hp | hp
    · exact ⟨some (.inl true), by rw [mem_singleton.1 hp, aux_eq_lem_5958]; simp [base]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [aux_eq_lem_6607 hk]
      by_cases aux_sym_6589 : v = .inl true
      exacts [⟨none, by rw [aux_sym_6589]; rfl⟩, ⟨some v, Function.update_of_ne aux_sym_6589 ..⟩]
  have h2 : aux_sym_9435 (Sum.elim base fun a => !₂[0, L + k q 1] + (k a + -k q)) ≤
      aux_sym_10069 (aux_sym_195 ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
        ({(.inl false, .inr 0)} ∪ univ.image (aux_sym_2084 q))) := le_of_finset_lem_81 fun i => by
    rcases i with v | a
    · by_cases aux_sym_6589 : v = .inl true
      · exact ⟨(.inl false, .inr 0), by simp, by rw [aux_eq_lem_5958, aux_sym_6589]; simp [base]⟩
      · exact ⟨aux_sym_2084 q v, by simp, (aux_eq_lem_6607 hk v).trans (Function.update_of_ne aux_sym_6589 ..).symm⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i
      fin_cases i <;> simp [aux_sym_195, hat, aux_sym_9918, hk.right]
      ring
  have hV := aux_sym_7701 k
  have hH := hL.trans_le h_step_12701
  have e1 : aux_sym_9435 k * (Y / (L + k q 1)) ^ 2 ≤ aux_sym_9435 k * (Y / L) ^ 2 := by gcongr
  have e2 : aux_sym_9435 k * (ϖ / (L + k q 1)) ≤ aux_sym_9435 k * (ϖ / L) := by gcongr
  rw [aux_eq_lem_13226, PiLp.neg_apply] at top
  linarith

private theorem aux_le_lem_9415 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) (hk : AuxNs1990 k q ϖ) (hL : 0 < L) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ (L + k q 1))) + ϖ / 2 * logDef_80 T (.inl false) +
        (integralDef_5 k - k q 1 - aux_sym_9435 k * (Y / L) ^ 2 - aux_sym_9435 k * (ϖ / L)) * logDef_80 T (.inl true) ≤
      auxDef_3963 G (aux_sym_201 T) (aux_sym_195 ξ L k ϖ) (aux_sym_8607 (aux_sym_9018 T) {.inl true}ᶜ (aux_sym_9018 T (.inl false))) := by
  let := auxDef_5931 h
  let S : Finset ((Bool ⊕ E) × (A ⊕ Fin 2)) := univ.image (aux_sym_2084 q)
  have hS : ∀ v, aux_sym_2084 q v ∈ S := fun v => mem_image_of_mem _ (mem_univ v)
  let κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (AuxNs2836 T) := fun p => if p ∈ S then aux_sym_9018 T p.1 else ⊤
  have hκ : ∀ v, κ (aux_sym_2084 q v) = aux_sym_9018 T v := fun v => (ite_eq_left (hS v)).trans (by rw [aux_eq_lem_7903])
  have hinv : ∀ p, AuxNs2368 Γ (κ p) := fun p => by
    simp only [κ]
    split_ifs
    exacts [aux_lem_23718 h _, aux_lem_6078]
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => aux_eq_lem_7496 fun v => hκ v ▸ hx (aux_sym_2084 q v)
  have start : auxDef_3963 G (aux_sym_201 T) (aux_sym_9918 ξ (L + k q 1)) (aux_sym_9018 T) ≤ auxDef_3963 G (aux_sym_201 T) (aux_sym_195 ξ L k ϖ) κ :=
    aux_le_lem_8887 G _ fun v => .inr ⟨aux_sym_2084 q v, aux_eq_lem_6607 hk v, (hκ v).le⟩
  have corner := le_of_finset_lem_91 G (aux_sym_195 ξ L k ϖ) (aux_lem_30958 h) (aux_ne_zero_lem_242 h.ne) hinv hsep
    (aux_lem_23718 h (.inl false)) (aux_lem_32431 h _) (S := S) (fun p hp => ite_eq_right hp) (hS _) (hκ _).le
    {(.inl false, .inr 0)}
  set κ' := aux_sym_9594 κ {(.inl false, .inr 0)} (aux_sym_9018 T (.inl false))
  have top := le_of_finset_lem_91 G (aux_sym_195 ξ L k ϖ) (κ := κ') (aux_lem_30958 h) (aux_ne_zero_lem_242 h.ne)
    (AuxNs2368.aux_sym_9594 hinv (aux_lem_23718 h _) _) (fun x x' hx => hsep x x' fun p => le_of_finset_lem_144 κ _ _ p (hx p))
    (aux_lem_23718 h (.inl true)) (aux_lem_32431 h _) (S := {(.inl false, .inr 0)} ∪ S)
    (fun p hp => by
      rw [mem_union, not_or] at hp
      exact (eq_of_finset_lem_40 κ _ hp.1).trans (ite_eq_right hp.2))
    (mem_union_right _ (hS _)) ((le_of_finset_lem_144 ..).trans (hκ _).le) (univ.image fun a => (.inl true, .inl a))
  have drop := aux_le_lem_9215 G (aux_sym_201 T) (aux_sym_195 ξ L k ϖ) (κ := aux_sym_8607 (aux_sym_9018 T) {.inl true}ᶜ (aux_sym_9018 T (.inl false)))
    (κ' := aux_sym_9594 κ' (univ.image fun a => (.inl true, .inl a)) (aux_sym_9018 T (.inl true))) fun p => by
      refine le_of_finset_lem_84 (le_of_finset_lem_84 ?_ fun hp => ?_) fun hp => ?_
      · by_cases hp : p ∈ S
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
          rw [hκ]
          rcases v with (_ | _) | e <;> simp [aux_sym_8607, aux_sym_2084, aux_sym_8260 h]
        · exact le_top.trans (ite_eq_right hp).ge
      · simp [mem_singleton.1 hp, aux_sym_8607]
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        exact le_rfl
  rw [← aux_eq_lem_15495] at corner top
  rw [aux_eq_lem_13658]
  linarith [mul_le_mul_of_nonneg_right (aux_le_lem_9440 (fun e => (h.range e).1) hk hL.le) (aux_le_lem_8496 T (.inl false)),
    mul_le_mul_of_nonneg_right (aux_le_lem_1786 h.range h.aux_sym_7105 hk hL) (aux_le_lem_8496 T (.inl true))]

theorem aux_le_lem_1094 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) (hk : AuxNs1990 k q ϖ) (hL : 0 < L) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ (L + k q 1))) + integralDef_3 k * logDef_80 T (.inl false) +
        (integralDef_5 k - k q 1 - aux_sym_9435 k * (Y / L) ^ 2 - aux_sym_9435 k * (ϖ / L)) * logDef_80 T (.inl true) ≤
      G.val (aux_sym_2072 (auxDef_8697 T A) fun p => aux_sym_9918 ξ L p.1 + k p.2) := by
  linarith [aux_le_lem_2146 (L := L) h G hk, aux_le_lem_9415 h G hk hL]

end aux_sym_4249.AuxNs65.AuxNs439
