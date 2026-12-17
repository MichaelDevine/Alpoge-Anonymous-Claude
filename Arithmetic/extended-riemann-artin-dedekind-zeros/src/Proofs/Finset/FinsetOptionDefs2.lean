module

public import Proofs.Convex.ConvexMeasureIntegral3
public import Proofs.Finset.FinsetCardLe18

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → AuxNs119} {q : A} {ϖ L : ℝ}

structure AuxNs1990 (k : A → AuxNs119) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem AuxNs1990.aux_sym_189 (h : AuxNs1990 k q ϖ) : 0 ≤ ϖ := by
  obtain ⟨a, -⟩ := h.left
  linarith [(h.box a).1, (h.box a).2.1]

private def hat (k : A → AuxNs119) (ϖ : ℝ) : A ⊕ Fin 2 → AuxNs119 := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem aux_eq_lem_12469 (h : AuxNs1990 k q ϖ) : aux_sym_9435 (hat k ϖ) - aux_sym_9435 k = ϖ / 2 - integralDef_3 k := by
  have hc := aux_eq_lem_10265 k (a := -ϖ) (a' := 0) (d := 0)
    (fun i => by simpa using h.box i) h.left ⟨q, h.right⟩
  have e : (![!₂[-ϖ, -0], !₂[0, -0]] : Fin 2 → AuxNs119) = ![!₂[-ϖ, 0], 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e] at hc
  rw [hat, hc, ← aux_eq_lem_12809]; ring

private def aux_sym_195 (ξ : E → ℝ) (L : ℝ) (k : A → AuxNs119) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : AuxNs119 :=
  aux_sym_9918 ξ L p.1 + hat k ϖ p.2

private def aux_sym_2084 (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem aux_eq_lem_7903 (v : Bool ⊕ E) : (aux_sym_2084 q v).1 = v := by
  rcases v with ((_ | _) | _) <;> rfl

private theorem aux_eq_lem_6607 (h : AuxNs1990 k q ϖ) (v : Bool ⊕ E) :
    aux_sym_195 ξ L k ϖ (aux_sym_2084 q v) = aux_sym_9918 ξ (L + k q 1) v := by
  rcases v with ((_ | _) | e) <;> ext i <;> fin_cases i <;>
    simp [aux_sym_195, aux_sym_2084, hat, aux_sym_9918, h.right, add_comm]

private theorem aux_eq_lem_5958 : aux_sym_195 ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := by
  simp [aux_sym_195, hat, aux_sym_9918]

private theorem aux_le_lem_2146 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) (hk : AuxNs1990 k q ϖ) :
    auxDef_3963 G (aux_sym_201 T) (aux_sym_195 ξ L k ϖ) (aux_sym_8607 (aux_sym_9018 T) {.inl true}ᶜ (aux_sym_9018 T (.inl false))) ≤
      G.val (aux_sym_2072 (auxDef_8697 T A) fun p => aux_sym_9918 ξ L p.1 + k p.2) +
        (ϖ / 2 - integralDef_3 k) * logDef_80 T (.inl false) := by
  haveI : Nonempty A := ⟨q⟩
  haveI := aux_nonempty_lem_91 h.ne
  letI := auxDef_5931 h
  have hs := aux_le_lem_9820 G (aux_sym_201 T) (aux_sym_9918 ξ L) (hat k ϖ) (B := {.inl true}ᶜ)
    (aux_lem_23718 h) (fun v _ => aux_lem_32431 h v) (Sum.elim (fun _ => -1) ξ) (by
      rintro (b | e) aux_sym_6589 (b' | e') hv' hle
      · obtain rfl : b = false := by simpa using aux_sym_6589
        obtain rfl : b' = false := by simpa using hv'
        exact le_rfl
      · obtain rfl : b = false := by simpa using aux_sym_6589
        exact aux_sym_8260 h e'
      · linarith [(h.range e).1, show ξ e ≤ -1 from hle]
      · exact aux_le_lem_3202 h hle) (u := .inl false) (by simp)
  rw [show hat k ϖ ∘ Sum.inl = k from rfl, aux_eq_lem_12469 hk, ← aux_eq_lem_15495] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  rw [aux_eq_lem_15065]
  refine aux_le_lem_8887 G _ fun ⟨v, i⟩ => ?_
  rcases i with a | i
  · exact Or.inr ⟨(v, a), rfl, le_rfl⟩
  · left; simp [aux_sym_8607]

private theorem aux_le_lem_9440 (hξ : ∀ e, 0 ≤ ξ e) (hk : AuxNs1990 k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ aux_sym_10069 (aux_sym_195 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (aux_sym_2084 q)) -
      aux_sym_10069 (aux_sym_195 ξ L k ϖ) (univ.image (aux_sym_2084 q)) := by
  have hH : 0 ≤ L + k q 1 := by linarith [(hk.box q).2.2]
  have he := option_eq_lem_12 (aux_sym_9918 ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [aux_sym_9918, hξ, hH]) !₂[-ϖ, 0] (by simp [hk.aux_sym_189, hH])
  rw [aux_eq_lem_11415 hH, abs_neg, abs_of_nonneg hk.aux_sym_189, neg_sq] at he
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + ϖ ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  refine le_trans (by linarith) (sub_le_sub
    (le_of_finset_lem_81 (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (aux_sym_9918 ξ (L + k q 1))) fun
      | none => ⟨_, by simp, aux_eq_lem_5958⟩
      | some v => ⟨aux_sym_2084 q v, by simp, aux_eq_lem_6607 hk v⟩)
    (le_of_convex_finset_lem (y' := aux_sym_9918 ξ (L + k q 1)) fun p hp => ?_))
  obtain ⟨v, -, rfl⟩ := mem_image.1 hp
  exact subset_convexHull ℝ _ ⟨v, (aux_eq_lem_6607 hk v).symm⟩

private theorem aux_le_lem_1786 (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : AuxNs1990 k q ϖ) (hL : 0 < L) :
    integralDef_5 k - k q 1 - aux_sym_9435 k * (Y / L) ^ 2 - aux_sym_9435 k * (ϖ / L) ≤
      aux_sym_10069 (aux_sym_195 ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (aux_sym_2084 q))) -
        aux_sym_10069 (aux_sym_195 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (aux_sym_2084 q)) := by
  haveI : Nonempty A := ⟨q⟩
  have hϖ := hk.aux_sym_189
  have hV := aux_sym_7701 k
  have hq := (hk.box q).2.2
  have hH : 0 < L + k q 1 := by linarith
  obtain ⟨base, hbase⟩ : ∃ b : Bool ⊕ E → AuxNs119,
      b = Function.update (aux_sym_9918 ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0] := ⟨_, rfl⟩
  have ht := option_le_of_norm_lem base (fun a => k a + -k q) (δ := aux_sym_9435 k) hH hϖ hY (by
      rintro ((_ | _) | e) <;> simp [hbase, aux_sym_9918, hϖ, hY]
      · linarith
      · constructor <;> linarith [hξ e]) ⟨q, add_neg_cancel _⟩ fun a =>
    ⟨by simp [(hk.box a).2.1, hk.right], by
      rw [← sub_eq_add_neg, ← dist_eq_norm, aux_eq_lem_11216]
      exact dist_le_lem_373 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have g1 : aux_sym_9435 k * (Y / (L + k q 1)) ^ 2 ≤ aux_sym_9435 k * (Y / L) ^ 2 := by gcongr; linarith
  have g2 : aux_sym_9435 k * (ϖ / (L + k q 1)) ≤ aux_sym_9435 k * (ϖ / L) := by gcongr; linarith
  rw [aux_eq_lem_13226 k (-k q), PiLp.neg_apply] at ht
  refine le_trans (by linarith) (sub_le_sub
    (le_of_finset_lem_81 (y' := Sum.elim base fun i => !₂[0, L + k q 1] + (k i + -k q)) fun i => ?_)
    (le_of_convex_finset_lem (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base) fun p hp =>
      subset_convexHull ℝ _ ?_))
  · rcases i with ((_ | _) | e) | a
    · exact ⟨aux_sym_2084 q (.inl false), by simp, by simp [aux_eq_lem_6607 hk, hbase]⟩
    · exact ⟨(.inl false, .inr 0), by simp, by simp [aux_eq_lem_5958, hbase]⟩
    · exact ⟨aux_sym_2084 q (.inr e), by simp, by simp [aux_eq_lem_6607 hk, hbase]⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i; fin_cases i <;> simp [aux_sym_195, hat, aux_sym_9918, hk.right] <;> ring
  · rcases mem_union.1 hp with hp | hp
    · rw [mem_singleton.1 hp, aux_eq_lem_5958]; exact ⟨some (.inl true), by simp [hbase]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [aux_eq_lem_6607 hk]
      rcases v with ((_ | _) | e)
      · exact ⟨some (.inl false), by simp [hbase]⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some (.inr e), by simp [hbase]⟩

private theorem aux_le_lem_9415 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) (hk : AuxNs1990 k q ϖ)
    (hL : 0 < L) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ (L + k q 1))) + ϖ / 2 * logDef_80 T (.inl false) +
        (integralDef_5 k - k q 1 - aux_sym_9435 k * (Y / L) ^ 2 - aux_sym_9435 k * (ϖ / L)) * logDef_80 T (.inl true) ≤
      auxDef_3963 G (aux_sym_201 T) (aux_sym_195 ξ L k ϖ) (aux_sym_8607 (aux_sym_9018 T) {.inl true}ᶜ (aux_sym_9018 T (.inl false))) := by
  haveI := aux_nonempty_lem_91 h.ne
  letI := auxDef_5931 h
  obtain ⟨κ, hκ⟩ : ∃ κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (AuxNs2836 T), κ = fun p =>
      if p ∈ univ.image (aux_sym_2084 q) then aux_sym_8607 (aux_sym_9018 T) {.inl true}ᶜ (aux_sym_9018 T (.inl false)) p else ⊤ :=
    ⟨_, rfl⟩
  have h_step_41720 : ∀ v, κ (aux_sym_2084 q v) = aux_sym_9018 T v := fun v => by
    simp only [hκ]; rw [if_pos (mem_image_of_mem _ (mem_univ v))]
    rcases v with ((_ | _) | e) <;> simp [aux_sym_8607, aux_sym_2084, aux_sym_8260 h]
  have h_step_30688 : ∀ p ∉ univ.image (aux_sym_2084 q), κ p = ⊤ := fun p hp => by simp only [hκ]; exact if_neg hp
  have hinv : ∀ p, AuxNs2368 Γ (κ p) := fun p => by
    by_cases hp : p ∈ univ.image (aux_sym_2084 q)
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp; rw [h_step_41720]; exact aux_lem_23718 h v
    · rw [h_step_30688 p hp]; exact aux_lem_6078
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => aux_eq_lem_7496 fun v => by
    have := hx (aux_sym_2084 q v); rwa [h_step_41720] at this
  have s0 : G.val (aux_sym_2072 T (aux_sym_9918 ξ (L + k q 1))) ≤ auxDef_3963 G (aux_sym_201 T) (aux_sym_195 ξ L k ϖ) κ := by
    rw [aux_eq_lem_13658]
    exact aux_le_lem_8887 G _ fun v => Or.inr ⟨aux_sym_2084 q v, aux_eq_lem_6607 hk v, (h_step_41720 v).le⟩
  have s1 := le_of_finset_lem_91 G (aux_sym_195 ξ L k ϖ) (aux_lem_30958 h) (aux_ne_zero_lem_242 h.ne) hinv hsep
    (aux_lem_23718 h (.inl false)) (aux_lem_32431 h (.inl false)) h_step_30688 (u := aux_sym_2084 q (.inl false))
    (mem_image_of_mem _ (mem_univ _)) (h_step_41720 _).le {(.inl false, .inr 0)}
  have s2 := le_of_finset_lem_91 G (aux_sym_195 ξ L k ϖ) (aux_lem_30958 h) (aux_ne_zero_lem_242 h.ne)
    (AuxNs2368.aux_sym_9594 hinv (aux_lem_23718 h (.inl false)) {(.inl false, .inr 0)})
    (fun x x' hx => hsep x x' fun p =>
      le_of_finset_lem_144 κ {(.inl false, .inr 0)} (aux_sym_9018 T (.inl false)) p (hx p))
    (aux_lem_23718 h (.inl true)) (aux_lem_32431 h (.inl true))
    (S := {(.inl false, .inr 0)} ∪ univ.image (aux_sym_2084 q))
    (fun p hp => by
      rw [eq_of_finset_lem_40 _ _ fun h' => hp (mem_union_left _ h')]
      exact h_step_30688 p fun h' => hp (mem_union_right _ h'))
    (u := aux_sym_2084 q (.inl true)) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (by rw [eq_of_finset_lem_40 _ _ (by simp [aux_sym_2084])]; exact (h_step_41720 _).le)
    (univ.image fun a => (.inl true, .inl a))
  have c1 := aux_le_lem_9440 (fun e => (h.range e).1) hk hL.le
  have c2 := aux_le_lem_1786 h.range h.aux_sym_7105 hk hL
  rw [← aux_eq_lem_15495] at s1 s2
  have m1 := mul_le_mul_of_nonneg_right c1 (aux_le_lem_8496 T (.inl false))
  have aux_sym_1112 := mul_le_mul_of_nonneg_right c2 (aux_le_lem_8496 T (.inl true))
  refine le_trans (by linarith)
    (s2.trans (aux_le_lem_9215 G _ _ fun p => le_of_finset_lem_84 (le_of_finset_lem_84 ?_ fun h' => ?_) fun h' => ?_))
  · simp only [hκ]; split_ifs; exacts [le_rfl, le_top]
  · rw [mem_singleton.1 h']; simp [aux_sym_8607]
  · obtain ⟨a, -, rfl⟩ := mem_image.1 h'; exact le_rfl

theorem aux_le_lem_1094 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) (hk : AuxNs1990 k q ϖ) (hL : 0 < L) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ (L + k q 1))) + integralDef_3 k * logDef_80 T (.inl false) +
        (integralDef_5 k - k q 1 - aux_sym_9435 k * (Y / L) ^ 2 - aux_sym_9435 k * (ϖ / L)) * logDef_80 T (.inl true) ≤
      G.val (aux_sym_2072 (auxDef_8697 T A) fun p => aux_sym_9918 ξ L p.1 + k p.2) := by
  linarith [aux_le_lem_2146 h G hk (L := L), aux_le_lem_9415 h G hk hL]

end aux_sym_4249.AuxNs65.AuxNs439
