module

public import Proofs.Finset.FinsetCardOptionDefs4

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs228
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace aux_sym_1921
variable (C : aux_sym_1921 π)
def aux_sym_8561 (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev aux_sym_96 := {p : J × Bool // ¬ C.aux_sym_8154 p.2 p.1}
lemma aux_iff_lem_1839 (p : J × Bool) : C.aux_sym_8561 p = p ↔ C.σ p.2 p.1 = p.1 := by
  simp [aux_sym_8561, Prod.ext_iff]
lemma aux_eq_lem_13882 (p : J × Bool) : C.aux_sym_8561 (C.aux_sym_8561 p) = p := by
  simp [aux_sym_8561, C.inv]
lemma aux_sym_71 (p : J × Bool) : C.aux_sym_8561 (C.aux_sym_8561 p) = p ∧ (C.aux_sym_8561 p = p → ¬ C.aux_sym_8154 p.2 p.1) ∧
    (C.aux_sym_8561 p ≠ p → (¬ C.aux_sym_8154 (C.aux_sym_8561 p).2 (C.aux_sym_8561 p).1 ↔ ¬ ¬ C.aux_sym_8154 p.2 p.1)) := by
  exact ⟨C.aux_eq_lem_13882 p, fun e r => C.aux_ne_lem_83 r ((C.aux_iff_lem_1839 p).1 e),
    fun n => not_congr (C.aux_iff_lem_1471 (mt (C.aux_iff_lem_1839 p).2 n))⟩
def rep (p : J × Bool) : C.aux_sym_96 :=
  if h : C.aux_sym_8154 p.2 p.1 then ⟨C.aux_sym_8561 p, fun t => (C.aux_iff_lem_1471 (C.aux_ne_lem_83 h)).1 t h⟩ else ⟨p, h⟩
lemma aux_eq_lem_15356 (r : C.aux_sym_96) : C.rep r.1 = r := by
  simp [rep, r.2]
lemma aux_eq_lem_10100 (p : J × Bool) : C.rep (C.aux_sym_8561 p) = C.rep p := by
  by_cases e : C.aux_sym_8561 p = p
  · rw [e]
  have t := C.aux_iff_lem_1471 (mt (C.aux_iff_lem_1839 p).2 e)
  unfold rep
  by_cases r : C.aux_sym_8154 p.2 p.1 <;> simp_all [aux_sym_1921.aux_sym_8561, C.inv]
lemma aux_sym_5137 (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.aux_sym_8561 p := by
  unfold rep; split_ifs <;> simp

lemma sum_eq_lem_303 {V : Type} [Fintype V] (G : (J × Bool → V) → aux_sym_7418) :
    ∑ m : J × Bool → V, aux_sym_294 (∀ p, m p = m (C.aux_sym_8561 p)) * G m =
      ∑ μ : C.aux_sym_96 → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun μ p => μ (C.rep p)) (fun μ ν e => funext fun r => by
    simpa [C.aux_eq_lem_15356] using congrFun e r.1) _ _ (fun m hm => ?_) fun μ => by simp [C.aux_eq_lem_10100]).symm
  rw [aux_sym_7818 fun hs => hm ⟨fun r => m r.1, funext fun p => ?_⟩, zero_mul]
  rcases C.aux_sym_5137 p with e | e <;> simp [e, ← hs]
end aux_sym_1921

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
  (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (aux_sym_5465 R w ⊕ Bool × L → F) → aux_sym_7418) (c : J → Option (Bool × Fin τ) → F)

def aux_sym_10171 (x : J × Bool × L → F) (y : (J × aux_sym_9112 R) × aux_sym_9070 R τ w → F) : aux_sym_7418 :=
  ∏ j, aux_sym_10849 e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def aux_sym_180 (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def aux_sym_1921.aux_sym_120 (C : aux_sym_1921 π) (m : J × Bool → aux_sym_5465 R w → F) : (J × aux_sym_9112 R) × aux_sym_9070 R τ w → F :=
  aux_sym_69 e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def aux_sym_1921.aux_sym_283 (C : aux_sym_1921 π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : aux_sym_5465 R w → F) : aux_sym_7418 :=
  if C.aux_sym_8561 r = r then aux_sym_294 (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.aux_sym_8561 r) r)))

def auxDef_13779 : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma aux_eq_zero_lem_1414 (h2 : auxDef_13779 A) {g g' m x} (h : aux_decl_771 A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  have t0 := (aux_sym_5877 _).resolve_right t
  unfold aux_decl_771 at h
  split_ifs at h
  iterate 2 exact h2 _ (m ∘ Sum.inl) (m ∘ Sum.inr) x (by rwa [Sum.elim_comp_inl_inr]) j i t0
  rw [(aux_lem_23864 h).1]; rfl

lemma iff_of_card_lem (hk : card J ≤ 2 ^ k) (h : AuxNs5963 c π) (C : aux_sym_1921 π) (y : (J × aux_sym_9112 R) × aux_sym_9070 R τ w → F)
    (m : J → Bool × aux_sym_5465 R w → F) :
    (∀ j, optionDef_53 e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = aux_sym_69 e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun H => funext fun p => (H p.1.1).1 (p.1.2, p.2), ?_⟩
  rintro rfl j
  refine ⟨fun _ => rfl, ?_, fun t p => ?_⟩
  · simpa [funext (C.eq_of_card_lem_5 hk j _)] using (C.aux_sym_5829 C.a).2 rfl (π⁻¹ j)
  · have : π⁻¹ j = j := Equiv.Perm.inv_eq_iff_eq.2 (h.idle j t).symm
    simp [aux_sym_1921.u, this]

theorem aux_sym_110 (hk : card J ≤ 2 ^ k) (h2 : auxDef_13779 A) (h : AuxNs5963 c π) (C : aux_sym_1921 π) (x y) :
    aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y = ∑ v, ∑ m : J × Bool → aux_sym_5465 R w → F, aux_sym_294 (∀ p, m p = m (C.aux_sym_8561 p)) *
      (aux_sym_294 (y = C.aux_sym_120 e₁ e₂ e₃ c m) *
        ∏ p, aux_decl_771 A (aux_sym_294 (C.aux_sym_8154 p.2 p.1)) (aux_sym_294 (C.aux_sym_8154 p.2 (C.σ p.2 p.1))) (m p) (aux_sym_180 x v p)) := by
  simp only [aux_sym_10171, aux_sym_10849, Fintype.prod_sum, Finset.sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_eq_lem_59]
  · refine Fintype.sum_congr _ _ fun v => ?_
    rw [sum_eq_lem_593]
    refine Fintype.sum_congr _ _ fun m => ?_
    simp only [aux_sym_118, prod_mul_distrib, prod_eq_lem_128, Sum.elim_inl, Sum.elim_inr, C.aux_sym_7378 hk,
      Bool.cond_true, Bool.cond_false, Fintype.prod_prod_type, aux_sym_180, aux_sym_1921.aux_sym_120]
    rw [aux_eq_lem_4920 (iff_of_card_lem e₁ e₂ e₃ hk h C y _),
      mul_comm (aux_sym_294 (∀ p : J × Bool, m p = m (C.aux_sym_8561 p)))]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
    rw [aux_lem_23864 (left_ne_zero_of_mul z), eq_of_card_lem_12 e₁ e₂ e₃ hk h C _ fun s j i l t => aux_eq_zero_lem_1414 h2
      (prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul z) j (mem_univ _)) s
        (mem_univ _)) i l t]
    exact aux_eq_lem_4920 ⟨fun H p => funext fun q => H p.2 p.1 q, fun H s j q => congrFun (H (j, s)) q⟩
  · intro U hU
    refine Finset.sum_eq_zero fun V _ => Finset.sum_eq_zero fun M _ => ?_
    by_contra n
    have ok := fun j => aux_lem_23864 (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul n) j (mem_univ j)))
    have hy : y = aux_sym_69 e₁ e₂ e₃ c U M := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact hU (aux_eq_lem_3202 e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2)
      (hy ▸ right_ne_zero_of_mul n))

lemma prod_lem_46 (C : aux_sym_1921 π) (μ : C.aux_sym_96 → aux_sym_5465 R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, aux_decl_771 A (aux_sym_294 (C.aux_sym_8154 p.2 p.1)) (aux_sym_294 (C.aux_sym_8154 p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.aux_sym_96, C.aux_sym_283 A X r (μ r) := by
  rw [prod_pair C.aux_sym_71]
  refine Finset.prod_congr (by ext; simp) fun r _ => ?_
  rw [C.aux_eq_lem_10100, C.aux_eq_lem_15356]
  have z : (0 : F) ≠ 1 := by decide
  by_cases e : C.aux_sym_8561 r.1 = r.1
  · simp [aux_decl_771, aux_sym_1921.aux_sym_283, e, (C.aux_iff_lem_1839 _).1 e, r.2, z, funext_iff]
  · have e' : C.σ r.1.2 r.1.1 ≠ r.1.1 := mt (C.aux_iff_lem_1839 _).2 e
    simp [aux_decl_771, aux_sym_1921.aux_sym_283, aux_sym_1921.aux_sym_8561, e', r.2, z, C.aux_iff_lem_1471 e', C.inv, Prod.ext_iff, mul_comm]

theorem sum_prod_of_card_lem_4 (hk : card J ≤ 2 ^ k) (h2 : auxDef_13779 A) (h : AuxNs5963 c π) (C : aux_sym_1921 π) (x)
    (G : ((J × aux_sym_9112 R) × aux_sym_9070 R τ w → F) → aux_sym_7418) : ∑ y, G y * (aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y) =
      ∑ v, ∑ μ : C.aux_sym_96 → aux_sym_5465 R w → F, G (C.aux_sym_120 e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.aux_sym_96, C.aux_sym_283 A (aux_sym_180 x v) r (μ r) := by
  simp only [aux_sym_110 e₁ e₂ e₃ hk h2 h C, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun v => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (aux_sym_294 (_ = _)), sum_eq_lem_921]
  simp only [mul_left_comm (G _), C.sum_eq_lem_303, prod_lem_46]

lemma eq_of_card_lem_24 (hk : card J ≤ 2 ^ k) (h2 : auxDef_13779 A) (h : AuxNs5963 c π) (C : aux_sym_1921 π) {x y}
    (n : aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y ≠ 0) :
    ∃ m : J × Bool → aux_sym_5465 R w → F, (∀ p, m p = m (C.aux_sym_8561 p)) ∧ y = C.aux_sym_120 e₁ e₂ e₃ c m := by
  rw [aux_sym_110 e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, aux_lem_23864 (left_ne_zero_of_mul n), aux_lem_23864 (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma sum_eq_lem_637 (C : aux_sym_1921 π) (x : J × Bool × L → F) :
    (aux_sym_294 (∀ y i, x (y, false, i) = x (π y, true, i)) : aux_sym_7418) =
      ∑ v, aux_sym_294 (∀ p i, aux_sym_180 x v p (false, i) = aux_sym_180 x v (C.aux_sym_8561 p) (true, i)) := by
  refine (sum_eq_lem_771 (fun v H y i => ?_) fun H => ⟨fun q => x (C.σ false q.1, false, q.2),
    ?_, fun v H' => funext fun q => ?_⟩).symm
  · simpa [aux_sym_180, aux_sym_1921.aux_sym_8561, C.comp] using (H (y, false) i).trans (H (C.σ false y, true) i)
  · rintro ⟨y, _ | _⟩ i <;> simp [aux_sym_180, aux_sym_1921.aux_sym_8561, C.inv, H, ← C.comp]
  · simpa [aux_sym_180, aux_sym_1921.aux_sym_8561, C.inv] using (H' (C.σ false q.1, false) q.2).symm

end
end aux_sym_4249.AuxNs385.AuxNs228
