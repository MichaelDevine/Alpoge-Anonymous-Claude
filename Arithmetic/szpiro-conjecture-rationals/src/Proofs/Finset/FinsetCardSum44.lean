module

public import Proofs.Finset.FinsetCardSumDefs2

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs3241
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def AuxNs2685 (s a : ℕ) (f : (ι → F) → aux_sym_7418) (g : (κ → F) → aux_sym_7418) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → aux_sym_7418) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧ auxDef_9346 s L ∧
    (∀ x, AuxNs5954 (L x)) ∧ (∀ k, aux_sym_9419 (r · k)) ∧ ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def AuxNs5900 (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → aux_sym_7418) : Prop :=
  AuxNs2685 s a (fun x : ι ⊕ μ → F => aux_sym_294 ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def aux_sym_352 (f : (ι → F) → aux_sym_7418) (g : (κ → F) → aux_sym_7418) (x : ι ⊕ κ → F) : aux_sym_7418 :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def aux_decl_615 (Q : Type) [Fintype Q] (f : (ι → F) → aux_sym_7418) (x : Q × ι → F) : aux_sym_7418 := ∏ q, f fun i => x (q, i)

lemma aux_lem_29762 {f : (κ → F) → F} (hf : aux_sym_9419 f) {r : (ι → F) → κ → F} (hr : ∀ k, aux_sym_9419 (r · k)) :
    aux_sym_9419 fun x => f (r x) := by
  obtain ⟨k, φ, e⟩ := hf
  simpa only [e] using (hr k).map φ

namespace AuxNs2685
variable {f f' : (ι → F) → aux_sym_7418} {g : (κ → F) → aux_sym_7418} {g' : (κ' → F) → aux_sym_7418}

lemma mono (H : AuxNs2685 s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : AuxNs2685 s' a' f g :=
  let ⟨A, i, L, r, c, p, o⟩ := H
  ⟨A, i, L, r, c.trans h2, aux_lem_18852 p h1, o⟩

lemma congr (H : AuxNs2685 s a f g) (e : ∀ x, f' x = f x) : AuxNs2685 s a f' g := by rwa [funext e]

lemma aux_decl_157 [IsEmpty κ] (H : auxDef_9346 s f) (hf : ∀ x, AuxNs5954 (f x)) (hg : ∀ y, g y = 1) : AuxNs2685 s 0 f g := by
  refine ⟨Empty, inferInstance, _, fun _ => isEmptyElim, by simp, aux_lem_20789 H .inl, fun _ => hf _, isEmptyElim,
    fun x => ?_⟩
  simp [hg]

lemma comp (H : AuxNs2685 s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, aux_sym_9419 (ρ · i)) :
    AuxNs2685 s a (fun x => f (ρ x)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  have hl : ∀ i, aux_sym_9419 fun x : ι' ⊕ A → F => Sum.elim (ρ fun j => x (.inl j)) (fun j => x (.inr j)) i := by
    rintro (i | i)
    exacts [(hρ i).aux_sym_9758 Sum.inl, .aux_sym_353 _]
  exact ⟨A, _, _, _, c, p.comp hl, fun _ => sg _, fun k => aux_lem_29762 (l k) hl, fun x => e _⟩

lemma target (H : AuxNs2685 s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, aux_sym_9419 (ρ · k)) (e' : ∀ y, g y = g' (ρ y)) :
    AuxNs2685 s a f g' := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  exact ⟨A, _, L, fun x => ρ (r x), c, p, sg, fun k => aux_lem_29762 (hρ k) l, fun x => by simp only [e, e']⟩

lemma mul (H : AuxNs2685 s a f g) (H' : AuxNs2685 s' a' f' g') :
    AuxNs2685 (s + s') (a + a') (fun x => f x * f' x) (aux_sym_352 g g') := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  obtain ⟨A', _, L', r', c', p', h_step_24422, l', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, _, fun x => Sum.elim (r fun i => x (i.map id .inl)) (r' fun i => x (i.map id .inr)),
    by rw [Fintype.card_sum]; omega, (aux_lem_20789 p (Sum.map id .inl)).mul (aux_lem_20789 p' (Sum.map id .inr)),
    fun _ => (sg _).mul (h_step_24422 _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(l k).aux_sym_9758 _, (l' k).aux_sym_9758 _]
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inl i : ι ⊕ A ⊕ A')) = Sum.elim x u :=
    fun u v => by ext (_ | _) <;> rfl
  have e2 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inr i : ι ⊕ A ⊕ A')) = Sum.elim x v :=
    fun u v => by ext (_ | _) <;> rfl
  rw [sum_eq_lem_922]
  simp only [e x, e' x, sum_mul_sum, e1, e2, aux_sym_352, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_mul_mul_comm ..

lemma aux_sym_39 [Fintype μ] {f : (ι ⊕ μ → F) → aux_sym_7418} (H : AuxNs2685 s a f g) :
    AuxNs2685 s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨μ ⊕ A, inferInstance, _, fun x => r fun i => x (Equiv.sumAssoc _ _ _ i), by rw [Fintype.card_sum]; omega,
    aux_lem_20789 p (Equiv.sumAssoc _ _ _), fun _ => sg _, fun k => (l k).aux_sym_9758 _, fun x => ?_⟩
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Equiv.sumAssoc ι μ A i)) = Sum.elim (Sum.elim x u) v :=
    fun u v => by ext ((_ | _) | _) <;> rfl
  rw [sum_eq_lem_922]
  simp only [e1, e]

lemma aux_decl_100 (Q : Type) [Fintype Q] (H : AuxNs2685 s a f g) : AuxNs2685 (card Q * s) (card Q * a) (aux_decl_615 Q f) (aux_decl_615 Q g) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨Q × A, inferInstance, _, fun x k => r (fun i => x (i.map (k.1, ·) (k.1, ·))) k.2,
    by rw [Fintype.card_prod]; gcongr, card_prod_lem_3 fun q : Q => aux_lem_20789 p (Sum.map (q, ·) (q, ·)),
    fun _ => AuxNs5954.aux_decl_100 fun _ => sg _, fun k => (l k.2).aux_sym_9758 _, fun x => ?_⟩
  have e1 : ∀ (u : Q × A → F) q, (fun i => Sum.elim x u (Sum.map (q, ·) (q, ·) i)) =
      Sum.elim (fun i => x (q, i)) fun i => u (q, i) := fun u q => by ext (_ | _) <;> rfl
  simp only [aux_decl_615, e, e1, ← prod_mul_distrib, ← sum_prod_eq_lem_34, ← sum_eq_lem_59]

lemma prod_lem_15 (T : ℕ) (H : AuxNs2685 s a f g) :
    AuxNs5492 s 0 a (fun x : zmodDef T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨A, _, _, r, c, aux_sym_4497.aux_decl_367 p, fun _ => AuxNs5954.aux_decl_100 fun _ => sg _, l, fun x => ?_⟩
  simp only [e, ← prod_mul_distrib, ← sum_prod_eq_lem_34]

lemma aux_lem_73 (H : AuxNs2685 s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, aux_sym_9419 (ρ · i)) :
    AuxNs2685 (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : aux_sym_9419 fun x : ι' ⊕ Unit → F => x (.inr ()) := .aux_sym_353 _
  have Z : AuxNs2685 1 0 (fun x : ι' ⊕ Unit → F => aux_sym_294 (x (.inr ()) = 0)) fun _ : Empty → F => 1 :=
    aux_decl_157 (aux_sym_8141 v v v fun a _ _ => a = 0) (fun _ => AuxNs5954.aux_sym_294 _) fun _ => rfl
  refine (((Z.mul (H.comp ρ hρ)).aux_sym_39.target (fun y k => y (.inr k)) (fun _ => .aux_sym_353 _) fun y => one_mul _).mono
    le_rfl (by simp)).congr fun x => ?_
  have e : ∀ b : Unit → F, b () = 0 ↔ b = 0 := fun b => ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [Sum.elim_inr, e, sum_eq_lem_921]

lemma aux_lem_58 {h_step_54886 : Type} {g'' : (h_step_54886 → F) → aux_sym_7418} (H : AuxNs2685 s a f (aux_sym_352 g (aux_sym_352 g' g''))) :
    AuxNs2685 s a f (aux_sym_352 (aux_sym_352 g g') g'') :=
  H.target (fun y k => y (Equiv.sumAssoc _ _ _ k)) (fun _ => .aux_sym_353 _) fun _ => (mul_assoc ..).symm

lemma aux_decl_83 {r : ℕ} (H : AuxNs2685 s a f (aux_sym_352 g (aux_decl_615 (Fin r) g))) : AuxNs2685 s a f (aux_decl_615 (Fin (r + 1)) g) :=
  H.target (fun y k => y (Fin.cases (.inl k.2) (fun q => .inr (q, k.2)) k.1)) (fun _ => .aux_sym_353 _) fun y => by
    simp only [aux_sym_352, aux_decl_615, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
end AuxNs2685

lemma AuxNs5900.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → aux_sym_7418} {g : (κ → F) → aux_sym_7418} {g' : (κ' → F) → aux_sym_7418}
    (H : AuxNs5900 s a φ g) (H' : AuxNs2685 s' a' f g') :
    AuxNs2685 (s + s') (card μ + (a + a')) (fun x => f (φ x)) (aux_sym_352 g g') :=
  (AuxNs2685.mul H (H'.comp (fun (x : ι ⊕ μ → F) k => x (.inr k)) fun _ => .aux_sym_353 _)).aux_sym_39.congr
    fun x => (sum_eq_lem_921 (φ x) f).symm

end
end aux_sym_4249.AuxNs385.AuxNs3241
