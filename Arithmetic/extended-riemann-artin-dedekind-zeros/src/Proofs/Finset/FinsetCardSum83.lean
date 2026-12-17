module

public import Proofs.Finset.FinsetCardSumDefs4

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
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → aux_sym_7418) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    auxDef_9346 s L ∧ (∀ x, AuxNs5954 (L x)) ∧ (∀ k, aux_sym_9419 (r · k)) ∧
    ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def AuxNs5900 (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → aux_sym_7418) : Prop :=
  AuxNs2685 s a (fun x : ι ⊕ μ → F => aux_sym_294 ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def aux_sym_352 (f : (ι → F) → aux_sym_7418) (g : (κ → F) → aux_sym_7418) (x : ι ⊕ κ → F) : aux_sym_7418 :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def aux_decl_615 (Q : Type) [Fintype Q] (f : (ι → F) → aux_sym_7418) (x : Q × ι → F) : aux_sym_7418 := ∏ q, f fun i => x (q, i)

lemma aux_lem_29762 {f : (κ → F) → F} (hf : aux_sym_9419 f) {r : (ι → F) → κ → F} (hr : ∀ k, aux_sym_9419 (r · k)) :
    aux_sym_9419 fun x => f (r x) :=
  let ⟨k, φ, e⟩ := hf; let ⟨i, ψ, e'⟩ := (hr k).map φ; ⟨i, ψ, fun x => (e _).trans (e' x)⟩

namespace AuxNs2685
variable {f f' : (ι → F) → aux_sym_7418} {g : (κ → F) → aux_sym_7418} {g' : (κ' → F) → aux_sym_7418}

lemma mono (H : AuxNs2685 s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : AuxNs2685 s' a' f g :=
  let ⟨A, i, L, r, hA, hL, R⟩ := H; ⟨A, i, L, r, hA.trans h2, aux_lem_18852 hL h1, R⟩

lemma congr (H : AuxNs2685 s a f g) (e : ∀ x, f' x = f x) : AuxNs2685 s a f' g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, h⟩ := H; ⟨A, i, L, r, hA, hL, hs, hr, fun x => (e x).trans (h x)⟩

lemma aux_decl_157 [IsEmpty κ] (H : auxDef_9346 s f) (hf : ∀ x, AuxNs5954 (f x)) (hg : ∀ y, g y = 1) : AuxNs2685 s 0 f g := by
  refine ⟨Empty, inferInstance, fun x => f fun i => x (.inl i), fun _ => isEmptyElim, by simp,
    aux_lem_20789 H Sum.inl, fun _ => hf _, isEmptyElim, fun x => ?_⟩
  simp [hg]

lemma comp (H : AuxNs2685 s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, aux_sym_9419 (ρ · i)) :
    AuxNs2685 s a (fun x => f (ρ x)) g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  have hσ : ∀ j, aux_sym_9419 fun y : ι' ⊕ A → F => Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr) j := by
    rintro (i | b)
    exacts [(hρ i).aux_sym_9758 _, .aux_sym_353 _]
  ⟨A, _, fun y => L (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)),
    fun y => r (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)), hA, aux_sym_5976.comp hL hσ,
    fun _ => hs _, fun k => aux_lem_29762 (hr k) hσ, fun x => e (ρ x)⟩

lemma target (H : AuxNs2685 s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, aux_sym_9419 (ρ · k))
    (e' : ∀ y, g y = g' (ρ y)) :
    AuxNs2685 s a f g' :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  ⟨A, i, L, fun x => ρ (r x), hA, hL, hs, fun k => aux_lem_29762 (hρ k) hr,
    fun x => by simp [e, e']⟩

lemma mul (H : AuxNs2685 s a f g) (H' : AuxNs2685 s' a' f' g') :
    AuxNs2685 (s + s') (a + a') (fun x => f x * f' x) (aux_sym_352 g g') := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, fun y => L (y ∘ Sum.map id .inl) * L' (y ∘ Sum.map id .inr),
    fun y => Sum.elim (r (y ∘ Sum.map id .inl)) (r' (y ∘ Sum.map id .inr)),
    by simp; omega, aux_sym_5976.mul (aux_lem_20789 hL _) (aux_lem_20789 hL' _),
    fun y => (hs _).mul (hs' _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(hr k).aux_sym_9758 _, (hr' k).aux_sym_9758 _]
  · dsimp only
    rw [e, e', sum_mul_sum, sum_eq_lem_922]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [Sum.elim_comp_map, aux_sym_352]
    ring

lemma aux_sym_39 [Fintype μ] {f : (ι ⊕ μ → F) → aux_sym_7418} (H : AuxNs2685 s a f g) :
    AuxNs2685 s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  have h (x : ι → F) b u : (fun j => Sum.elim x (Sum.elim b u) (Equiv.sumAssoc ι μ A j))
      = Sum.elim (Sum.elim x b) u := by
    funext j; rcases j with (_ | _) | _ <;> rfl
  refine ⟨μ ⊕ A, inferInstance, fun y => L fun j => y (Equiv.sumAssoc ι μ A j),
    fun y => r fun j => y (Equiv.sumAssoc ι μ A j), by simp; omega,
    aux_lem_20789 hL (Equiv.sumAssoc ι μ A), fun _ => hs _, fun k => (hr k).aux_sym_9758 (Equiv.sumAssoc ι μ A),
    fun x => ?_⟩
  simp only [e, sum_eq_lem_922, h]

lemma aux_decl_100 (Q : Type) [Fintype Q] (H : AuxNs2685 s a f g) :
    AuxNs2685 (card Q * s) (card Q * a) (aux_decl_615 Q f) (aux_decl_615 Q g) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨Q × A, inferInstance, fun y => ∏ q, L (y ∘ Sum.map (q, ·) (q, ·)),
    fun y p => r (y ∘ Sum.map (p.1, ·) (p.1, ·)) p.2,
    by simpa using Nat.mul_le_mul_left _ hA,
    card_prod_lem_3 fun q => aux_lem_20789 hL (Sum.map (q, ·) (q, ·)), fun _ => AuxNs5954.aux_decl_100 fun _ => hs _,
    fun p => (hr p.2).aux_sym_9758 (Sum.map (p.1, ·) (p.1, ·)), fun x => ?_⟩
  simp only [aux_decl_615, e, Sum.elim_comp_map, ← prod_mul_distrib]
  rw [← sum_prod_eq_lem_34, ← sum_eq_lem_59]
  rfl

lemma prod_lem_15 (T : ℕ) (H : AuxNs2685 s a f g) :
    AuxNs5492 s 0 a (fun x : zmodDef T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, _, fun x => ∏ c, L (x c), r, hA, aux_sym_4497.aux_decl_367 hL, fun _ => AuxNs5954.aux_decl_100 fun _ => hs _, hr,
    fun x => ?_⟩
  simp only [e, ← sum_prod_eq_lem_34, prod_mul_distrib]

lemma aux_lem_73 (H : AuxNs2685 s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, aux_sym_9419 (ρ · i)) :
    AuxNs2685 (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : aux_sym_9419 fun y : ι' ⊕ Unit → F => y (.inr ()) := .aux_sym_353 _
  have Z : AuxNs2685 1 0 (fun y : ι' ⊕ Unit → F => aux_sym_294 (y (.inr ()) = 0))
      fun _ : Empty → F => (1 : aux_sym_7418) :=
    aux_decl_157 (aux_sym_8141 v v v fun b _ _ => b = 0) (fun _ => AuxNs5954.aux_sym_294 _) fun _ => rfl
  refine ((((Z.mul (H.comp ρ hρ)).aux_sym_39).target (fun y k => y (.inr k)) (fun k => .aux_sym_353 _)
    fun y => by simp [aux_sym_352]).mono le_rfl (by simp)).congr fun x => (sum_eq_lem_921 (0 : Unit → F)
    fun b => f (ρ (Sum.elim x b))).symm.trans
    (sum_congr rfl fun b _ => ?_)
  rw [funext_iff, Unique.forall_iff]
  rfl

lemma aux_lem_58 {h_step_54886 : Type} {g'' : (h_step_54886 → F) → aux_sym_7418} (H : AuxNs2685 s a f (aux_sym_352 g (aux_sym_352 g' g''))) :
    AuxNs2685 s a f (aux_sym_352 (aux_sym_352 g g') g'') :=
  H.target (fun y j => y (Equiv.sumAssoc κ κ' h_step_54886 j)) (fun _ => aux_sym_9419.aux_sym_353 _) fun y => by
    simp [aux_sym_352, mul_assoc]

lemma aux_decl_83 {r : ℕ} (H : AuxNs2685 s a f (aux_sym_352 g (aux_decl_615 (Fin r) g))) :
    AuxNs2685 s a f (aux_decl_615 (Fin (r + 1)) g) :=
  H.target (fun y p => y (if h : p.1 = 0 then .inl p.2 else .inr (p.1.pred h, p.2)))
    (fun _ => .aux_sym_353 _) fun y => by simp [aux_sym_352, aux_decl_615, Fin.prod_univ_succ]
end AuxNs2685

lemma AuxNs5900.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → aux_sym_7418} {g : (κ → F) → aux_sym_7418}
    {g' : (κ' → F) → aux_sym_7418} (H : AuxNs5900 s a φ g) (H' : AuxNs2685 s' a' f g') :
    AuxNs2685 (s + s') (card μ + (a + a')) (fun x => f (φ x)) (aux_sym_352 g g') :=
  (AuxNs2685.aux_sym_39 (AuxNs2685.mul H (H'.comp (fun x k => x (Sum.inr k)) fun k => .aux_sym_353 _))).congr
    fun x => (sum_eq_lem_921 (φ x) f).symm

end
end aux_sym_4249.AuxNs385.AuxNs3241
