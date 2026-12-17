module

public import Proofs.Finset.ExpFinsetCardLe5
public import Proofs.Finset.FinsetCardCoeffEq2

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

abbrev aux_sym_5465 (R : Type) (w : ℕ) := R ⊕ R × Fin w
abbrev aux_sym_9112 (R : Type) := Bool ⊕ Bool × Option R
abbrev aux_sym_3127 (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ
abbrev aux_sym_9070 (R : Type) (τ w : ℕ) := (Bool ⊕ aux_sym_3127 R τ) ⊕ Fin w
abbrev aux_sym_5128 (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L
abbrev AuxNs4558 (R : Type) (k w : ℕ) (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × aux_sym_5465 R w

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3
    × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (aux_sym_5465 R w ⊕ Bool × L → F) → aux_sym_7418)

def aux_sym_386 (u : Bool × Fin 3 × Fin k → F) (b i) := aux_sym_8261 fun j => u (b, i, j)
def aux_sym_3044 (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (aux_sym_294 (aux_sym_386 u false 0 < e)) fun p => aux_sym_294 (cond p.2 (aux_sym_386 u false 1 < aux_sym_386 u p.1 2) (aux_sym_386 u p.1 2 <
    aux_sym_386 u false 1)))
def auxDef_13900 (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def aux_sym_2944 (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × aux_sym_5465 R w → F)
    (g : Option (Bool × Bool) → F) : aux_sym_9112 R → aux_sym_9070 R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (aux_sym_294 b)) (Sum.elim (aux_sym_294 <| none = ·) fun i => c (b,
    i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g
      (p.1, true)))
      (Sum.elim (aux_sym_294 <| some p = ·) (auxDef_13900 e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def aux_decl_771 (g g' : F) (m : aux_sym_5465 R w → F) (x : Bool × L → F) : aux_sym_7418 :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else aux_sym_294 (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def optionDef_53 (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : aux_sym_9112 R × aux_sym_9070 R τ w → F) (u : Bool × Fin 3 ×
    Fin k → F)
    (m : Bool × aux_sym_5465 R w → F) : Prop :=
  (∀ p, y p = aux_sym_2944 e₁ e₂ e₃ c u m (aux_sym_3044 e u) p.1 p.2) ∧ aux_sym_6093 e (aux_sym_386 u true) (aux_sym_386 u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def aux_sym_118 (e : ℕ) (x : aux_sym_5128 τ L ⊕ aux_sym_9112 R × aux_sym_9070 R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × aux_sym_5465 R w → F) : aux_sym_7418 :=
  aux_sym_294 (optionDef_53 e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, aux_decl_771 A (aux_sym_3044 e u (s, true)) (aux_sym_3044 e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def aux_sym_10849 (e : ℕ) (x : aux_sym_5128 τ L ⊕ aux_sym_9112 R × aux_sym_9070 R τ w → F) : aux_sym_7418 := ∑ u, ∑ v, ∑ m, aux_sym_118 e₁ e₂ e₃ A e x u v m

lemma card_lem_59 {ι : Type} [Nonempty ι] (hA : ∀ b, aux_sym_5976 s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → aux_sym_5465
    R w → F}
    {x : (ι → F) → Bool × L → F} (hg : aux_sym_9419 g) (hg' : aux_sym_9419 g') (hm : ∀ j, aux_sym_9419 (m · j)) (hx : ∀ j, aux_sym_9419
      (x · j)) :
    aux_sym_5976 (10 * s + 10 * (10 * s + 10 * (card (aux_sym_5465 R w) + card L))) fun z => aux_decl_771 A (g z) (g' z) (m z)
      (x z) := by
  have hy : ∀ i, aux_sym_9419 fun z => Sum.elim (m z) (x z) i := Sum.rec hm hx
  exact aux_lem_33111 (aux_eq_lem_4352 hg ((hA true).comp hy) (aux_eq_lem_4352 hg' ((hA false).comp hy)
    (aux_lem_26413 (card_eq_lem_35 (K := aux_sym_5465 R w) hm fun _ => aux_sym_9419.const 0)
      (card_eq_lem_35 (K := L) (fun i => hx (false, i)) fun i => hx (true, i))))) fun z => rfl

lemma card_option_lem_4 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    aux_sym_6047 (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => aux_sym_3044 e fun p => x (r p) := by
  letI := Val.aux_sym_209
  have hc : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} (o), (∀ i, aux_sym_9419 (a · i)) →
      (∀ i, aux_sym_9419 (b · i)) → aux_sym_5976 (5 * k + 1) fun x => aux_sym_294 (x (.inr o) = aux_sym_294 (aux_sym_8261 (a x) < aux_sym_8261 (b x))) :=
    fun o ha hb => aux_lem_33111 (ZmodFinsetNs5.aux_iff_lem_1013 k ha hb (aux_sym_9419.const 0) (aux_sym_9419.aux_sym_353 (.inr o))) fun x =>
      aux_eq_lem_4920 <| aux_iff_lem_858.trans <| iff_congr Iff.rfl
        ⟨Or.inl, fun h => h.resolve_right fun h' => absurd h'.2 (by decide)⟩
  refine aux_lem_33111 (card_lem_107 fun o => ?_) fun x => aux_eq_lem_4920 funext_iff
  rcases o with _ | ⟨b, _ | _⟩ <;> simp only [aux_sym_3044, aux_sym_386, cond, Option.elim]
  · simpa only [aux_sym_845 he] using hc (a := fun x j => x (.inl (r (false, 0, j))))
      (b := fun _ => aux_sym_7789 k e) none (fun _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.const _
  all_goals exact hc _ (fun _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _

lemma of_option_lem_52 {ι : Type} (rc : Option (Bool × Fin τ) → ι) (aux_sym_5652 : Bool × Fin 3 × Fin k → ι) (aux_sym_5985 :
    Bool × aux_sym_5465 R w → ι)
    (aux_sym_5923 : Option (Bool × Bool) → ι) (o : ι) (p : aux_sym_9112 R × aux_sym_9070 R τ w) : aux_sym_5976 128 fun x : ι → F => aux_sym_294 (x
      o =
      aux_sym_2944 e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (aux_sym_5652 i)) (fun i => x (aux_sym_5985 i)) (fun i => x (aux_sym_5923 i))
        p.1 p.2) := by
  haveI : Nonempty ι := ⟨o⟩
  have hl : ∀ {f : (ι → F) → F}, aux_sym_9419 f → aux_sym_5976 128 fun x : ι → F => aux_sym_294 (x o = f x) := fun hf =>
    aux_lem_27554 (aux_sym_9419.aux_sym_353 o) hf (aux_sym_9419.const 0) (aux_sym_9419.const 0) fun a b _ _ => a = b
  obtain ⟨b | ⟨b, _ | r⟩, ((_ | _) | t | i) | j⟩ := p
  all_goals try simp only [aux_sym_2944, auxDef_13900, Sum.elim_inl, Sum.elim_inr, cond, Option.elim]
  all_goals first
    | exact hl (by first | exact aux_sym_9419.aux_sym_353 _ | exact aux_sym_9419.const _ | exact aux_lem_2087 _ _ _)
    | exact aux_lem_27554 (aux_sym_9419.aux_sym_353 o) (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 _) (by first | exact aux_sym_9419.aux_sym_353 _ | exact aux_sym_9419.const _)
        fun a b c e => a = (b + c) * e
    | exact aux_lem_27554 (aux_sym_9419.aux_sym_353 o) (aux_sym_9419.aux_sym_353 _) (aux_lem_2087 _ _ _) (aux_lem_2087 _ _ _)
        fun a b c e => a = if b = 1 then c else e

lemma aux_lem_6770 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (aux_sym_5652 : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → aux_sym_7418, aux_sym_5976 (200 * k + 100) Φ ∧ ∀ x, x g = aux_sym_294 (aux_sym_386 (fun i => x (aux_sym_5652 i)) false 0 < e) →
      Φ x = aux_sym_294 (aux_sym_6093 e (aux_sym_386 (fun i => x (aux_sym_5652 i)) true) (aux_sym_386 (fun i => x (aux_sym_5652 i)) false)) := by
  haveI : Nonempty ι := ⟨g⟩
  have h0 : aux_sym_8261 (aux_sym_7789 k 0) = 0 := aux_sym_845 (Nat.two_pow_pos k)
  have h1 : (1 : F).val = 1 := rfl
  have l : ∀ b i, ∀ j : Fin k, aux_sym_9419 fun x : ι → F => x (aux_sym_5652 (b, i, j)) := fun _ _ _ => aux_sym_9419.aux_sym_353 _
  have c : ∀ n, ∀ j : Fin k, aux_sym_9419 fun _ : ι → F => aux_sym_7789 k n j := fun _ _ => aux_sym_9419.const _
  refine ⟨_, aux_lem_18852 ((card_eq_lem_35 (l false 0) (l true 0)).mul (aux_eq_lem_4352 (aux_sym_9419.aux_sym_353 g)
    ((aux_eq_lem_3576 k (l true 1) (c 0) (l false 1) (aux_sym_9419.const 1)).aux_decl_400
      (aux_eq_lem_3576 k (l false 2) (c 0) (l true 2) (aux_sym_9419.const 1)))
    ((card_eq_lem_35 (l false 0) (c e)).aux_decl_400 ((card_eq_lem_35 (l false 1) (c 0)).aux_decl_400 (card_eq_lem_35 (l true 2) (c 0))))))
    (by simp; omega), fun x hx => ?_⟩
  rw [aux_eq_lem_10083, aux_eq_lem_2442]
  refine aux_eq_lem_4920 ?_
  simp only [hx, aux_sym_9302, aux_sym_6093, aux_sym_386, ← aux_injective_lem_145.eq_iff, aux_sym_845 he, h0, h1, add_zero]
  omega

lemma card_lem_130 (hA : ∀ b, aux_sym_5976 s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    aux_sym_5976 (1000 * (s + card (aux_sym_9112 R × aux_sym_9070 R τ w) + card (AuxNs4558 R k w L) + 1)) (aux_sym_10849 e₁ e₂ e₃ A e) := by
  obtain ⟨Φ, hΦ, aux_sym_6589⟩ := aux_lem_6770 (ι := ((aux_sym_5128 τ L ⊕ aux_sym_9112 R × aux_sym_9070 R τ w) ⊕ AuxNs4558 R k w L) ⊕
    Option (Bool × Bool)) he (fun i => .inl (.inr (.inl i))) (.inr none)
  refine aux_lem_18852 (aux_lem_33111 (card_sum_lem_7 (aux_sym_6047.use (card_option_lem_4 he fun p => .inr (.inl p)) (aux_sym_5976.mul (aux_sym_5976.mul
    (aux_sym_5976.mul (card_lem_107 fun q => of_option_lem_52 e₁ e₂ e₃ (fun i => .inl (.inl (.inl (.inl i))))
      (fun i => .inl (.inr (.inl i))) (fun i => .inl (.inr (.inr (.inr i)))) .inr
      (.inl (.inl (.inr q))) q) hΦ) (card_lem_107 fun q : Fin 3 × Fin k =>
      aux_sym_8141 (aux_sym_9419.aux_sym_353 (.inl (.inl (.inl (.inl none))))) (aux_sym_9419.aux_sym_353 (.inl (.inr (.inl (true, q)))))
        (aux_sym_9419.aux_sym_353 (.inl (.inr (.inl (false, q))))) fun a b c => a ≠ 1 → b = c))
    (card_prod_lem_3 fun t => card_lem_59 A hA (m := fun z j => z (.inl (.inr (.inr (.inr (t, j))))))
      (x := fun z p => z (if p.1 = t then .inl (.inl (.inl (.inr p))) else
        .inl (.inr (.inr (.inl p.2)))))
      (aux_sym_9419.aux_sym_353 (.inr (some (t, true)))) (aux_sym_9419.aux_sym_353 (.inr (some (t, false)))) (fun _ => aux_sym_9419.aux_sym_353 _)
      fun _ => aux_sym_9419.aux_sym_353 _))))
    fun x => ?_) ?_
  · simp only [aux_sym_10849, aux_sym_118, sum_eq_lem_922, apply_ite, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [aux_sym_6589]
    · simp only [optionDef_53, aux_eq_lem_2442, and_assoc, imp_forall_iff, Sum.elim_inl, Sum.elim_inr]
    rfl
  · have hAx : card (AuxNs4558 R k w L) = 6 * k + card L + 2 * card (aux_sym_5465 R w) := by
      simp only [AuxNs4558, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have h5 : card (Option (Bool × Bool)) = 5 := rfl
    have h3 : card (Fin 3 × Fin k) = 3 * k := by simp
    have h2 : card Bool = 2 := rfl
    rw [h5, h3, h2, hAx]
    omega

variable {D i : ℕ}
lemma aux_le_lem_1453 (hA : ∀ b y, AuxNs6840 i (i + 1) (A b y) ∧ aux_sym_2804 D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    AuxNs6840 i (i + 1) (aux_decl_771 A g g' m x) ∧ aux_sym_2804 D (aux_decl_771 A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold aux_decl_771
  split_ifs
  exacts [hA _ _, hA _ _,
    ⟨(AuxNs5954.aux_sym_294 _).aux_sym_2, (aux_le_lem_3759 _).trans (one_le_pow₀ (by norm_num))⟩]

lemma card_sum_le_lem_14 {B : Type} [Fintype B] {f : (B → F) → aux_sym_7418} {n : ℕ} (h : ∀ b, aux_sym_2804 D (f b) ≤ 2 ^ n) :
    aux_sym_2804 D (∑ b, f b) ≤ 2 ^ (card B + n) := by
  refine (sum_le_of_finset_lem_74 _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq ?_)
  simp [Fintype.card_fun, ZMod.card, pow_add, nsmul_eq_mul]
lemma card_prod_le_lem_7 {B : Type} [Fintype B] {f : B → aux_sym_7418} {n : ℕ} (h : ∀ b, aux_sym_2804 D (f b) ≤ 2 ^ n) :
    aux_sym_2804 D (∏ b, f b) ≤ 2 ^ (card B * n) := by
  refine (prod_le_of_finset_lem_17 _ _).trans
    ((Finset.prod_le_prod₀ (fun b _ => aux_sym_6881 _ _) fun b _ => h b).trans_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
lemma aux_lem_13999 {p : Prop} {a : aux_sym_7418} : aux_sym_2804 D (aux_sym_294 p * a) ≤ aux_sym_2804 D a := by
  exact aux_le_lem_1846.trans
    (by simpa using mul_le_mul_of_nonneg_right (aux_le_lem_3759 (D := D) p) (aux_sym_6881 D a))

lemma card_le_lem_115 (hA : ∀ b y, AuxNs6840 i (i + 1) (A b y) ∧ aux_sym_2804 D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    AuxNs6840 i (i + 1) (aux_sym_10849 e₁ e₂ e₃ A e x) ∧ aux_sym_2804 D (aux_sym_10849 e₁ e₂ e₃ A e x) ≤ 2 ^ (card (AuxNs4558 R k w L) + 4 * s)
      := by
  unfold aux_sym_10849 aux_sym_118
  refine ⟨AuxNs6840.aux_sym_39 fun u _ => AuxNs6840.aux_sym_39 fun v _ => AuxNs6840.aux_sym_39 fun m _ =>
    (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun b _ => (aux_le_lem_1453 A hA _ _ _ _).1), ?_⟩
  refine (card_sum_le_lem_14 fun u => card_sum_le_lem_14 fun v => card_sum_le_lem_14 fun m => aux_lem_13999.trans
    (card_prod_le_lem_7 fun b => (aux_le_lem_1453 A hA _ _ _ _).2)).trans_eq ?_
  congr 1
  simp only [AuxNs4558, Fintype.card_sum, Fintype.card_bool]
  ring

end
end aux_sym_4249.AuxNs385.AuxNs228
