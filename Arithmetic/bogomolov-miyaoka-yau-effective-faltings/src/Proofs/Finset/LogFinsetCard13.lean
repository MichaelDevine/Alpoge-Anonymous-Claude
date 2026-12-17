module

public import Proofs.Convex.ConvexMeasureIntegralEq

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906

open Classical in
def aux_sym_294 (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem aux_eq_lem_2840 (h : p) : aux_sym_294 p = 1 := ite_eq_left h
theorem aux_sym_7818 (h : ¬p) : aux_sym_294 p = 0 := ite_eq_right h
@[simp] theorem aux_eq_lem_14101 : aux_sym_294 True = 1 := aux_eq_lem_2840 trivial
@[simp] theorem aux_eq_zero_lem_1899 : aux_sym_294 False = 0 := aux_sym_7818 id
theorem aux_eq_lem_4920 (h : p ↔ q) : aux_sym_294 p = aux_sym_294 q := by rw [propext h]
theorem aux_eq_lem_12529 [Decidable p] : aux_sym_294 p = if p then 1 else 0 := by
  split_ifs with h
  exacts [aux_eq_lem_2840 h, aux_sym_7818 h]
theorem aux_lem_6364 (h : aux_sym_294 p ≠ 0) : p := by_contra fun hp => h (aux_sym_7818 hp)

theorem aux_eq_lem_15625 : aux_sym_294 (p ∧ q) = aux_sym_294 p * aux_sym_294 q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem prod_eq_lem_128 {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, aux_sym_294 (r i) = aux_sym_294 (∀ i, r i) := by
  by_cases h : ∀ i, r i
  · rw [aux_eq_lem_2840 h, prod_eq_one fun i _ => aux_eq_lem_2840 (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [aux_sym_7818 h, prod_eq_zero (mem_univ i) (aux_sym_7818 hi)]

theorem sum_eq_lem_500 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, aux_sym_294 (i = a) * g i = g a := by
  rw [Fintype.sum_eq_single a fun i hi => by rw [aux_sym_7818 hi, zero_mul], aux_eq_lem_2840 rfl, one_mul]

theorem sum_eq_lem_633 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, aux_sym_294 (a = i) * g i = g a := by
  simp only [eq_comm (a := a), sum_eq_lem_500]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H] [Fintype H']

def aux_decl_381 (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.aux_sym_39 {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f := by
  refine ⟨fun y' y => ∑ i, aux_sym_294 (y = r y' i) * a y' i, fun k hk y' => ?_⟩
  simp only [h k hk, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_eq_lem_500 (r y' i) fun y => a y' i * f k y).symm

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) : Loc S f' f :=
  Loc.aux_sym_39 (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk]

theorem Loc.aux_lem_26584 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk, one_mul]

theorem Loc.aux_sym_6007 {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = aux_sym_294 (k = φ h)) (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.aux_sym_39 G (fun _ => σ) fun h hh y' => by
    simp only [hf h hh, hf' h hh, mul_comm (G y' _), sum_eq_lem_500]

theorem Loc.aux_lem_13291 {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = aux_sym_294 (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  let rep : Y → Y := fun y => (Quotient.mk ⟨R, hR⟩ y).out
  have hrep : ∀ y, R (rep y) y := fun y => Quotient.mk_out (s := ⟨R, hR⟩) y
  have h_step_54194 : ∀ a b, R a b → rep a = rep b := fun a b h => congrArg Quotient.out (Quotient.sound (s := ⟨R, hR⟩) h)
  refine ⟨fun y' y => G y y' * aux_sym_294 (y = rep y), fun h hh y' => ?_⟩
  rw [hf' h hh, ← hG _ _ (hrep (φ h)), ← sum_eq_lem_500 (rep (φ h)) fun y => G y y']
  refine sum_congr rfl fun y _ => ?_
  rw [hf h hh, mul_assoc, ← aux_eq_lem_15625, mul_comm]
  congr 1
  refine aux_eq_lem_4920 ⟨fun e => ?_, fun ⟨e, r⟩ => e.trans (h_step_54194 _ _ r)⟩
  rw [e]
  exact ⟨(h_step_54194 _ _ (hrep _)).symm, hrep _⟩

end loc

theorem aux_lem_17056 [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ} {f : ∀ p, H → X p → ℚ}
    (e : H' ≃ H) (hc : ∀ h, c' h = c (e h)) (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    AuxNs451 (aux_decl_381 c' f') (aux_decl_381 c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [aux_decl_727, aux_decl_381, mul_sum]
  rw [sum_comm, ← e.sum_comp]
  refine sum_congr rfl fun h _ => ?_
  rw [← hc]
  by_cases h0 : c' h = 0
  · simp [h0]
  simp only [hL _ h h0]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  exact sum_congr rfl fun y _ => by rw [prod_mul_distrib]; ring

omit [DecidableEq P] in
theorem aux_lem_7245 (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    aux_sym_6806 (aux_decl_381 c f) (aux_decl_381 c' f') =
      aux_decl_381 (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext x
  simp only [aux_sym_6806, aux_decl_381, Fintype.sum_prod_type, sum_mul_sum, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem prod_lem_44 {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)] {X : ι → P → Type}
    (f : ∀ i p, H i → X i p → ℚ) :
    aux_decl_529 (fun i => aux_decl_381 (fun _ => 1) (f i)) =
      aux_decl_381 (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext x
  simp only [aux_decl_529, aux_decl_381, one_mul]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem aux_eq_lem_8783 (F : Flat) (y : P → AuxNs119) (S : Finset P) : F.g (fun v : S => y v) = aux_sym_8658 (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0 : aux_sym_8658 ∅ = 0 := le_antisymm (aux_eq_zero_lem_1794 0 ▸ aux_le_lem_2406 (Set.empty_subset _) Bornology.isBounded_singleton)
      (aux_le_lem_9185 Bornology.isBounded_empty)
    rw [AuxStruct18.g, F.aux_sym_10984 _ _ fun u => absurd u.2 (notMem_empty _)]
    simp [h0]
  · have := hS.to_subtype
    rw [F.aux_eq_lem_6618, aux_eq_lem_11216, Set.image_eq_range]
    rfl

def auxDef_15 (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  aux_decl_381 (fun _ : A => 1) fun p l x => aux_sym_294 (p ∈ S → x = l)

omit [DecidableEq P] in
theorem aux_lem_8906 {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ auxDef_15 A S = c • finset_aux S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨Fintype.card A, by simp, funext fun x => by simp [auxDef_15, aux_decl_381, finset_aux]⟩
  refine ⟨1, one_ne_zero, funext fun x => ?_⟩
  simp only [auxDef_15, aux_decl_381, one_mul, prod_eq_lem_128, one_smul, finset_aux, ← aux_eq_lem_12529]
  rw [Fintype.sum_eq_single (x u) fun l hl => aux_sym_7818 fun h => hl (h u hu).symm]
  exact aux_eq_lem_4920 ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm, fun h p hp => h p hp u hu⟩

theorem ne_zero_of_finset_lem_39 {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : auxDef_15 A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := aux_lem_8906 (A := A) S
  rw [h]
  exact smul_ne_zero hc (ne_zero_of_finset_lem_31 S)

theorem log_card_eq_of_finset_lem_7 (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → AuxNs119) :
    F.val (aux_sym_2072 (auxDef_15 A S) y) = aux_sym_8658 (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := aux_lem_8906 (A := A) S
  rw [h, F.smul hc, F.log_card_eq_of_finset_lem_3, aux_eq_lem_8783]

omit [Fintype P] [DecidableEq P] in
def AuxNs3807 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop := ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem of_finset_lem_263 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (AuxNs3807 (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n m => (h n m).symm, fun h k n m => (h n m).trans (k n m)⟩

theorem aux_lem_8910 {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R) (h' : Equivalence R') :
    Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun k => ⟨h.symm k.1, h'.symm k.2⟩,
    fun k l => ⟨h.trans k.1 l.1, h'.trans k.2 l.2⟩⟩

section aux_sym_10171
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)] (S : N → Finset P)

def aux_sym_10171 : (P → ∀ n, L n) → ℚ := aux_decl_381 (fun _ : ∀ n, L n => 1) fun p l x => aux_sym_294 (AuxNs3807 S p x l)

omit [DecidableEq P] in
theorem aux_eq_lem_9721 : aux_sym_10171 L S = aux_decl_529 (X := fun n (_ : P) => L n) fun n => auxDef_15 (L n) (S n) := by
  simp only [auxDef_15, prod_lem_44, prod_eq_lem_128, aux_sym_10171, AuxNs3807]

variable [∀ n, Nonempty (L n)]

theorem aux_ne_zero_lem_991 : aux_sym_10171 L S ≠ 0 := aux_eq_lem_9721 L S ▸ aux_ne_zero_lem_475 fun n => ne_zero_of_finset_lem_39 (S n)

theorem log_card_eq_lem_18 (F : Flat) (y : P → AuxNs119) :
    F.val (aux_sym_2072 (aux_sym_10171 L S) y) = ∑ n, aux_sym_8658 (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [aux_eq_lem_9721, F.aux_decl_529 _ fun n => ne_zero_of_finset_lem_39 (S n)]
  simp only [log_card_eq_of_finset_lem_7]

end aux_sym_10171

end aux_sym_4249.AuxNs65.aux_sym_9906
