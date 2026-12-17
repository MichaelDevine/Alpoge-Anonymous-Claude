module

public import Proofs.Convex.ConvexMeasureIntegralEq2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906

open Classical in
def aux_sym_294 (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem aux_eq_lem_2840 (h : p) : aux_sym_294 p = 1 := if_pos h
theorem aux_sym_7818 (h : ¬p) : aux_sym_294 p = 0 := if_neg h
@[simp] theorem aux_eq_lem_14101 : aux_sym_294 True = 1 := aux_eq_lem_2840 trivial
@[simp] theorem aux_eq_zero_lem_1899 : aux_sym_294 False = 0 := aux_sym_7818 not_false
theorem aux_eq_lem_4920 (h : p ↔ q) : aux_sym_294 p = aux_sym_294 q := congrArg aux_sym_294 (propext h)
theorem aux_eq_lem_12529 [Decidable p] : aux_sym_294 p = if p then 1 else 0 := by
  by_cases h : p <;> simp [aux_sym_294, h]
theorem aux_lem_6364 (h : aux_sym_294 p ≠ 0) : p := Classical.byContradiction fun hp => h (aux_sym_7818 hp)

theorem aux_eq_lem_15625 : aux_sym_294 (p ∧ q) = aux_sym_294 p * aux_sym_294 q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [aux_sym_294, hp, hq]

theorem prod_eq_lem_128 {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, aux_sym_294 (r i) = aux_sym_294 (∀ i, r i) := by
  by_cases h : ∀ i, r i <;> simp [aux_sym_294, prod_ite_zero, h]

theorem sum_eq_lem_500 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, aux_sym_294 (i = a) * g i = g a := by
  classical
  simp [aux_sym_294]

theorem sum_eq_lem_633 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, aux_sym_294 (a = i) * g i = g a := by
  classical
  simp [aux_sym_294]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H]
  [Fintype H']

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
  rw [h k hk y']; simp only [sum_mul, mul_assoc]; rw [sum_comm]; simp only [sum_eq_lem_500]

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) :
    Loc S f' f :=
  Loc.aux_sym_39 (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk y']

theorem Loc.aux_lem_26584 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk y', one_mul]

theorem Loc.aux_sym_6007 {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = aux_sym_294 (k = φ h))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.aux_sym_39 G (fun _ => σ) fun k hk y' => by
    rw [hf' k hk, ← sum_eq_lem_500 (φ k) (G y')]
    exact sum_congr rfl fun i _ => by rw [hf k hk, mul_comm]

theorem Loc.aux_lem_13291 {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = aux_sym_294 (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  letI s : Setoid Y := ⟨R, hR⟩
  refine ⟨fun y' y => G y y' * aux_sym_294 (y = (⟦y⟧ : Quotient s).out), fun k hk y' => ?_⟩
  have hc : ∀ y, y = (⟦y⟧ : Quotient s).out ∧ R y (φ k) ↔ y = (⟦φ k⟧ : Quotient s).out :=
    fun y => ⟨fun h => h.1.trans (congrArg Quotient.out (Quotient.sound h.2)), by
      rintro rfl; exact ⟨by rw [Quotient.out_eq], Quotient.mk_out (s := s) _⟩⟩
  simp only [hf k hk, hf' k hk, mul_assoc, ← aux_eq_lem_15625, fun y => aux_eq_lem_4920 (hc y)]
  exact (congrFun (hG _ _ (Quotient.mk_out (φ k))) y').symm.trans
    ((sum_eq_lem_500 _ fun y => G y y').symm.trans (sum_congr rfl fun y _ => mul_comm _ _))

end loc

theorem aux_lem_17056 [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ}
    {f : ∀ p, H → X p → ℚ} (e : H' ≃ H) (hc : ∀ h, c' h = c (e h))
    (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    AuxNs451 (aux_decl_381 c' f') (aux_decl_381 c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [aux_decl_727, aux_decl_381, mul_sum]
  rw [sum_comm]
  refine Fintype.sum_equiv e _ _ fun h => ?_
  by_cases h0 : c' h = 0
  · simp [← hc, h0]
  · rw [← hc]
    simp only [hL _ h h0, prod_univ_sum, Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq P] in
theorem aux_lem_7245 (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    aux_sym_6806 (aux_decl_381 c f) (aux_decl_381 c' f') =
      aux_decl_381 (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext z
  simp only [aux_sym_6806, aux_decl_381, sum_mul_sum, Fintype.sum_prod_type, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem prod_lem_44 {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)]
    {X : ι → P → Type} (f : ∀ i p, H i → X i p → ℚ) :
    aux_decl_529 (fun i => aux_decl_381 (fun _ => 1) (f i)) =
      aux_decl_381 (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext z
  simp only [aux_decl_529, aux_decl_381, one_mul, prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem aux_eq_lem_8783 (F : Flat) (y : P → AuxNs119) (S : Finset P) :
    F.g (fun v : S => y v) = aux_sym_8658 (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [AuxStruct18.g, F.aux_sym_10984, zero_div, coe_empty, Set.image_empty]
    · exact le_antisymm (aux_le_lem_9185 Bornology.isBounded_empty)
        ((aux_le_lem_2406 (Set.empty_subset {0}) Bornology.isBounded_singleton).trans_eq (aux_eq_zero_lem_1794 0))
    · intro u; simpa using u.2
  · haveI : Nonempty S := ⟨⟨a, ha⟩⟩
    rw [F.aux_eq_lem_6618, aux_eq_lem_11216]
    congr 1; ext; simp

def auxDef_15 (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  aux_decl_381 (fun _ : A => 1) fun p l x => aux_sym_294 (p ∈ S → x = l)

omit [DecidableEq P] in
theorem aux_lem_8906 {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ auxDef_15 A S = c • finset_aux S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · refine ⟨Fintype.card A, Nat.cast_ne_zero.2 Fintype.card_ne_zero, funext fun x => ?_⟩
    simp [auxDef_15, aux_decl_381, finset_aux]
  · refine ⟨1, one_ne_zero, funext fun x => ?_⟩
    simp only [auxDef_15, aux_decl_381, one_mul, prod_eq_lem_128, one_smul]
    rw [Fintype.sum_eq_single (x u) fun l hl => aux_sym_7818 fun h => hl (h u hu).symm]
    exact (aux_eq_lem_4920 ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm,
      fun h p hp => h p hp u hu⟩).trans aux_eq_lem_12529

theorem ne_zero_of_finset_lem_39 {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : auxDef_15 A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := aux_lem_8906 (A := A) S
  rw [h]; exact smul_ne_zero hc (ne_zero_of_finset_lem_31 _)

theorem log_card_eq_of_finset_lem_7 (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → AuxNs119) :
    F.val (aux_sym_2072 (auxDef_15 A S) y) = aux_sym_8658 (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := aux_lem_8906 (A := A) S
  rw [h, F.smul hc, F.log_card_eq_of_finset_lem_3, aux_eq_lem_8783]

omit [Fintype P] [DecidableEq P] in
def AuxNs3807 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop :=
  ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem of_finset_lem_263 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (AuxNs3807 (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm, fun h h' n hn => (h n hn).trans (h' n hn)⟩

theorem aux_lem_8910 {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R)
    (h' : Equivalence R') : Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun e => ⟨h.symm e.1, h'.symm e.2⟩,
    fun e e' => ⟨h.trans e.1 e'.1, h'.trans e.2 e'.2⟩⟩

section aux_sym_10171
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)]
  (S : N → Finset P)

def aux_sym_10171 : (P → ∀ n, L n) → ℚ := aux_decl_381 (fun _ : ∀ n, L n => 1) fun p l x => aux_sym_294 (AuxNs3807 S p x l)

omit [DecidableEq P] in
theorem aux_eq_lem_9721 : aux_sym_10171 L S = aux_decl_529 (X := fun n (_ : P) => L n) fun n => auxDef_15 (L n) (S n) := by
  refine Eq.trans ?_ (prod_lem_44 fun n p (l x : L n) => aux_sym_294 (p ∈ S n → x = l)).symm
  simp only [aux_sym_10171, AuxNs3807, prod_eq_lem_128]

variable [∀ n, Nonempty (L n)]

theorem aux_ne_zero_lem_991 : aux_sym_10171 L S ≠ 0 := by
  rw [aux_eq_lem_9721]; exact aux_ne_zero_lem_475 fun n => ne_zero_of_finset_lem_39 (S n)

theorem log_card_eq_lem_18 (F : Flat) (y : P → AuxNs119) :
    F.val (aux_sym_2072 (aux_sym_10171 L S) y) = ∑ n, aux_sym_8658 (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [aux_eq_lem_9721, F.aux_decl_529]
  · exact sum_congr rfl fun n _ => log_card_eq_of_finset_lem_7 F (S n) y
  · exact fun n => ne_zero_of_finset_lem_39 (S n)

end aux_sym_10171

end aux_sym_4249.AuxNs65.aux_sym_9906
