module

public import Proofs.Finset.LogFinsetCardEq9
public import Proofs.Finset.LogFinsetCard31

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
  {D : AuxNs6751 B} (t : AuxNs5457 D Z W) (T : AuxStruct302 B Z W V X) (T₀ : AuxStruct302 B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev aux_sym_567 : Type := W₀ × (Z₀ → t.aux_sym_1288) × Option Z₀

def optionDef_49 (D : AuxNs6751 B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def aux_decl_376 (b : B) : Finset (aux_sym_567 Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def aux_sym_5172 : (∀ p, aux_sym_10363 (fun v => X v × X₀ v) (fun _ : D.A => aux_sym_567 Z₀ W₀ t) p) → ℚ :=
  ((T.aux_sym_6806 T₀).finsetDef_10 D.node (aux_decl_376 Z₀ W₀ t)).aux_decl_17 (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * aux_sym_294 (z.1.2 ∈ s b) * aux_sym_294 (z.2.2.2 = optionDef_49 D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev auxDef_10749 : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.aux_sym_1288)

def aux_sym_2394 (h : auxDef_10749 Z₀ W₀ X X₀ t) (b : B) : aux_sym_567 Z₀ W₀ t :=
  (h.1.2.2 b, h.2 b, optionDef_49 D b (h.1.2.1 b))

def auxDef_12781 (h : auxDef_10749 Z₀ W₀ X X₀ t) : ℚ :=
  aux_sym_294 (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    auxDef_926 t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def auxDef_4786 : ∀ p, auxDef_10749 Z₀ W₀ X X₀ t → aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_567 Z₀ W₀ t) p → ℚ
  | .inl v, h, x => aux_sym_294 (x = h.1.1 v)
  | .inr q, h, x => aux_sym_294 (q.isLeft → x = aux_sym_2394 t h (aux_sym_115 D q))

def auxDef_9326 {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    aux_sym_10363 Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → aux_sym_10363 Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem eq_of_finset_lem_381 {A M : Type} (node : A → B) (aux_sym_8984 : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, aux_sym_10363 X (fun _ : A => M) p) : T.finsetDef_10 node aux_sym_8984 z w x =
      aux_sym_294 ((∀ b, (z b).2 ∈ aux_sym_8984 b) ∧ ∀ a, x (.inr a) = (z (node a)).2) *
        T (fun b => (z b).1) w fun v => x (.inl v) := by
  simp only [AuxStruct302.finsetDef_10, aux_sym_294]
  split_ifs <;> simp

private theorem aux_mem_lem_1834 (b : B) (w : W₀) (l : Z₀ → t.aux_sym_1288) (ι : Z₀) :
    (w, l, optionDef_49 D b ι) ∈ aux_decl_376 Z₀ W₀ t b := by
  unfold aux_decl_376 optionDef_49; split_ifs <;> simp

theorem aux_lem_29014 (x : ∀ p, aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_567 Z₀ W₀ t) p) :
    aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_4786 t) x =
      aux_sym_5172 t T T₀ s fun p => auxDef_9326 p (x (Sum.map id Sum.inl p)) := by
  rw [aux_sym_5172, AuxStruct302.aux_decl_17]
  refine Eq.trans ?_ (Fintype.sum_of_injective
    (fun (i : (((B → Z₀) × (B → W₀)) × (B → Z₀ → t.aux_sym_1288)) × (B → Z)) b =>
      ((i.2 b, i.1.1.1 b), i.1.1.2 b, i.1.2 b, optionDef_49 D b (i.1.1.1 b))) (fun i j h => ?_) _ _
      (fun z hz => ?_) fun _ => rfl)
  · simp only [aux_decl_381, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (fun v => x (.inl v)) fun aux_sym_1878 hxv =>
      sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
        obtain ⟨v, aux_sym_6589⟩ := Function.ne_iff.1 hxv
        rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (aux_sym_7818 fun e => aux_sym_6589 e.symm), zero_mul,
          mul_zero]]
    refine sum_congr rfl fun z0 _ => sum_congr rfl fun aux_sym_6643 _ => sum_congr rfl fun l _ => ?_
    simp only [auxDef_12781, auxDef_926, AuxStruct302.aux_decl_17, mul_sum, sum_mul]
    refine sum_congr rfl fun aux_sym_5578 _ => ?_
    simp [eq_of_finset_lem_381, AuxStruct302.aux_sym_6806, aux_sym_4249.aux_sym_6806, auxDef_9326, aux_mem_lem_1834, Fintype.prod_sum_type, auxDef_4786, aux_sym_2394, aux_sym_115,
      prod_mul_distrib, prod_eq_lem_128, Sum.forall]
    ring
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := i
    obtain ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ := j
    simp only [funext_iff, Prod.mk.injEq, forall_and] at h ⊢
    exact ⟨⟨⟨h.1.2, h.2.1⟩, h.2.2.1⟩, h.1.1⟩
  · obtain ⟨b, hb⟩ : ∃ b, (z b).2.2.2 ≠ optionDef_49 D b (z b).1.2 := by
      by_contra! H
      exact hz ⟨(((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1),
        fun b => (z b).1.1),
        funext fun b => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (H b).symm))⟩
    rw [prod_eq_zero (mem_univ b) (by rw [aux_sym_7818 hb, mul_zero]), zero_mul]

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_card_le_lem_90 {b : B} (hb : ¬D.pt b = true) : Real.log (aux_decl_376 Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.aux_sym_1288) := by
  rw [aux_decl_376, if_neg hb]
  simp only [card_product, card_univ, card_singleton, mul_one, Fintype.card_fun, Nat.cast_mul,
    Nat.cast_pow]
  rcases (Fintype.card W₀).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, zero_mul, Real.log_zero, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · rw [Real.log_mul (Nat.cast_pos.2 h).ne' (pow_ne_zero _ (Nat.cast_pos.2 Fintype.card_pos).ne'),
      Real.log_pow]

def optionDef_32 {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, aux_sym_10363 Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def auxDef_13768 (p : V ⊕ Q D) (h : auxDef_10749 Z₀ W₀ X X₀ t)
    (x : aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_567 Z₀ W₀ t) p) : ℚ :=
  auxDef_4786 t p h x * aux_sym_294 (∀ b, p ∈ finsetDef_348 V (fun q => aux_sym_115 D q = b) → optionDef_32 p x = some (aux_sym_2394 t h b))

def aux_sym_1882 (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] :
    (V ⊕ Q D → D.J → Z₀ → t.aux_sym_9049) → ℚ :=
  aux_sym_10171 (fun _ : D.J => Z₀ → t.aux_sym_9049) fun j => finsetDef_348 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def aux_decl_912 : AuxNs3734 Z₀ W₀ X X₀ t ≃ auxDef_10749 Z₀ W₀ X X₀ t × (D.J → Z₀ → t.aux_sym_9049) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem aux_lem_19107 :
    AuxNs451 (finsetDef_249 t T T₀ s ∅) (aux_sym_6806 (aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_13768 t)) (aux_sym_1882 t Z₀ V)) := by
  rw [aux_sym_1882, aux_sym_10171, aux_lem_7245]
  refine aux_lem_17056 (aux_decl_912 t) (fun h => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.aux_lem_26584 (fun y => (y, fun _ _ => Classical.arbitrary _)) fun h _ y => by
      simp [auxDef_11549, auxDef_13768, auxDef_4786, AuxNs3807, aux_decl_912]
  refine Loc.aux_lem_13291 (aux_lem_8910 eq_equivalence (of_finset_lem_263
    (fun j => finsetDef_348 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (aux_sym_2394 t (aux_decl_912 t h).1 (aux_sym_115 D q), (aux_decl_912 t h).2))
    (fun y o => aux_sym_294 (q.isLeft → o.1.2 = y.1.1) * aux_sym_294 (AuxNs1608 ∅ q → some o.1.1 = y.1.2.2) *
      aux_sym_294 (o.2.1 = fun ι => aux_sym_6007 t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_
    (fun h _ y => ?_) fun h _ o => ?_
  · rintro ⟨y, l⟩ ⟨y', l'⟩ ⟨h1, hl⟩
    simp only [AuxNs3807] at h1 hl
    subst h1
    rcases q with a | j | j <;> simp [aux_sym_6007, hl]
  · simp only [auxDef_13768, auxDef_4786, optionDef_32, aux_iff_lem_160, Option.some_inj, ← aux_eq_lem_15625]
    exact aux_eq_lem_4920 ⟨fun k => ⟨k.1.2 _ rfl, k.2⟩,
      fun k => ⟨⟨fun _ => k.1, fun b hb => hb ▸ k.1⟩, k.2⟩⟩
  · have hg : AuxNs1608 ∅ q → (aux_sym_2394 t (aux_decl_912 t h).1 (aux_sym_115 D q)).2.2 = some (h.1.2.1 (aux_sym_115 D q)) :=
      fun hH => if_pos (hH.resolve_left (aux_lem_26954 q)).2
    simp only [auxDef_11549, gen, aux_eq_lem_5992 t (aux_lem_26954 q)]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (aux_eq_lem_4920 (imp_congr_right fun hH => by
      rw [hg hH, Option.some_inj]))) (congrArg (fun k => aux_sym_294 (o.2.1 = k)) (funext fun ι => by
        rcases q with a | j | j <;> rfl))

variable {ε γ₀ Φ : ℝ} (hD : D.aux_sym_8606 ε γ₀) (F : Flat) (y : V → AuxNs119)
include hD

omit [Fintype B] [DecidableEq V] in
theorem aux_lem_14832 (b : B) : (finsetDef_348 V fun q : Q D => q.isLeft ∧ aux_sym_115 D q = b).Nonempty := by
  obtain ⟨a, rfl⟩ := hD.aux_sym_1139 b
  exact ⟨.inr (.inl a), aux_iff_lem_160.2 ⟨rfl, rfl⟩⟩

theorem aux_sym_9225 [Fintype W]
    (hΦ : auxDef_13636 F.toAuxStruct18 (T.aux_sym_6806 T₀) y D.node D.pos Φ fun b => aux_sym_8658 (D.aux_sym_31 b))
    (h0 : finsetDef_249 t T T₀ s ∅ ≠ 0) : F.val (aux_sym_2072 (finsetDef_249 t T T₀ s ∅) (D.auxDef_5393 y)) ≤
      Φ + (∑ b, aux_sym_8658 (D.aux_sym_31 b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.aux_decl_60 b := by
  have hres := aux_lem_19107 t T T₀ s
  have hK : aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_13768 t) ≠ 0 := fun h =>
    hres.aux_sym_356 h0 (by rw [h]; funext; simp [aux_sym_6806])
  have hf : ∀ b, ∀ u ∈ finsetDef_348 V (fun q : Q D => q.isLeft ∧ aux_sym_115 D q = b), ∀ (h : auxDef_10749 Z₀ W₀ X X₀ t) x,
      auxDef_4786 t u h x ≠ 0 → optionDef_32 u x = some (aux_sym_2394 t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (aux_lem_25692 v)
    · obtain ⟨hl, rfl⟩ := aux_iff_lem_160.1 hu
      exact congrArg some (aux_lem_6364 hx hl)
  have hL : aux_sym_5172 t T T₀ s ≠ 0 := fun h => ne_zero_of_finset_lem_35 (aux_lem_14832 hD)
    (fun b => aux_subset_lem_137 fun q h => h.2) hf hK (funext fun z => by rw [aux_lem_29014, h]; rfl)
  obtain ⟨N, hN, v1⟩ : ∃ N ≤ (0 : ℝ), F.val (aux_sym_2072 (aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_13768 t)) (D.auxDef_5393 y)) ≤
      F.val (aux_sym_2072 (aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_4786 t)) (D.auxDef_5393 y)) + N := by
    refine ⟨_, mul_nonpos_iff.2 (.inr ⟨sum_nonpos fun b _ => ?_, Real.log_natCast_nonneg _⟩),
      log_card_le_of_finset_lem_30 F _ _ (fun _ => optionDef_32) (fun b h => some (aux_sym_2394 t h b)) (aux_lem_14832 hD)
        (fun b => aux_subset_lem_137 fun q h => h.2) hf⟩
    rw [finset_eq_lem_145, finset_eq_lem_145, aux_eq_lem_323]
    linarith [aux_le_lem_4098 hD (r := fun q => aux_sym_115 D q = b) fun _ h => h]
  have v3 := F.le_of_prod_lem_5 (Sum.map id Sum.inl) (aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_4786 t)) (aux_sym_5172 t T T₀ s)
    (fun _ _ => 1) auxDef_9326 (fun z => by rw [aux_lem_29014]; simp) (D.auxDef_5393 y)
  rw [show D.auxDef_5393 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from
    funext fun p => by cases p <;> rfl] at v3
  have aux_sym_5719 : F.val (aux_sym_2072 (aux_sym_5172 t T T₀ s) (Sum.elim y D.pos)) ≤
      Φ + ∑ b, aux_sym_8658 (D.aux_sym_31 b) * Real.log (aux_decl_376 Z₀ W₀ t b).card := hΦ _ _ _ _ hL
  have aux_sym_3314 : ∑ b, aux_sym_8658 (D.aux_sym_31 b) * Real.log (aux_decl_376 Z₀ W₀ t b).card ≤
      ∑ b, (aux_sym_8658 (D.aux_sym_31 b) * Real.log (Fintype.card W₀) +
        Fintype.card Z₀ * (aux_sym_8658 (D.aux_sym_31 b) * Real.log (Fintype.card t.aux_sym_1288))) :=
    sum_le_sum fun b _ => by
      by_cases hb : D.pt b = true
      · simp [hD.aux_sym_1995 b hb]
      · nlinarith [log_card_le_lem_90 (Z₀ := Z₀) (W₀ := W₀) t hb, aux_le_lem_9185 (aux_lem_24153 (D := D) b)]
  rw [sum_add_distrib] at aux_sym_3314
  have v6 : F.val (aux_sym_2072 (aux_sym_1882 t Z₀ V) (D.auxDef_5393 y)) =
      ∑ j, (Fintype.card Z₀ : ℝ) * (D.aux_sym_272 j * Real.log (Fintype.card t.aux_sym_9049)) := by
    rw [aux_sym_1882, log_card_eq_lem_18]
    exact sum_congr rfl fun j _ => by
      rw [finset_eq_lem_145, aux_eq_lem_8496, Fintype.card_fun, Nat.cast_pow, Real.log_pow]; ring
  rw [log_card_eq_lem_15, sum_mul, mul_add, mul_sum, mul_sum]
  linarith [F.aux_sym_81 hres (D.auxDef_5393 y),
    F.aux_sym_351 (aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_13768 t)) (aux_sym_1882 t Z₀ V) (D.auxDef_5393 y)]

end aux_sym_4249.AuxNs65.aux_sym_9906
