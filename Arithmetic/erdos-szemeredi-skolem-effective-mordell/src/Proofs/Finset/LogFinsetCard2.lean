module

public import Proofs.Finset.LogFinsetCardEq3
public import Proofs.Finset.LogFinsetCard6

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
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

def aux_sym_2394 (h : auxDef_10749 Z₀ W₀ X X₀ t) (b : B) : aux_sym_567 Z₀ W₀ t := (h.1.2.2 b, h.2 b, optionDef_49 D b (h.1.2.1 b))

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
      aux_sym_294 ((∀ b, (z b).2 ∈ aux_sym_8984 b) ∧ ∀ a, x (.inr a) = (z (node a)).2) * T (fun b => (z b).1) w fun v => x (.inl v) := by
  rw [AuxStruct302.finsetDef_10, aux_sym_294, ite_mul, one_mul, zero_mul]
  congr

theorem aux_lem_29014 (x : ∀ p, aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_567 Z₀ W₀ t) p) :
    aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_4786 t) x = aux_sym_5172 t T T₀ s fun p => auxDef_9326 p (x (Sum.map id Sum.inl p)) := by
  let e : ((B → Z₀) × (B → W₀)) × (B → Z₀ → t.aux_sym_1288) × (B → Z) → B → (Z × Z₀) × aux_sym_567 Z₀ W₀ t :=
    fun k b => ((k.2.2 b, k.1.1 b), k.1.2 b, k.2.1 b, optionDef_49 D b (k.1.1 b))
  have he : Function.Injective e := fun k k' h => by
    simp only [e, funext_iff, Prod.ext_iff] at h ⊢
    exact ⟨⟨fun b => (h b).1.2, fun b => (h b).2.1⟩, fun b => (h b).2.2.1, fun b => (h b).1.1⟩
  rw [aux_sym_5172, AuxStruct302.aux_decl_17, ← Fintype.sum_of_injective e he _ _ (fun z hz => ?_) fun _ => rfl]
  · rw [aux_decl_381, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := _ × _),
      Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_]
    · refine sum_congr rfl fun aux_sym_2275 _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      have hmem : ∀ b, (aux_sym_2275.2 b, l b, optionDef_49 D b (aux_sym_2275.1 b)) ∈ aux_decl_376 Z₀ W₀ t b := fun b => by
        by_cases hb : D.pt b = true <;> simp [aux_decl_376, optionDef_49, hb]
      simp only [auxDef_12781, auxDef_926, AuxStruct302.aux_decl_17, Fintype.prod_sum_type, auxDef_4786, prod_eq_lem_128, e, eq_of_finset_lem_381, AuxStruct302.aux_sym_6806, aux_sym_6806,
        auxDef_9326, mul_sum, sum_mul, prod_mul_distrib, Sum.map_inl, Sum.map_inr, id]
      refine sum_congr rfl fun z _ => ?_
      have key : (∀ q : Q D, q.isLeft → x (.inr q) = aux_sym_2394 t ((fun v => x (.inl v), aux_sym_2275), l) (aux_sym_115 D q)) ↔ _ :=
        ⟨fun k => And.intro hmem fun a => k (.inl a) rfl,
          fun k => Sum.forall.2 ⟨fun a _ => k.2 a, fun _ h => nomatch h⟩⟩
      rw [aux_eq_lem_4920 key]
      simp only [aux_sym_2394, aux_sym_115, Sum.elim_inl, implies_true, aux_eq_lem_14101]
      ring
    · obtain ⟨v, aux_sym_6589⟩ := Function.ne_iff.1 hξ
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (aux_sym_7818 aux_sym_6589.symm))
  · have : ∃ b, (z b).2.2.2 ≠ optionDef_49 D b (z b).1.2 := by
      by_contra! k
      exact hz ⟨((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1, fun b => (z b).1.1),
        funext fun b => by simp only [e, ← k b]⟩
    obtain ⟨b, hb⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (by rw [aux_sym_7818 hb, mul_zero])) _

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_card_le_lem_90 {b : B} (hb : ¬D.pt b = true) : Real.log (aux_decl_376 Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.aux_sym_1288) := by
  have hl : 0 ≤ Fintype.card Z₀ * Real.log (Fintype.card t.aux_sym_1288) := by
    have := Real.log_natCast_nonneg (Fintype.card t.aux_sym_1288)
    positivity
  simp only [aux_decl_376, hb, card_product, card_univ, Fintype.card_fun, Bool.false_eq_true, ite_false, card_singleton,
    mul_one, Nat.cast_mul, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card W₀) with h | h
  · simpa [h] using hl
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

def optionDef_32 {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, aux_sym_10363 Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def auxDef_13768 (p : V ⊕ Q D) (h : auxDef_10749 Z₀ W₀ X X₀ t)
    (x : aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_567 Z₀ W₀ t) p) : ℚ :=
  auxDef_4786 t p h x * aux_sym_294 (∀ b, p ∈ finsetDef_348 V (fun q => aux_sym_115 D q = b) → optionDef_32 p x = some (aux_sym_2394 t h b))

def aux_sym_1882 (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] : (V ⊕ Q D → D.J → Z₀ → t.aux_sym_9049) → ℚ :=
  aux_sym_10171 (fun _ : D.J => Z₀ → t.aux_sym_9049) fun j => finsetDef_348 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def aux_decl_912 : AuxNs3734 Z₀ W₀ X X₀ t ≃ auxDef_10749 Z₀ W₀ X X₀ t × (D.J → Z₀ → t.aux_sym_9049) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem aux_lem_19107 : AuxNs451 (finsetDef_249 t T T₀ s ∅) (aux_sym_6806 (aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_13768 t)) (aux_sym_1882 t Z₀ V)) := by
  rw [finsetDef_249, aux_sym_1882, aux_sym_10171, aux_lem_7245]
  refine aux_lem_17056 (aux_decl_912 t) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.aux_lem_26584 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [auxDef_11549, auxDef_13768, auxDef_4786, AuxNs3807, aux_decl_912]
  refine Loc.aux_lem_13291 (aux_lem_8910 eq_equivalence (of_finset_lem_263
      (fun j => finsetDef_348 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (aux_sym_2394 t (aux_decl_912 t h).1 (aux_sym_115 D q), (aux_decl_912 t h).2))
    (fun (y : aux_sym_567 Z₀ W₀ t × (D.J → Z₀ → t.aux_sym_9049)) (x : aux_sym_1797 Z₀ W₀ t) => aux_sym_294 (q.isLeft → x.1.2 = y.1.1) *
      aux_sym_294 (AuxNs1608 ∅ q → some x.1.1 = y.1.2.2) *
        aux_sym_294 (x.2.1 = fun ι => aux_sym_6007 t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_ (fun h _ y => ?_)
    fun h _ x => ?_
  · rintro ⟨μ, m⟩ ⟨μ', m'⟩ ⟨rfl, hm⟩
    rcases q with a | j | j
    · rfl
    · simp only [aux_sym_6007, show m j = m' j from hm j (by simp)]
    · simp only [aux_sym_6007, show m j = m' j from hm j (by simp)]
  · rw [aux_eq_lem_15625, auxDef_13768, auxDef_4786, ← aux_eq_lem_15625]
    congr 1
    refine aux_eq_lem_4920 ⟨fun k => Option.some.inj (k.2 _ (aux_iff_lem_160.2 rfl)), fun k => ⟨fun _ => k, fun b hb => ?_⟩⟩
    exact aux_iff_lem_160.1 hb ▸ congrArg some k
  · simp only [auxDef_11549, gen, aux_eq_lem_5992 t (aux_lem_26954 q)]
    congr 2
    · refine aux_eq_lem_4920 (forall_congr' fun hq => ?_)
      have aux_sym_2202 : D.pt (aux_sym_115 D q) = true := (hq.resolve_left (aux_lem_26954 q)).2
      simp [aux_sym_2394, optionDef_49, aux_decl_912, aux_sym_2202]
    · rcases q with a | j | j <;> rfl

variable {ε γ₀ Φ : ℝ} (hD : D.aux_sym_8606 ε γ₀) (F : Flat) (y : V → AuxNs119)
include hD

omit [Fintype B] [DecidableEq V] in
theorem aux_lem_14832 (b : B) : (finsetDef_348 V fun q : Q D => q.isLeft ∧ aux_sym_115 D q = b).Nonempty :=
  let ⟨a, ha⟩ := hD.aux_sym_1139 b
  ⟨.inr (.inl a), aux_iff_lem_160.2 ⟨rfl, ha⟩⟩

theorem aux_sym_9225 [Fintype W] (hΦ : auxDef_13636 F.toAuxStruct18 (T.aux_sym_6806 T₀) y D.node D.pos Φ fun b => aux_sym_8658 (D.aux_sym_31 b))
    (h0 : finsetDef_249 t T T₀ s ∅ ≠ 0) : F.val (aux_sym_2072 (finsetDef_249 t T T₀ s ∅) (D.auxDef_5393 y)) ≤
      Φ + (∑ b, aux_sym_8658 (D.aux_sym_31 b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.aux_decl_60 b := by
  have hsub : ∀ b, (finsetDef_348 V fun q : Q D => q.isLeft ∧ aux_sym_115 D q = b) ⊆ finsetDef_348 V fun q => aux_sym_115 D q = b :=
    fun b => aux_subset_lem_137 fun _ h => h.2
  have h_step_31698 : ∀ b, ∀ u ∈ finsetDef_348 V fun q : Q D => q.isLeft ∧ aux_sym_115 D q = b, ∀ (h : auxDef_10749 Z₀ W₀ X X₀ t) x,
      auxDef_4786 t u h x ≠ 0 → optionDef_32 u x = some (aux_sym_2394 t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (aux_lem_25692 v)
    · obtain ⟨hq, rfl⟩ := aux_iff_lem_160.1 hu
      exact congrArg some (aux_lem_6364 hx hq)
  have hres := aux_lem_19107 t T T₀ s
  have h1 : aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_13768 t) ≠ 0 := fun h =>
    hres.aux_sym_356 h0 (by rw [h]; exact funext fun _ => zero_mul _)
  have h2 : aux_sym_5172 t T T₀ s ≠ 0 := fun h => ne_zero_of_finset_lem_35 (aux_lem_14832 hD) hsub h_step_31698 h1
    (funext fun x => by rw [aux_lem_29014, h]; rfl)
  have v1 : F.val (aux_sym_2072 (aux_sym_5172 t T T₀ s) (Sum.elim y D.pos)) ≤ _ := hΦ _ _ _ _ h2
  have v2 := F.le_of_prod_lem_5 (Sum.map id Sum.inl) (aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_4786 t)) (aux_sym_5172 t T T₀ s) (fun _ _ => 1)
    auxDef_9326 (fun x => by rw [aux_lem_29014, prod_const_one, one_mul]) (D.auxDef_5393 y)
  rw [show D.auxDef_5393 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl] at v2
  have v3 : ∑ b, aux_sym_8658 (D.aux_sym_31 b) * Real.log (aux_decl_376 Z₀ W₀ t b).card ≤ ∑ b, aux_sym_8658 (D.aux_sym_31 b) *
      (Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.aux_sym_1288)) := sum_le_sum fun b _ => by
    by_cases hb : D.pt b = true
    · rw [hD.aux_sym_1995 b hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (log_card_le_lem_90 t hb) (aux_le_lem_9185 (aux_lem_24153 b))
  have aux_sym_5719 := log_card_le_of_finset_lem_30 F (D.auxDef_5393 y) (auxDef_12781 t T T₀ s) (fun _ => optionDef_32) (fun b h => some (aux_sym_2394 t h b))
    (aux_lem_14832 hD) hsub h_step_31698
  simp only [finset_eq_lem_145, aux_eq_lem_323] at aux_sym_5719
  have aux_sym_3314 := mul_nonpos_of_nonpos_of_nonneg
    (sum_nonpos (s := univ) fun b _ => sub_nonpos.2 (aux_le_lem_4098 (r := fun q => aux_sym_115 D q = b) hD fun _ h => h))
    (Real.log_natCast_nonneg (Fintype.card (Option (aux_sym_567 Z₀ W₀ t))))
  have v6 : F.val (aux_sym_2072 (aux_sym_1882 t Z₀ V) (D.auxDef_5393 y)) =
      Fintype.card Z₀ * ∑ j, D.aux_sym_272 j * Real.log (Fintype.card t.aux_sym_9049) := by
    simp only [aux_sym_1882, log_card_eq_lem_18, finset_eq_lem_145, aux_eq_lem_8496, Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_sum,
      mul_left_comm]
  have h_step_35123 : F.val (aux_sym_2072 (finsetDef_249 t T T₀ s ∅) (D.auxDef_5393 y)) ≤ _ := (F.aux_sym_81 hres _).trans (F.aux_sym_351 ..)
  change F.val (aux_sym_2072 (aux_decl_381 (auxDef_12781 t T T₀ s) (auxDef_13768 t)) _) ≤ _ at aux_sym_5719
  simp only [← sum_mul] at v3
  simp only [log_card_eq_lem_15, ← sum_mul] at v6 ⊢
  linarith

end aux_sym_4249.AuxNs65.aux_sym_9906
