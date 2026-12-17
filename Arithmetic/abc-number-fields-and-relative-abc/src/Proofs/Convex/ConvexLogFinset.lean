module

public import Proofs.Topology.FilterLogFinsetEq2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def aux_sym_6193 (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ := ∑ x, if ∀ p, z p = f p x then w x else 0

theorem aux_lem_8135 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

open Classical in
theorem of_sum_lem_13 [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : AuxNs451 S (aux_sym_6193 w f) := by
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, aux_decl_727, aux_sym_6193, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single fun p => f p x]
  · have key : ∀ p, (∃ x', f p x' = f p x ∧ R p (z p) x') ↔ R p (z p) x :=
      fun p => ⟨fun ⟨x', h, h'⟩ => hR p _ x' x h h', fun h => ⟨x, rfl, h⟩⟩
    simp [key, Fintype.prod_boole]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (funext h), mul_zero]
  · simp

omit [DecidableEq P] in
theorem aux_eq_lem_9977 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : aux_sym_6193 w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun h' => hx (ite_eq_right h')⟩

omit [DecidableEq P] in
theorem aux_ne_zero_lem_76 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0) (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    aux_sym_6193 w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => f p x, ?_⟩
  rw [aux_sym_6193, sum_eq_single x]
  · simpa using hx
  · exact fun x' _ h => ite_eq_right fun h' => h (hf x x' h').symm
  · simp

theorem aux_le_lem_4036 {Q : Type} (F : AuxStruct18 Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)] (w : Ω → ℚ)
    (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨ ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (aux_sym_2072 (aux_sym_6193 w f') y') ≤ F.val (aux_sym_2072 (aux_sym_6193 w f) y) := by
  classical
  have h' : ∀ p', ∃ p, (∀ x x', f p x = f p x' → f' p' x = f' p' x') ∧
      ((∀ x x', f' p' x = f' p' x') ∨ y p = y' p') := fun p' => by
    rcases h p' with hc | ⟨p, hp, hr⟩
    exacts [⟨Classical.arbitrary P, fun x x' _ => hc x x', .inl hc⟩, ⟨p, hr, .inr hp⟩]
  choose π h_step_31698 h_step_12597 using h'
  have merge : F.val (aux_sym_2072 (aux_sym_6193 w f') (y ∘ π)) ≤ F.val (aux_sym_2072 (aux_sym_6193 w f) y) := by
    rw [← F.push']
    refine F.aux_sym_81 (of_sum_lem_13 w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x) ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans (h_step_31698 p' x x' hx)
    · refine sum_congr rfl fun x _ => aux_lem_8135 ⟨?_, fun hz p' => hz _ p' rfl⟩
      rintro hz p p' rfl
      exact hz p'
  have move := F.log_card_le_lem_20 (aux_sym_6193 w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' => by
    obtain ⟨x, hx⟩ := aux_eq_lem_9977 hz
    exact mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  rw [sum_eq_zero, add_zero] at move
  · exact move.trans merge
  intro p' _
  rcases h_step_12597 p' with hc | hp
  · have hcard : #(univ.image (f' p')) ≤ 1 := card_le_one.2 (by simpa using hc)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h0 <;> simp [h0]
  · rw [Function.comp, hp, F.aux_sym_5506, mul_zero]

scoped instance h_step_11132 (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def aux_decl_424 (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def auxDef_3963 (G : Flat) (w : Ω → ℚ) (y : P → AuxNs119) (κ : P → Setoid Ω) : ℝ :=
  G.val (aux_sym_2072 (aux_sym_6193 w fun p => Quotient.mk (κ p)) y)

def aux_sym_9594 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω := if p ∈ N then κ p ⊓ σ else κ p

def aux_sym_10069 (y : P → AuxNs119) (S : Finset P) : ℝ := aux_sym_8658 (y '' S)

omit [Fintype Ω] in
theorem aux_le_lem_8789 (s : Setoid Ω) : 0 ≤ aux_decl_424 s := Real.log_natCast_nonneg _

theorem aux_le_lem_9423 {s s' : Setoid Ω} (h : s ≤ s') : aux_decl_424 s' ≤ aux_decl_424 s := by
  have hle : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective (Quotient.map id h) fun a => Quotient.inductionOn a fun x => ⟨⟦x⟧, rfl⟩
  rcases Nat.eq_zero_or_pos (Nat.card (Quotient s')) with h0 | h0
  · rw [aux_decl_424, h0, Nat.cast_zero, Real.log_zero]
    exact aux_le_lem_8789 s
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)

omit [Fintype Ω] [Fintype P] in
theorem eq_of_finset_lem_224 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    aux_sym_9594 κ N σ p = κ p ⊓ σ := ite_eq_left h

omit [Fintype Ω] [Fintype P] in
theorem eq_of_finset_lem_40 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    aux_sym_9594 κ N σ p = κ p := ite_eq_right h

omit [Fintype Ω] [Fintype P] in
theorem le_of_finset_lem_144 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : aux_sym_9594 κ N σ p ≤ κ p := by
  unfold aux_sym_9594
  split_ifs
  exacts [inf_le_left, le_rfl]

omit [Fintype Ω] [Fintype P] in
theorem le_of_finset_lem_84 {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p) (h' : p ∈ N → s ≤ σ) :
    s ≤ aux_sym_9594 κ N σ p := by
  unfold aux_sym_9594
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem aux_eq_lem_5161 (κ : P → Setoid Ω) (σ : Setoid Ω) : aux_sym_9594 κ ∅ σ = κ := by
  funext p
  simp [aux_sym_9594]

omit [Fintype Ω] [Fintype P] in
theorem eq_of_finset_lem_313 (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    aux_sym_9594 κ (insert q N) σ = aux_sym_9594 (aux_sym_9594 κ N σ) {q} σ := by
  funext p
  by_cases hq : p = q <;> by_cases hN : p ∈ N <;> simp_all [aux_sym_9594]

omit [Fintype P] [DecidableEq P] in
theorem eq_of_finset_lem_258 (y : P → AuxNs119) (S : Finset P) : (aux_sym_9435 fun v : S => y v) = aux_sym_10069 y S := by
  rw [aux_eq_lem_11216, aux_sym_10069, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem le_of_convex_finset_lem {y : P → AuxNs119} {S : Finset P} {y' : P' → AuxNs119} (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    aux_sym_10069 y S ≤ aux_sym_9435 y' :=
  eq_of_finset_lem_258 y S ▸ le_of_convex_lem_2 _ _ fun p => h p p.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem le_of_finset_lem_81 {y : P → AuxNs119} {S : Finset P} {y' : P' → AuxNs119} (h : ∀ i, ∃ p ∈ S, y p = y' i) : aux_sym_9435 y' ≤ aux_sym_10069 y S :=
  eq_of_finset_lem_258 y S ▸ le_of_convex_lem_2 _ _ fun i =>
    let ⟨p, hp, e⟩ := h i
    subset_convexHull ℝ _ ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem aux_le_lem_8887 [Nonempty P] {y : P → AuxNs119} {y' : P' → AuxNs119} {κ : P → Setoid Ω} {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : auxDef_3963 G w y' κ' ≤ auxDef_3963 G w y κ := by
  refine aux_le_lem_4036 G.toAuxStruct18 w _ _ y y' fun p' => (h p').imp (fun h0 x x' => Quotient.sound ?_) ?_
  · rw [h0]; trivial
  · rintro ⟨p, hp, hle⟩
    exact ⟨p, hp, fun x x' hx => Quotient.sound (hle (Quotient.exact hx))⟩

theorem aux_le_lem_9215 [Nonempty P] (y : P → AuxNs119) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    auxDef_3963 G w y κ' ≤ auxDef_3963 G w y κ :=
  aux_le_lem_8887 G w fun p => .inr ⟨p, rfl, h p⟩

theorem aux_eq_lem_13511 [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → AuxNs119) :
    G.val (aux_sym_2072 (aux_sym_6193 w f) y) = auxDef_3963 G w y fun p => Setoid.ker (f p) :=
  le_antisymm (aux_le_lem_4036 G.toAuxStruct18 w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.exact h⟩)
    (aux_le_lem_4036 G.toAuxStruct18 w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.sound h⟩)

theorem aux_le_lem_3792 (y : P → AuxNs119) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) : auxDef_3963 G w y κ ≤ 0 := by
  have h1 : auxDef_3963 G w y κ ≤ auxDef_3963 G w (fun _ : Unit => y u) fun _ => κ u := aux_le_lem_8887 G w fun p => by
    by_cases hp : p = u
    exacts [.inr ⟨(), by rw [hp], by rw [hp]⟩, .inl (h p hp)]
  exact h1.trans (G.aux_sym_10984 _ _ fun _ _ => rfl).le

end aux_sym_4249.AuxNs65.AuxNs439
