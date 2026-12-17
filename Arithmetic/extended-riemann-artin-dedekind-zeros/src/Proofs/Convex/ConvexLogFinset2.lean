module

public import Proofs.Topology.FilterLogFinsetEq5

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def aux_sym_6193 (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ :=
  ∑ x, if ∀ p, z p = f p x then w x else 0

theorem aux_lem_8135 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

open Classical in
theorem of_sum_lem_13 [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : AuxNs451 S (aux_sym_6193 w f) := by
  classical
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, aux_decl_727, aux_sym_6193, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun p => f p x) (fun b _ hb => if_neg fun e => hb (funext e)) (by simp)]
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul, eq_self_iff_true, implies_true,
    ↓reduceIte]
  exact aux_lem_8135 (forall_congr' fun p =>
    ⟨fun hp => ⟨x, rfl, hp⟩, fun ⟨x', e, hp⟩ => hR p _ x' x e hp⟩)

omit [DecidableEq P] in
theorem aux_eq_lem_9977 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : aux_sym_6193 w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  unfold aux_sym_6193 at h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun hc => hx (if_neg hc)⟩

omit [DecidableEq P] in
theorem aux_ne_zero_lem_76 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0)
    (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    aux_sym_6193 w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro H
  have h := congrFun H fun p => f p x
  rw [aux_sym_6193, sum_eq_single x (fun b _ hb => if_neg fun e => hb (hf x b e).symm) (by simp)] at h
  exact hx (by simpa using h)

theorem aux_le_lem_4036 {Q : Type} (F : AuxStruct18 Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)]
    (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨
      ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (aux_sym_2072 (aux_sym_6193 w f') y') ≤ F.val (aux_sym_2072 (aux_sym_6193 w f) y) := by
  classical
  have hπ : ∀ p', ∃ p, (∀ x x', f' p' x = f' p' x') ∨
      (y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') := fun p' =>
    (h p').elim (fun hc => ⟨Classical.arbitrary P, Or.inl hc⟩)
      fun ⟨p, hp⟩ => ⟨p, Or.inr hp⟩
  choose π hπ using hπ
  have h1 : F.val (aux_sym_2072 (aux_sym_6193 w f') (y ∘ π)) ≤ F.val (aux_sym_2072 (aux_sym_6193 w f) y) := by
    rw [← F.push' π]
    refine F.aux_sym_81 (of_sum_lem_13 w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x)
      ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans ((hπ p').elim (fun hc => hc x x') fun hk => hk.2 x x' hx)
    · simp only [aux_sym_4249.push, aux_sym_6193]
      exact sum_congr rfl fun x _ => aux_lem_8135
        ⟨fun H _ p' hp => hp ▸ H p', fun H p' => H _ p' rfl⟩
  have h2 := F.log_card_le_lem_20 (aux_sym_6193 w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' =>
    (aux_eq_lem_9977 hz).elim fun x hx => mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  refine h2.trans ((add_le_add h1 (sum_nonpos fun p' _ => ?_)).trans_eq (add_zero _))
  rcases hπ p' with hc | ⟨hy, -⟩
  · obtain h0 | h0 :=
      Nat.le_one_iff_eq_zero_or_eq_one.1
        ((card_le_one (s := univ.image (f' p'))).2 (by simpa using hc))
    all_goals simp [h0]
  · simp [hy, F.aux_sym_5506]

scoped instance h_step_11132 (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def aux_decl_424 (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def auxDef_3963 (G : Flat) (w : Ω → ℚ) (y : P → AuxNs119) (κ : P → Setoid Ω) : ℝ :=
  G.val (aux_sym_2072 (aux_sym_6193 w fun p => Quotient.mk (κ p)) y)

def aux_sym_9594 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω :=
  if p ∈ N then κ p ⊓ σ else κ p

def aux_sym_10069 (y : P → AuxNs119) (S : Finset P) : ℝ := aux_sym_8658 (y '' S)

theorem aux_le_lem_9423 {s s' : Setoid Ω} (h : s ≤ s') : aux_decl_424 s' ≤ aux_decl_424 s := by
  have hc : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective
      (Quotient.lift (Quotient.mk s') fun _ _ e => Quotient.sound (h e))
        fun q => Quotient.inductionOn q fun a => ⟨Quotient.mk s a, rfl⟩
  unfold aux_decl_424
  rcases (Nat.card (Quotient s')).eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hc)

omit [Fintype Ω] [Fintype P] in
theorem eq_of_finset_lem_224 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    aux_sym_9594 κ N σ p = κ p ⊓ σ :=
  if_pos h

omit [Fintype Ω] [Fintype P] in
theorem eq_of_finset_lem_40 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    aux_sym_9594 κ N σ p = κ p :=
  if_neg h

omit [Fintype Ω] [Fintype P] in
theorem le_of_finset_lem_144 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) :
    aux_sym_9594 κ N σ p ≤ κ p := by
  unfold aux_sym_9594
  split_ifs <;> simp

omit [Fintype Ω] [Fintype P] in
theorem le_of_finset_lem_84 {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p)
    (h' : p ∈ N → s ≤ σ) :
    s ≤ aux_sym_9594 κ N σ p := by
  unfold aux_sym_9594
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem aux_eq_lem_5161 (κ : P → Setoid Ω) (σ : Setoid Ω) : aux_sym_9594 κ ∅ σ = κ :=
  funext fun p => eq_of_finset_lem_40 κ σ (notMem_empty p)

omit [Fintype Ω] [Fintype P] in
theorem eq_of_finset_lem_313 (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    aux_sym_9594 κ (insert q N) σ = aux_sym_9594 (aux_sym_9594 κ N σ) {q} σ := by
  funext p
  unfold aux_sym_9594
  split_ifs <;> simp_all [inf_assoc]

omit [Fintype P] [DecidableEq P] in
theorem eq_of_finset_lem_258 (y : P → AuxNs119) (S : Finset P) : (aux_sym_9435 fun v : S => y v) = aux_sym_10069 y S := by
  rw [aux_eq_lem_11216, aux_sym_10069, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem le_of_convex_finset_lem {y : P → AuxNs119} {S : Finset P} {y' : P' → AuxNs119}
    (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    aux_sym_10069 y S ≤ aux_sym_9435 y' := by
  rw [← eq_of_finset_lem_258]
  exact le_of_convex_lem_2 _ _ fun v => h v v.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem le_of_finset_lem_81 {y : P → AuxNs119} {S : Finset P} {y' : P' → AuxNs119} (h : ∀ i, ∃ p ∈ S, y p = y' i) :
    aux_sym_9435 y' ≤ aux_sym_10069 y S := by
  rw [← eq_of_finset_lem_258]
  refine le_of_convex_lem_2 _ _ fun i => subset_convexHull ℝ _ ?_
  obtain ⟨p, hp, e⟩ := h i
  exact ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem aux_le_lem_8887 [Nonempty P] {y : P → AuxNs119} {y' : P' → AuxNs119} {κ : P → Setoid Ω}
    {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : auxDef_3963 G w y' κ' ≤ auxDef_3963 G w y κ := by
  refine aux_le_lem_4036 G.toAuxStruct18 w _ _ y y' fun p' => (h p').imp (fun hp x x' => ?_) fun ⟨p, hy, hk⟩ =>
      ⟨p, hy, fun x x' e => Quotient.sound (hk (Quotient.exact e))⟩
  beta_reduce
  rw [hp]
  exact Quotient.sound trivial

theorem aux_le_lem_9215 [Nonempty P] (y : P → AuxNs119) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    auxDef_3963 G w y κ' ≤ auxDef_3963 G w y κ :=
  aux_le_lem_8887 G w fun p => Or.inr ⟨p, rfl, h p⟩

theorem aux_eq_lem_13511 [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → AuxNs119) :
    G.val (aux_sym_2072 (aux_sym_6193 w f) y) = auxDef_3963 G w y fun p => Setoid.ker (f p) :=
  le_antisymm
    (aux_le_lem_4036 G.toAuxStruct18 w _ f y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.exact e⟩)
    (aux_le_lem_4036 G.toAuxStruct18 w f _ y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.sound e⟩)

theorem aux_le_lem_3792 (y : P → AuxNs119) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) :
    auxDef_3963 G w y κ ≤ 0 := by
  refine (aux_le_lem_8887 G w (y := fun _ : Unit => y u) (κ := fun _ => κ u) fun p => ?_).trans_eq
    (G.aux_sym_10984 _ _ fun _ _ => rfl)
  rcases eq_or_ne p u with rfl | hp
  exacts [Or.inr ⟨(), rfl, le_rfl⟩, Or.inl (h p hp)]

end aux_sym_4249.AuxNs65.AuxNs439
