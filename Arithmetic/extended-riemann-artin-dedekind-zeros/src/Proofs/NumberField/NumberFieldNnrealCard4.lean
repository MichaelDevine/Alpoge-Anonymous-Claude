module

public import Proofs.Measure.MeasureGaloisNumberField204

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.NumberFieldNnrealNs2

def AuxNs1035 (r₁ r₂ N : ℕ) (M : Multiset (ℕ × ℕ)) : Prop := (∀ t ∈ M, t.1 ≤ r₁ ∧ t.2 ≤ r₂) ∧ Multiset.card M ≤ N

theorem of_card_multiset_lem {r₁ r₂ N : ℕ} {S : Multiset (ℕ × ℕ)} (h1 : ∀ t ∈ S, t.1 ≤ r₁ ∧ t.2 ≤ r₂)
    (h2 : Multiset.card S ≤ N) : AuxNs1035 r₁ r₂ N S :=
  And.intro h1 h2

def aux_sym_139 (c k : ℕ) : Multiset (ℕ × ℕ) := (Multiset.range k).map fun j => (c, j + 1)

theorem aux_lem_28399 (c : ℕ) : aux_sym_139 c 0 = 0 := by simp [aux_sym_139]

theorem aux_eq_lem_13377 (c k : ℕ) : aux_sym_139 c (k + 1) = (c, k + 1) ::ₘ aux_sym_139 c k := by
  simp [aux_sym_139, Multiset.range_succ]

theorem card_multiset_eq_lem_2 (c k : ℕ) : Multiset.card (aux_sym_139 c k) = k := by simp [aux_sym_139]

theorem le_of_multiset_lem_3 {r₁ r₂ a b : ℕ} {S : Multiset (ℕ × ℕ)} (ha : a ≤ r₁) (hb : b ≤ r₂)
    (hS : ∀ u ∈ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂) : ∀ u ∈ (a, b) ::ₘ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  rcases Multiset.mem_cons.1 hu with rfl | hu
  · exact ⟨ha, hb⟩
  · exact hS u hu

theorem aux_lem_23324 {r₁ r₂ : ℕ} {S T : Multiset (ℕ × ℕ)} (hS : ∀ u ∈ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂)
    (hT : ∀ u ∈ T, u.1 ≤ r₁ ∧ u.2 ≤ r₂) : ∀ u ∈ S + T, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  rcases Multiset.mem_add.1 hu with hu | hu
  · exact hS u hu
  · exact hT u hu

theorem aux_le_lem_3224 {r₁ r₂ c k : ℕ} (hc : c ≤ r₁) (hk : k ≤ r₂) :
    ∀ u ∈ aux_sym_139 c k, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  simp only [aux_sym_139, Multiset.mem_map, Multiset.mem_range] at hu
  obtain ⟨j, hj, rfl⟩ := hu
  exact ⟨hc, show j + 1 ≤ r₂ by omega⟩

theorem aux_sym_84 {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (aux_sym_1264 : ∀ M t, AuxNs1035 r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (c : ℕ) (hc : c ≤ r₁) (k : ℕ)
    (hk : k ≤ r₂) (hN : Multiset.card X + k ≤ N) : φ X ≤ φ (X + aux_sym_139 c k) + k * δ := by
  induction k with
  | zero => simp [aux_lem_28399]
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := aux_sym_1264 (X + aux_sym_139 c k) (c, k + 1)
      (of_card_multiset_lem (le_of_multiset_lem_3 hc hk (aux_lem_23324 hX (aux_le_lem_3224 hc (by omega))))
        (by simp only [Multiset.card_cons, Multiset.card_add, card_multiset_eq_lem_2]; omega))
    rw [aux_eq_lem_13377, Multiset.add_cons]
    push_cast
    linarith

theorem shift {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (aux_sym_1264 : ∀ M t, AuxNs1035 r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (h_step_1963 : ∀ M t, AuxNs1035 r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AuxNs1035 r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (c : ℕ) (hc : c + 1 ≤ r₁) (k : ℕ) (hk : k + 1 ≤ r₂) (X : Multiset (ℕ × ℕ))
    (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + k + 3 ≤ N) :
    φ ((c + 1, k + 1) ::ₘ (X + aux_sym_139 c k)) ≤ φ (X + aux_sym_139 c (k + 1)) + (k + 3) * δ := by
  induction k generalizing X with
  | zero =>
    have h1 := aux_sym_1264 ((c + 1, 1) ::ₘ X) (c, 0)
      (of_card_multiset_lem (le_of_multiset_lem_3 (by omega) (by omega) (le_of_multiset_lem_3 hc (by omega) hX))
        (by simp only [Multiset.card_cons]; omega))
    have h2 := hswap X c 0
      (of_card_multiset_lem (le_of_multiset_lem_3 hc hk (le_of_multiset_lem_3 (by omega) (by omega) hX))
        (by simp only [Multiset.card_cons]; omega))
    have h3 := h_step_1963 ((c, 1) ::ₘ X) (c + 1, 0)
      (of_card_multiset_lem (le_of_multiset_lem_3 hc (by omega) (le_of_multiset_lem_3 (by omega) (by omega) hX))
        (by simp only [Multiset.card_cons]; omega)) (Or.inr rfl)
    rw [Multiset.cons_swap] at h1
    rw [aux_eq_lem_13377]
    simp only [aux_lem_28399, add_zero, Multiset.add_cons, Nat.cast_zero, zero_add] at h1 h2 h3 ⊢
    linarith
  | succ k ih =>
    have h_step_12413 := hswap (X + aux_sym_139 c k) c (k + 1)
      (of_card_multiset_lem (le_of_multiset_lem_3 hc hk (le_of_multiset_lem_3 (by omega) (by omega)
        (aux_lem_23324 hX (aux_le_lem_3224 (by omega) (by omega)))))
        (by simp only [Multiset.card_cons, Multiset.card_add, card_multiset_eq_lem_2]; omega))
    have hi := ih (by omega) ((c, k + 1 + 1) ::ₘ X) (le_of_multiset_lem_3 (by omega) hk hX)
      (by simp only [Multiset.card_cons]; omega)
    have e1 : X + aux_sym_139 c (k + 1) = (c, k + 1) ::ₘ (X + aux_sym_139 c k) := by
      rw [aux_eq_lem_13377, Multiset.add_cons]
    have e2 : ((c, k + 1 + 1) ::ₘ X) + aux_sym_139 c k = (c, k + 1 + 1) ::ₘ (X + aux_sym_139 c k) :=
      Multiset.cons_add _ _ _
    have aux_sym_7858 : ((c, k + 1 + 1) ::ₘ X) + aux_sym_139 c (k + 1) = X + aux_sym_139 c (k + 1 + 1) := by
      rw [Multiset.cons_add, aux_eq_lem_13377 c (k + 1), Multiset.add_cons]
    rw [e2, aux_sym_7858] at hi
    rw [e1]
    push_cast at hi ⊢
    linarith

theorem aux_decl_171 {r₁ r₂ N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (aux_sym_1264 : ∀ M t, AuxNs1035 r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (h_step_1963 : ∀ M t, AuxNs1035 r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AuxNs1035 r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (c : ℕ) (hc : c + 1 ≤ r₁) (b : ℕ) (hb : b ≤ r₂) (X : Multiset (ℕ × ℕ))
    (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + b + 2 ≤ N) :
    φ (X + aux_sym_139 (c + 1) b) ≤ φ (X + aux_sym_139 c b) + b * (b + 2) * δ := by
  induction b generalizing X with
  | zero => simp [aux_lem_28399]
  | succ b ih =>
    have hi := ih (by omega) ((c + 1, b + 1) ::ₘ X) (le_of_multiset_lem_3 hc hb hX)
      (by simp only [Multiset.card_cons]; omega)
    have hs := shift aux_sym_1264 h_step_1963 hswap c hc b hb X hX (by omega)
    have e : ((c + 1, b + 1) ::ₘ X) + aux_sym_139 c b = (c + 1, b + 1) ::ₘ (X + aux_sym_139 c b) :=
      Multiset.cons_add _ _ _
    rw [e] at hi
    rw [aux_eq_lem_13377 (c + 1) b, Multiset.add_cons, ← Multiset.cons_add]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hδ]

theorem aux_sym_188 {r₁ r₂ N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (aux_sym_1264 : ∀ M t, AuxNs1035 r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (h_step_1963 : ∀ M t, AuxNs1035 r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AuxNs1035 r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (b : ℕ) (hb : b ≤ r₂) (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂)
    (hN : Multiset.card X + b + 2 ≤ N) (c : ℕ) (hc : c ≤ r₁) :
    φ (X + aux_sym_139 c b) ≤ φ (X + aux_sym_139 0 b) + c * (b * (b + 2)) * δ := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 := aux_decl_171 hδ aux_sym_1264 h_step_1963 hswap c hc b hb X hX hN
    have h2 := ih (by omega)
    push_cast
    nlinarith

theorem clear {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (h_step_1963 : ∀ M t, AuxNs1035 r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (b : ℕ) (hb : b ≤ r₂)
    (hN : Multiset.card X + b ≤ N) : φ (X + aux_sym_139 0 b) ≤ φ X + b * δ := by
  induction b with
  | zero => simp [aux_lem_28399]
  | succ b ih =>
    have h1 := h_step_1963 (X + aux_sym_139 0 b) (0, b + 1)
      (of_card_multiset_lem (le_of_multiset_lem_3 (Nat.zero_le _) hb (aux_lem_23324 hX (aux_le_lem_3224 (Nat.zero_le _)
        (by omega)))) (by simp only [Multiset.card_cons, Multiset.card_add, card_multiset_eq_lem_2]; omega))
      (Or.inl rfl)
    have h2 := ih (by omega) (by omega)
    rw [aux_eq_lem_13377, Multiset.add_cons]
    push_cast
    linarith

theorem le_of_card_multiset_lem {r₁ r₂ n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (aux_sym_1264 : ∀ M t, AuxNs1035 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (h_step_1963 : ∀ M t, AuxNs1035 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AuxNs1035 r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + 1 ≤ n) :
    φ ((r₁, r₂) ::ₘ X) ≤ φ X + 4 * (r₁ + 1) * (r₂ + 1) ^ 2 * δ := by
  have hr1 : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg _
  have aux_sym_4352 : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg _
  by_cases h0 : r₁ = 0 ∨ r₂ = 0
  · have h := h_step_1963 X (r₁, r₂) (of_card_multiset_lem (le_of_multiset_lem_3 le_rfl le_rfl hX)
      (by simp only [Multiset.card_cons]; omega)) h0
    have hC : (1 : ℝ) ≤ 4 * (r₁ + 1) * (r₂ + 1) ^ 2 := by
      nlinarith [mul_nonneg hr1 aux_sym_4352, mul_nonneg aux_sym_4352 aux_sym_4352, mul_nonneg hr1 (mul_nonneg aux_sym_4352 aux_sym_4352)]
    nlinarith [mul_nonneg (sub_nonneg.2 hC) hδ]
  · push_neg at h0
    obtain ⟨c, rfl⟩ : ∃ c, r₁ = c + 1 := ⟨r₁ - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, r₂ = k + 1 := ⟨r₂ - 1, by omega⟩
    have hf := aux_sym_84 aux_sym_1264 ((c + 1, k + 1) ::ₘ X) (le_of_multiset_lem_3 le_rfl le_rfl hX) c (by omega) k
      (by omega) (by simp only [Multiset.card_cons]; omega)
    rw [Multiset.cons_add] at hf
    have hs := shift aux_sym_1264 h_step_1963 hswap c le_rfl k le_rfl X hX (by omega)
    have hd := aux_sym_188 hδ aux_sym_1264 h_step_1963 hswap (k + 1) le_rfl X hX (by omega) c (by omega)
    have hc := clear h_step_1963 X hX (k + 1) le_rfl (by omega)
    push_cast at hd hc ⊢
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h_step_36023 : (0 : ℝ) ≤ 4 * ((c : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1) ^ 2 -
        ((k : ℝ) + ((k : ℝ) + 3) + (c : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + 2)) + ((k : ℝ) + 1)) := by
      nlinarith [mul_nonneg hc0 (sq_nonneg ((k : ℝ) + 2)), sq_nonneg (k : ℝ)]
    nlinarith [mul_nonneg h_step_36023 hδ]

theorem le_of_multiset_lem_2 (r₁ r₂ n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (φ : Multiset (ℕ × ℕ) → ℝ) (h0 : φ 0 = 0)
    (aux_sym_1264 : ∀ M t, AuxNs1035 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (h_step_1963 : ∀ M t, AuxNs1035 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AuxNs1035 r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ) :
    φ (n • {(r₁, r₂)}) ≤ 4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * δ := by
  have key : ∀ m, m ≤ n →
      φ (Multiset.replicate m (r₁, r₂)) ≤ m * (4 * (r₁ + 1) * (r₂ + 1) ^ 2 * δ) := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      have h1 := le_of_card_multiset_lem hδ aux_sym_1264 h_step_1963 hswap (Multiset.replicate m (r₁, r₂))
        (fun u hu => by rw [Multiset.eq_of_mem_replicate hu]; exact ⟨le_rfl, le_rfl⟩)
        (by rw [Multiset.card_replicate]; omega)
      have h2 := ih (by omega)
      rw [Multiset.replicate_succ]
      push_cast
      linarith
  rw [Multiset.nsmul_singleton]
  exact (key n le_rfl).trans_eq (by ring)

end aux_sym_10207.NumberFieldNnrealNs2

end
