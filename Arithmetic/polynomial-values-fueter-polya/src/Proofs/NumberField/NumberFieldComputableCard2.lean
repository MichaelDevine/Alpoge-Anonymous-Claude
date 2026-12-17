module
public import Proofs.NumberField.NumberFieldMvpolyFinrank62

@[expose] public section

noncomputable section
namespace aux_sym_5167
open aux_sym_349

theorem AuxNs4834.AuxNs1608.mono {T : AuxNs4834} {J₀ Q J₁ Q₁ : ℕ} (h : T.AuxNs1608 J₀ Q) (aux_sym_5952 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    T.AuxNs1608 J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 aux_sym_5952) hJ') y ⟨hy.zero, hy.adm, fun v aux_sym_6589 l => le_trans ?_ (hy.small v aux_sym_6589 l), hy.wt, hy.aux_sym_734⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

def cardListDef (aux_sym_5464 : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List AuxNs4834, (∀ T ∈ 𝒯, T.AuxNs406 ∧ T.k ≤ aux_sym_5464 k) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.AuxNs1608 J₀ Q) → AuxStruct12 ι κ φ n s k ((J₀ + Q + 1) * aux_sym_5464 k) ((Q + 1) * aux_sym_5464 k)

def cardDef_132 (aux_sym_10515 : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ aux_sym_10515 k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → AuxStruct12 (ι × Fin d) (κ × Fin d) Unit n s (aux_sym_10515 k) J₀ Q →
    wittNumberFieldMvpolyDef_16 d ι κ n s k J₀ ((Q + 1) * aux_sym_10515 k)

def computableDef_193 : Prop := ∃ (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ), Computable aux_sym_2417 ∧ Computable kf ∧ ∀ l, auxDef_1961 s l (aux_sym_2417 l) (kf l)

theorem aux_exists_lem_191 : ∃ s : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, auxDef_1961 s l m κ :=
  aux_sym_4249.AuxNs4096.aux_sym_9450.aux_lem_21353

theorem card_le_lem_374 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (AuxStruct24 r) ≤ aux_sym_5822 d r s l m κ ∧ 7 ≤ aux_sym_5822 d r s l m κ ∧ d + 1 ≤ aux_sym_5822 d r s l m κ ∧ m + 1 ≤ aux_sym_5822 d r s l m κ := by
  have h1 : m + 1 ≤ aux_sym_4230 m * (l + s + 1) + aux_sym_4202 d κ (d + 1) := by
    have : m + 1 ≤ aux_sym_4230 m := by unfold aux_sym_4230; nlinarith
    nlinarith [Nat.zero_le (aux_sym_4202 d κ (d + 1)), Nat.zero_le (aux_sym_4230 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (AuxStruct24 r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = aux_sym_4230 m * (l + s + 1) + aux_sym_4202 d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [aux_sym_5822, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have aux_sym_10106 : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h_step_21241 : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h_step_256 : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem aux_le_lem_6752 (d t : ℕ) : 2 ≤ aux_sym_9056 d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold aux_sym_9056
  nlinarith

theorem list_le_lem_3 {aux_sym_5464 aux_sym_10515 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hC : cardListDef aux_sym_5464) (hO : cardDef_132 aux_sym_10515) (hF : numberFieldFinrankDef_95 cF)
    (hA : primeProdDef_3) (hG : AuxNs1830) {s m κ d t : ℕ} (hd : 1 ≤ d) (hc : auxDef_1961 s (aux_sym_9989 s d t) m κ) :
    ∃ 𝒯 : List AuxNs4834, (∀ T ∈ 𝒯, T.AuxNs406 ∧ T.k ≤ aux_sym_5464 (aux_sym_10515 (aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) m κ))) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.AuxNs1608 J₀ Q) → aux_sym_4157.aux_sym_6738 d (1 / (t + 1)) (aux_sym_5446 cF d t
        ((J₀ + Q + 1) * aux_sym_5464 (aux_sym_10515 (aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) m κ)))
        (((Q + 1) * aux_sym_5464 (aux_sym_10515 (aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) m κ)) + 1) * aux_sym_10515 (aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) m κ))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) m κ := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := card_le_lem_374 s (aux_sym_9989 s d t) m κ hd (aux_le_lem_6752 d t)
  rw [← hk] at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have h_step_3248 : k ≤ aux_sym_10515 k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (AuxStruct24 (aux_sym_9056 d t) × Fin d) (Fin 7 × Fin d) Unit (m + 1) (d + 1) (aux_sym_10515 k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos m) (h4.trans h_step_3248) (h3.trans h_step_3248)
  refine ⟨𝒯, hT, fun J₀ Q hH => hG cF hF hA s m κ d t _ _ hd hc ?_⟩
  rw [← hk]
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos m) h4 h3 (h J₀ Q hH)

theorem le_of_number_field_lem_37 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ aux_sym_4157.finrankIdealLogDef_6 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem aux_sym_7083 (ε A : ℝ) : aux_sym_4157.aux_sym_6738 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

theorem aux_lem_27015 {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : aux_sym_4157.aux_sym_6738 d ε A) : aux_sym_4157.aux_sym_6738 d ε' A := by
  intro F _ _ hF x h0 h1
  have h2 := h F hF x h0 h1
  have h3 := mul_le_mul_of_nonneg_right hε (le_of_number_field_lem_37 x)
  linarith

theorem mem_of_list_lem_4 (hM : auxDef_195) (𝒯 : List AuxNs4834) (h : ∀ T ∈ 𝒯, T.AuxNs406) : ∃ J₀ Q, ∀ T ∈ 𝒯, T.AuxNs1608 J₀ Q := by
  induction 𝒯 with
  | nil => exact ⟨0, 0, by simp⟩
  | cons T l ih =>
    obtain ⟨J, Q, hl⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    obtain ⟨J', Q', hT⟩ := hM T (h T List.mem_cons_self)
    refine ⟨max J J', max Q Q', List.forall_mem_cons.2 ⟨hT.mono (le_max_right _ _) (le_max_right _ _), fun T' hT' => ?_⟩⟩
    exact (hl T' hT').mono (le_max_left _ _) (le_max_left _ _)

theorem aux_lem_11626 {aux_sym_5464 aux_sym_10515 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hM : auxDef_195) (hC : cardListDef aux_sym_5464) (hO : cardDef_132 aux_sym_10515)
    (hF : numberFieldFinrankDef_95 cF) (hA : primeProdDef_3) (hG : AuxNs1830) : aux_sym_4157.auxDef_122 := by
  intro ε hε d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, aux_sym_7083 _ _⟩
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := aux_exists_lem_191
  obtain ⟨m, κ, hc⟩ := hs (aux_sym_9989 s d t)
  obtain ⟨𝒯, hT, h⟩ := list_le_lem_3 hC hO hF hA hG hd hc
  obtain ⟨J₀, Q, hH⟩ := mem_of_list_lem_4 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, aux_lem_27015 ht.le (h J₀ Q hH)⟩

end aux_sym_5167
