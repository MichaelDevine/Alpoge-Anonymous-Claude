import Proofs.Valuation.ValuationDerivationAlgHom8

noncomputable section

namespace aux_sym_5167.AuxNs899

open aux_sym_5167.AuxNs3564
open Classical

namespace AuxNs3877

def aux_sym_5838 {F : Type} [Field F] (T : Set F) (w w' : Valuation F Γ) : Prop :=
  ∃ len : ℝ, 0 < len ∧ ∀ g ∈ T, aux_sym_9748 (w' g) = -aux_sym_9748 (w g) ∧ aux_sym_6360 (w' g) = aux_sym_6360 (w g) - len * aux_sym_9748 (w g) ∧
    (w g ≤ 1 ↔ w' g ≤ 1)

theorem of_valuation_lem_25 {F : Type} [Field F] {T : Set F} {w w' : Valuation F Γ} (h : aux_sym_5838 T w w') :
    aux_sym_5838 T w' w := by
  obtain ⟨len, hl, h⟩ := h
  refine ⟨len, hl, fun g hg => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h g hg
  refine ⟨by rw [h1]; ring, ?_, h3.symm⟩
  rw [h2, h1]
  push_cast
  ring

structure AuxStruct203 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D)
    (base : Set F) (T : A.I × PadicAlgCl p → Set F) (j : A.I) where
  V : Type
  finite : Finite V
  S : V → aux_sym_348 p (PadicAlgCl p) F D
  src : (Σ x, (S x).Dir) → A.I × PadicAlgCl p
  aux_sym_7026 : ∀ e, A.AuxNs465 (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  edge : ∀ e e', Edge e e' → src e = src e' ∧ aux_sym_5838 (T (src e)) ((S e.1).w e.2) ((S e'.1).w e'.2)
  port : Bool → Σ x, (S x).Dir
  fld_510 : ∀ b, src (port b) = (j, 0)
  link : ∀ b, (b = false → A.c j ≠ 0) → ∀ w, (A.H j).Germ b w →
    aux_sym_5838 (T (j, 0)) w ((S (port b).1).w (port b).2)
  kinds : ∀ e, (∃ e', Edge e e') ∨ (∃ b, (b = false → A.c j ≠ 0) ∧ e = port b) ∨
    A.auxDef_9895 base (src e) ((S e.1).w e.2) ∨ A.valuationDef_6 (T (src e)) (src e) ((S e.1).w e.2)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) (port true).1 x
  core : V → Prop
  up : ∀ x, (S x).Dir
  aux_sym_7863 : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ AuxNs451 (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = aux_sym_7863 e.1 b)
  aux_sym_7826 : ∀ b, (b = false → A.c j ≠ 0) →
    (¬ core (port b).1 ∧ (port b).2 = up (port b).1) ∨
    (A.c j ≠ 0 ∧ core (port b).1 ∧ AuxNs451 (S (port b).1) (port b).2 ∧
      A.drop (j, 0) ((S (port b).1).w (port b).2) ≤ 0 ∧ ∃ b', (port b).2 = aux_sym_7863 (port b).1 b')
  aux_sym_5571 : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, ∀ a, AuxStruct101 (A.c j) a → 0 < aux_sym_9748 ((A.H j).u a (g / h)) →
    ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ a, AuxStruct101 (A.c j) a → (∃ g ∈ base, aux_sym_9748 ((A.H j).u a g) ≠ 0) →
    ∃ e, src e = (j, a) ∧ A.valuationDef_6 (T (j, a)) (j, a) ((S e.1).w e.2)

section Cut
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D) (j : A.I)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def AuxNs188 (c a ρ : K) (o : Bool) : Prop := (AuxStruct101 c a ∨ a = 0) ∧ ρ ≠ 0 ∧
  if o then ‖ρ‖ < 1 ∧ ‖c‖ ≤ max ‖a‖ ‖ρ‖ else ‖ρ‖ ≤ 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖
def AuxNs421 (a ρ : K) (o : Bool) (w : Valuation F Γ) : Prop := ∀ g, g ≠ 0 → ∃ ε > (0 : ℝ), ∀ σ, aux_sym_7570 (A.c j) a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε →
  aux_sym_6360 ((A.H j).v a σ g) = aux_sym_6360 (w g) - aux_sym_9748 (w g) * |Real.log ‖σ‖ - Real.log ‖ρ‖|

structure NormStruct (a ρ : K) (pick : K → K) where
  S : aux_sym_348 p K F D
  aux_sym_2728 : S.Dir → K
  top : S.Dir
  aux_sym_9054 : K → S.Dir
  aux_sym_6643 : S.aux_sym_6643 = (A.H j).v a ρ
  side : ∀ d, AuxNs421 A j (aux_sym_2728 d) ρ (d = top) (S.w d) ∧ S.δ d = (A.H j).δ (aux_sym_2728 d)
  fld_108 : aux_sym_2728 top = a
  norm_fld_2 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → aux_sym_9054 b ≠ top ∧ aux_sym_2728 (aux_sym_9054 b) = pick b
  all : ∀ d, d ≠ top → ‖aux_sym_2728 d - a‖ ≤ ‖ρ‖ ∧ d = aux_sym_9054 (aux_sym_2728 d)

namespace AuxNs6273

theorem aux_sym_10709 {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (aux_sym_6360 γ, -aux_sym_9748 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [aux_sym_6360, aux_sym_9748]

theorem aux_sym_85 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ aux_sym_6360 γ < aux_sym_6360 γ' ∨ (aux_sym_6360 γ = aux_sym_6360 γ' ∧ aux_sym_9748 γ' ≤ aux_sym_9748 γ) := by
  rw [aux_sym_10709 h, aux_sym_10709 h', WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_le_toLex, neg_le_neg_iff]
  simp [aux_sym_6360, aux_sym_9748]

theorem aux_lem_10854 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : aux_sym_6360 (γ * γ') = aux_sym_6360 γ + aux_sym_6360 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rfl

theorem aux_sym_1385 : aux_sym_6360 (1 : Γ) = 0 := by
  simp only [aux_sym_6360, one_ne_zero, ↓reduceDIte]
  rfl

theorem aux_lem_10182 : aux_sym_9748 (1 : Γ) = 0 := by
  simp only [aux_sym_9748, one_ne_zero, ↓reduceDIte]
  rfl

theorem aux_iff_lem_1257 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : aux_sym_9748 γ = 0) (ho' : aux_sym_9748 γ' = 0) :
    γ ≤ γ' ↔ aux_sym_6360 γ ≤ aux_sym_6360 γ' := by
  rw [aux_sym_85 h h', ho, ho']
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem aux_eq_lem_8815 {v : Valuation F Γ} {x y : F} (h : v (x / y - 1) < 1) : v x = v y := by
  have h1 : v (x / y) = 1 := by
    have := Valuation.map_add_eq_of_lt_right v (x := x / y - 1) (y := 1) (by simpa using h)
    simpa using this
  have hy : v y ≠ 0 := by
    intro hy
    rw [Valuation.zero_iff] at hy
    simp [hy] at h1
  rw [map_div₀] at h1
  exact (div_eq_one_iff_eq hy).1 h1

theorem aux_lem_168 {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h : r₁ < r₂) (h1 : r₂ ≤ 1) :
    ∃ x : K, r₁ < ‖x‖ ∧ ‖x‖ < r₂ := by
  obtain ⟨π, aux_sym_5293, h_step_13317⟩ := NormedField.exists_norm_lt_one K
  have hr₂ : 0 < r₂ := h0.trans h
  have aux_sym_2439 : 0 ≤ r₁ / r₂ := (div_pos h0 hr₂).le
  have hq : r₁ / r₂ < 1 := (div_lt_one hr₂).2 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one aux_sym_5293 hq
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq π n.succ_pos
  have h_step_16070 : ‖y‖ ^ (n + 1) = ‖π‖ := by rw [← norm_pow, hy]
  have hs1 : ‖y‖ < 1 := by
    by_contra hc
    push_neg at hc
    have := one_le_pow₀ (n := n + 1) hc
    linarith
  have hsq : r₁ / r₂ < ‖y‖ := by
    by_contra hc
    push_neg at hc
    have h2 := pow_le_pow_left₀ (norm_nonneg y) hc (n + 1)
    have h3 : (r₁ / r₂) ^ (n + 1) ≤ (r₁ / r₂) ^ n := pow_le_pow_of_le_one aux_sym_2439 hq.le (Nat.le_succ n)
    linarith
  have hs0 : 0 < ‖y‖ := aux_sym_2439.trans_lt hsq
  have ex : ∃ k : ℕ, ‖y‖ ^ k < r₂ := exists_pow_lt_of_lt_one hr₂ hs1
  refine ⟨y ^ Nat.find ex, ?_, by rw [norm_pow]; exact Nat.find_spec ex⟩
  have hk : Nat.find ex ≠ 0 := by
    intro hk
    have := Nat.find_spec ex
    rw [hk, pow_zero] at this
    linarith
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have aux_sym_2099 : r₂ ≤ ‖y‖ ^ k := by
    have := Nat.find_min ex (m := k) (by omega)
    push_neg at this
    exact this
  rw [norm_pow, hk', pow_succ]
  have : r₁ / r₂ * r₂ = r₁ := div_mul_cancel₀ _ hr₂.ne'
  nlinarith

theorem aux_sym_3679 {c a ρ : K} {o : Bool} (h : AuxNs188 c a ρ o) {m : ℝ} (hm : 0 < m) :
    ∃ σ, aux_sym_7570 c a σ ∧ (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) ∧
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < m := by
  obtain ⟨aux_sym_7472, hρ, ho⟩ := h
  have h_step_22640 : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  cases o
  · simp only [Bool.false_eq_true, ite_false] at ho ⊢
    set r₁ := max (‖ρ‖ * Real.exp (-m)) (if ‖c‖ < ‖ρ‖ then ‖c‖ else 0) with hr₁
    have h1 : 0 < r₁ := lt_max_of_lt_left (mul_pos h_step_22640 (Real.exp_pos _))
    have he : Real.exp (-m) < 1 := by
      have := Real.exp_lt_exp.2 (show -m < 0 by linarith)
      simpa using this
    have h2 : r₁ < ‖ρ‖ := by
      refine max_lt (by nlinarith) ?_
      split_ifs with hc
      · exact hc
      · exact h_step_22640
    obtain ⟨σ, hs1, aux_sym_4074⟩ := aux_lem_168 (p := p) h1 h2 ho.1
    have h_step_41279 : 0 < ‖σ‖ := h1.trans hs1
    refine ⟨σ, ⟨aux_sym_7472, norm_pos_iff.1 h_step_41279, aux_sym_4074.trans_le ho.1, ?_⟩, aux_sym_4074, ?_⟩
    · by_cases hc : ‖c‖ < ‖ρ‖
      · have : ‖c‖ ≤ r₁ := by
          rw [hr₁, ite_eq_left_iff.mpr (fun h' => absurd hc h')]
          exact le_max_right _ _
        exact lt_max_of_lt_right (this.trans_lt hs1)
      · have : ‖c‖ < ‖a‖ := by
          rcases lt_max_iff.1 ho.2 with h | h
          · exact h
          · exact absurd h hc
        exact lt_max_of_lt_left this
    · have hl : Real.log ‖σ‖ < Real.log ‖ρ‖ := Real.log_lt_log h_step_41279 aux_sym_4074
      have aux_sym_7560 : Real.log (‖ρ‖ * Real.exp (-m)) < Real.log ‖σ‖ :=
        Real.log_lt_log (mul_pos h_step_22640 (Real.exp_pos _)) ((le_max_left _ _).trans_lt hs1)
      rw [Real.log_mul h_step_22640.ne' (Real.exp_pos _).ne', Real.log_exp] at aux_sym_7560
      rw [abs_sub_lt_iff]
      constructor <;> linarith
  · simp only [ite_true] at ho ⊢
    have he : 1 < Real.exp m := by
      have := Real.exp_lt_exp.2 hm
      simpa using this
    have h2 : ‖ρ‖ < min 1 (‖ρ‖ * Real.exp m) := lt_min ho.1 (by nlinarith)
    obtain ⟨σ, hs1, aux_sym_4074⟩ := aux_lem_168 (p := p) h_step_22640 h2 (min_le_left _ _)
    have h_step_41279 : 0 < ‖σ‖ := h_step_22640.trans hs1
    refine ⟨σ, ⟨aux_sym_7472, norm_pos_iff.1 h_step_41279, aux_sym_4074.trans_le (min_le_left _ _), ?_⟩, hs1, ?_⟩
    · rcases aux_sym_7472 with ⟨-, hc0 | hca⟩ | rfl
      · rw [hc0, norm_zero]
        exact lt_max_of_lt_right h_step_41279
      · exact lt_max_of_lt_left hca
      · have := ho.2
        rw [norm_zero, max_eq_right (norm_nonneg _)] at this ⊢
        exact this.trans_lt hs1
    · have hl : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log h_step_22640 hs1
      have aux_sym_7560 : Real.log ‖σ‖ < Real.log (‖ρ‖ * Real.exp m) :=
        Real.log_lt_log h_step_41279 (aux_sym_4074.trans_le (min_le_right _ _))
      rw [Real.log_mul h_step_22640.ne' (Real.exp_pos _).ne', Real.log_exp] at aux_sym_7560
      rw [abs_sub_lt_iff]
      constructor <;> linarith

end AuxNs6273

namespace AuxNs6273

theorem AuxNs336 {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : AuxNs188 (A.c j) a ρ o)
    (hw : AuxNs421 A j a ρ o w) {g : F} (hg : g ≠ 0) {α β δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ σ, aux_sym_7570 (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → aux_sym_6360 ((A.H j).v a σ g) = α + β * Real.log ‖σ‖) :
    (aux_sym_9748 (w g) : ℝ) = if o then -β else β := by
  obtain ⟨ε, hε, hs⟩ := hw g hg
  obtain ⟨σ₁, ha₁, hs₁, hl₁⟩ := aux_sym_3679 (p := p) h (lt_min hε hδ)
  have hp₁ : 0 < ‖σ₁‖ := norm_pos_iff.2 ha₁.2.1
  have hρ : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have aux_sym_8036 : Real.log ‖σ₁‖ ≠ Real.log ‖ρ‖ := by
    intro he
    have := Real.log_injOn_pos (Set.mem_Ioi.2 hp₁) (Set.mem_Ioi.2 hρ) he
    cases o
    · simp only [Bool.false_eq_true, ite_false] at hs₁
      linarith
    · simp only [ite_true] at hs₁
      linarith
  have ht₁ : 0 < |Real.log ‖σ₁‖ - Real.log ‖ρ‖| := abs_pos.2 (sub_ne_zero.2 aux_sym_8036)
  obtain ⟨σ₂, ha₂, hs₂, hl₂⟩ := aux_sym_3679 (p := p) h ht₁
  have hp₂ : 0 < ‖σ₂‖ := norm_pos_iff.2 ha₂.2.1
  have e₁ := hs σ₁ ha₁ hs₁ (hl₁.trans_le (min_le_left _ _))
  have f₁ := hf σ₁ ha₁ hs₁ (hl₁.trans_le (min_le_right _ _))
  have e₂ := hs σ₂ ha₂ hs₂ (hl₂.trans (hl₁.trans_le (min_le_left _ _)))
  have f₂ := hf σ₂ ha₂ hs₂ (hl₂.trans (hl₁.trans_le (min_le_right _ _)))
  cases o
  · simp only [Bool.false_eq_true, ite_false] at hs₁ hs₂ ⊢
    have l₁ : Real.log ‖σ₁‖ < Real.log ‖ρ‖ := Real.log_lt_log hp₁ hs₁
    have l₂ : Real.log ‖σ₂‖ < Real.log ‖ρ‖ := Real.log_lt_log hp₂ hs₂
    rw [abs_of_neg (sub_neg.2 l₁)] at e₁ hl₂
    rw [abs_of_neg (sub_neg.2 l₂)] at e₂ hl₂
    have key : (β - aux_sym_9748 (w g)) * (Real.log ‖σ₁‖ - Real.log ‖σ₂‖) = 0 := by
      linear_combination f₁.symm.trans e₁ - f₂.symm.trans e₂
    rcases mul_eq_zero.1 key with k | k
    · linarith
    · linarith
  · simp only [ite_true] at hs₁ hs₂ ⊢
    have l₁ : Real.log ‖ρ‖ < Real.log ‖σ₁‖ := Real.log_lt_log hρ hs₁
    have l₂ : Real.log ‖ρ‖ < Real.log ‖σ₂‖ := Real.log_lt_log hρ hs₂
    rw [abs_of_pos (sub_pos.2 l₁)] at e₁ hl₂
    rw [abs_of_pos (sub_pos.2 l₂)] at e₂ hl₂
    have key : (β + aux_sym_9748 (w g)) * (Real.log ‖σ₁‖ - Real.log ‖σ₂‖) = 0 := by
      linear_combination f₁.symm.trans e₁ - f₂.symm.trans e₂
    rcases mul_eq_zero.1 key with k | k
    · linarith
    · linarith

theorem mono {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : AuxNs188 (A.c j) a ρ o)
    (hw : AuxNs421 A j a ρ o w) (g g' : F)
    (hle : ∀ σ, aux_sym_7570 (A.c j) a σ → (A.H j).v a σ g ≤ (A.H j).v a σ g') : w g ≤ w g' := by
  by_cases hg : g = 0
  · simp [hg]
  have hg0 : ∀ σ, (A.H j).v a σ g ≠ 0 := fun σ => (Valuation.ne_zero_iff _).2 hg
  by_cases hg' : g' = 0
  · obtain ⟨σ, ha, -, -⟩ := aux_sym_3679 (p := p) h one_pos
    have := hle σ ha
    rw [hg', map_zero, le_zero_iff] at this
    exact absurd this (hg0 σ)
  have h_step_12876 : ∀ σ, (A.H j).v a σ g' ≠ 0 := fun σ => (Valuation.ne_zero_iff _).2 hg'
  obtain ⟨ε, hε, hs⟩ := hw g hg
  obtain ⟨ε', hε', hs'⟩ := hw g' hg'
  have key : ∀ m, 0 < m → ∃ t : ℝ, 0 < t ∧ t < m ∧
      aux_sym_6360 (w g) - aux_sym_9748 (w g) * t ≤ aux_sym_6360 (w g') - aux_sym_9748 (w g') * t := by
    intro m hm
    obtain ⟨σ, ha, aux_sym_4289, hl⟩ := aux_sym_3679 (p := p) h (lt_min hm (lt_min hε hε'))
    refine ⟨|Real.log ‖σ‖ - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 ?_),
      hl.trans_le (min_le_left _ _), ?_⟩
    · intro he
      have := Real.log_injOn_pos (Set.mem_Ioi.2 (norm_pos_iff.2 ha.2.1))
        (Set.mem_Ioi.2 (norm_pos_iff.2 h.2.1)) he
      cases o
      · simp only [Bool.false_eq_true, ite_false] at aux_sym_4289
        linarith
      · simp only [ite_true] at aux_sym_4289
        linarith
    · have hl' := hl.trans_le (min_le_right _ _)
      rw [← hs σ ha aux_sym_4289 (hl'.trans_le (min_le_left _ _)),
        ← hs' σ ha aux_sym_4289 (hl'.trans_le (min_le_right _ _)),
        ← aux_iff_lem_1257 (hg0 σ) (h_step_12876 σ) ((A.H j).real _ _ _) ((A.H j).real _ _ _)]
      exact hle σ ha
  rw [aux_sym_85 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hg')]
  by_contra hn
  push_neg at hn
  obtain ⟨h1, h2⟩ := hn
  rcases h1.lt_or_eq with h1 | h1
  · set x : ℝ := (aux_sym_9748 (w g) : ℝ) - aux_sym_9748 (w g')
    set d := aux_sym_6360 (w g) - aux_sym_6360 (w g')
    have hd : 0 < d := sub_pos.2 h1
    obtain ⟨t, ht, htm, hk⟩ := key (d / (|x| + 1)) (div_pos hd (by positivity))
    rw [lt_div_iff₀ (by positivity)] at htm
    have : x * t ≤ |x| * t := mul_le_mul_of_nonneg_right (le_abs_self x) ht.le
    nlinarith
  · have h3 := h2 h1.symm
    obtain ⟨t, ht, -, hk⟩ := key 1 one_pos
    have h4 : ((aux_sym_9748 (w g) : ℤ) : ℝ) < aux_sym_9748 (w g') := by exact_mod_cast h3
    rw [h1] at hk
    nlinarith

theorem aux_eq_lem_7719 {a σ : K} (hσ : aux_sym_7570 (A.c j) a σ) :
    (A.H j).v a σ (A.z j - ι a) = (A.H j).v a σ (ι σ) := by
  have := (A.H j).aux_sym_3533 a σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
    Polynomial.coeff_X_one, map_one] at this
  have hs : (A.H j).v a σ (ι σ) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact hσ.2.1
  rw [map_div₀] at this
  exact (div_eq_one_iff_eq hs).1 this

theorem norm_log_eq_lem_7 (a σ t : K) : aux_sym_6360 ((A.H j).v a σ (ι t)) = Real.log ‖t‖ := (A.H j).norm a σ t

end AuxNs6273

namespace AuxNs6273

theorem norm_log_eq_lem_4 {a σ : K} (hσ : aux_sym_7570 (A.c j) a σ) :
    aux_sym_6360 ((A.H j).v a σ (A.z j)) = Real.log (max ‖a‖ ‖σ‖) := by
  by_cases ha : a = 0
  · subst ha
    have := aux_eq_lem_7719 A j hσ
    rw [map_zero, sub_zero] at this
    rw [this, norm_log_eq_lem_7, norm_zero, max_eq_right (norm_nonneg _)]
  have h_step_41279 : σ ≠ 0 := hσ.2.1
  have hsn : (A.H j).v a σ (ι σ) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact h_step_41279
  set b := a / σ with hb
  have aux_sym_989 : b ≠ 0 := div_ne_zero ha h_step_41279
  have hg := (A.H j).aux_sym_3533 a σ hσ (Polynomial.X + Polynomial.C b)
  have e1 : Polynomial.aeval ((A.z j - ι a) / ι σ) (Polynomial.X + Polynomial.C b) =
      A.z j / ι σ := by
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, hb, map_div₀]
    rw [← add_div, sub_add_cancel]
  have hcf : ∀ n, (Polynomial.X + Polynomial.C b).coeff n =
      (if n = 1 then 1 else 0) + (if n = 0 then b else 0) := by
    intro n
    simp [Polynomial.coeff_X, Polynomial.coeff_C, eq_comm]
  have hsup : (Polynomial.X + Polynomial.C b).support.sup
      (fun n => (A.H j).v a σ (ι ((Polynomial.X + Polynomial.C b).coeff n))) =
      max ((A.H j).v a σ (ι b)) 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro n _
      rw [hcf]
      rcases n with _ | _ | n
      · simp
      · simp
      · simp
    · apply max_le
      · have h0 : (0 : ℕ) ∈ (Polynomial.X + Polynomial.C b).support := by
          rw [Polynomial.mem_support_iff, hcf]
          simpa using aux_sym_989
        have := Finset.le_sup (f := fun n => (A.H j).v a σ
          (ι ((Polynomial.X + Polynomial.C b).coeff n))) h0
        simpa [hcf] using this
      · have h1 : (1 : ℕ) ∈ (Polynomial.X + Polynomial.C b).support := by
          rw [Polynomial.mem_support_iff, hcf]
          simp
        have := Finset.le_sup (f := fun n => (A.H j).v a σ
          (ι ((Polynomial.X + Polynomial.C b).coeff n))) h1
        simpa [hcf] using this
  rw [e1, hsup, map_div₀] at hg
  have aux_sym_9715 : (A.H j).v a σ (ι b) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact aux_sym_989
  have h_step_11501 : 0 < ‖σ‖ := norm_pos_iff.2 h_step_41279
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h_step_32032 : ‖b‖ = ‖a‖ / ‖σ‖ := by rw [hb, norm_div]
  rcases le_total ‖a‖ ‖σ‖ with hle | hle
  · have aux_sym_6589 : (A.H j).v a σ (ι b) ≤ 1 := by
      rw [aux_iff_lem_1257 aux_sym_9715 one_ne_zero ((A.H j).real _ _ _) aux_lem_10182, norm_log_eq_lem_7, aux_sym_1385]
      apply Real.log_nonpos (norm_nonneg _)
      rw [h_step_32032]
      exact div_le_one_of_le₀ hle h_step_11501.le
    rw [max_eq_right aux_sym_6589] at hg
    rw [(div_eq_one_iff_eq hsn).1 hg, norm_log_eq_lem_7, max_eq_right hle]
  · have aux_sym_6589 : 1 ≤ (A.H j).v a σ (ι b) := by
      rw [aux_iff_lem_1257 one_ne_zero aux_sym_9715 aux_lem_10182 ((A.H j).real _ _ _), norm_log_eq_lem_7, aux_sym_1385]
      apply Real.log_nonneg
      rw [h_step_32032]
      exact (one_le_div h_step_11501).2 hle
    rw [max_eq_left aux_sym_6589, hb, map_div₀, map_div₀] at hg
    rw [div_left_inj' hsn] at hg
    rw [hg, norm_log_eq_lem_7, max_eq_left hle]

end AuxNs6273

namespace AuxNs6273

theorem ne_zero_of_valuation_lem_7 {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : AuxNs188 (A.c j) a ρ o)
    (hw : AuxNs421 A j a ρ o w) :
    (aux_sym_9748 (w (D (A.z j))) = 0 ∨ aux_sym_9748 (w (D (A.z j))) = aux_sym_9748 (w (A.z j - ι a))) ∧
      (A.c j ≠ 0 → a = 0 → aux_sym_9748 (w (D (A.z j))) = aux_sym_9748 (w (A.z j - ι a))) := by
  obtain ⟨κ, hκ, hst⟩ := A.fld_2262 j
  have hρ : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hDz : D (A.z j) ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := aux_sym_3679 (p := p) h one_pos
    intro he
    have := hst a σ ha
    rw [he, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hL : ∀ σ, aux_sym_7570 (A.c j) a σ → aux_sym_6360 ((A.H j).v a σ (D (A.z j))) =
      Real.log ‖κ‖ + if A.c j = 0 then 0 else Real.log (max ‖a‖ ‖σ‖) := by
    intro σ ha
    have e := aux_eq_lem_8815 (hst a σ ha)
    have aux_sym_8036 : (A.H j).v a σ (ι κ * if A.c j = 0 then 1 else A.z j) ≠ 0 := by
      rw [← e, Valuation.ne_zero_iff]
      exact hDz
    rw [map_mul] at aux_sym_8036
    rw [e, map_mul, aux_lem_10854 (left_ne_zero_of_mul aux_sym_8036) (right_ne_zero_of_mul aux_sym_8036), norm_log_eq_lem_7]
    split_ifs
    · rw [map_one, aux_sym_1385]
    · rw [norm_log_eq_lem_4 A j ha]
  have h_step_18726 : A.z j - ι a ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := aux_sym_3679 (p := p) h one_pos
    intro he
    have := aux_eq_lem_7719 A j ha
    rw [he, map_zero] at this
    exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero ι).2 ha.2.1)) this.symm
  have h1 := AuxNs336 A j h hw h_step_18726 (α := 0) (β := 1) one_pos
    (fun σ ha _ _ => by rw [aux_eq_lem_7719 A j ha, norm_log_eq_lem_7]; ring)
  have one : ∀ δ, 0 < δ → (∀ σ, aux_sym_7570 (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → A.c j ≠ 0 ∧ ‖a‖ ≤ ‖σ‖) →
      aux_sym_9748 (w (D (A.z j))) = aux_sym_9748 (w (A.z j - ι a)) := by
    intro δ hδ hσ
    have h2 := AuxNs336 A j h hw hDz (α := Real.log ‖κ‖) (β := 1) hδ (fun σ ha hs hl => by
      obtain ⟨hc, hle⟩ := hσ σ ha hs hl
      rw [hL σ ha, max_eq_right hle]
      simp [hc])
    rw [← h1] at h2
    exact_mod_cast h2
  have zero : ∀ δ, 0 < δ → (∀ σ, aux_sym_7570 (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → A.c j = 0 ∨ ‖σ‖ ≤ ‖a‖) →
      aux_sym_9748 (w (D (A.z j))) = 0 := by
    intro δ hδ hσ
    have h2 := AuxNs336 A j h hw hDz (α := Real.log ‖κ‖ + if A.c j = 0 then 0 else Real.log ‖a‖)
      (β := 0) hδ (fun σ ha hs hl => by
        rw [hL σ ha]
        rcases hσ σ ha hs hl with hc | hle
        · simp [hc]
        · split_ifs
          · ring
          · rw [max_eq_left hle]
            ring)
    have : (aux_sym_9748 (w (D (A.z j))) : ℝ) = 0 := by
      rw [h2]
      split_ifs <;> simp
    exact_mod_cast this
  by_cases hc : A.c j = 0
  · exact ⟨Or.inl (zero 1 one_pos fun _ _ _ _ => Or.inl hc), fun h' => absurd hc h'⟩
  by_cases ha0 : a = 0
  · have e := one 1 one_pos fun σ _ _ _ => ⟨hc, by rw [ha0, norm_zero]; exact norm_nonneg _⟩
    exact ⟨Or.inr e, fun _ _ => e⟩
  refine ⟨?_, fun _ h' => absurd h' ha0⟩
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha0
  rcases lt_trichotomy ‖a‖ ‖ρ‖ with hlt | heq | hgt
  · have aux_sym_5417 : Real.log ‖a‖ < Real.log ‖ρ‖ := Real.log_lt_log hap hlt
    refine Or.inr (one _ (sub_pos.2 aux_sym_5417) fun σ ha _ hl => ⟨hc, ?_⟩)
    have h_step_11501 : 0 < ‖σ‖ := norm_pos_iff.2 ha.2.1
    rw [abs_sub_lt_iff] at hl
    exact ((Real.log_lt_log_iff hap h_step_11501).1 (by linarith)).le
  · cases o
    · refine Or.inl (zero 1 one_pos fun σ _ hs _ => Or.inr ?_)
      simp only [Bool.false_eq_true, ite_false] at hs
      rw [heq]
      exact hs.le
    · refine Or.inr (one 1 one_pos fun σ _ hs _ => ⟨hc, ?_⟩)
      simp only [ite_true] at hs
      rw [heq]
      exact hs.le
  · have aux_sym_5417 : Real.log ‖ρ‖ < Real.log ‖a‖ := Real.log_lt_log hρ hgt
    refine Or.inl (zero _ (sub_pos.2 aux_sym_5417) fun σ ha _ hl => Or.inr ?_)
    have h_step_11501 : 0 < ‖σ‖ := norm_pos_iff.2 ha.2.1
    rw [abs_sub_lt_iff] at hl
    exact ((Real.log_lt_log_iff h_step_11501 hap).1 (by linarith)).le

end AuxNs6273

theorem AuxNs6273 {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : AuxNs188 (A.c j) a ρ o) (hw : AuxNs421 A j a ρ o w) :
    A.AuxNs465 (j, a) w ∧ A.drop (j, a) w ≤ 1 ∧ (A.c j ≠ 0 → a = 0 → A.drop (j, a) w ≤ 0) ∧
      (o = true → A.drop (j, a) w ≤ 0) := by
  have h_step_18726 : A.z j - ι a ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := AuxNs6273.aux_sym_3679 (p := p) h one_pos
    intro he
    have := AuxNs6273.aux_eq_lem_7719 A j ha
    rw [he, map_zero] at this
    exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero ι).2 ha.2.1)) this.symm
  have h1 := AuxNs6273.AuxNs336 A j h hw h_step_18726 (α := 0) (β := 1) one_pos
    (fun σ ha _ _ => by rw [AuxNs6273.aux_eq_lem_7719 A j ha, AuxNs6273.norm_log_eq_lem_7]; ring)
  have hn1 : aux_sym_9748 (w (A.z j - ι a)) = if o then -1 else 1 := by
    cases o
    · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
      exact_mod_cast h1
    · simp only [ite_true] at h1 ⊢
      exact_mod_cast h1
  obtain ⟨h2, h3⟩ := AuxNs6273.ne_zero_of_valuation_lem_7 A j h hw
  have hd : A.drop (j, a) w = aux_sym_9748 (w (A.z j - ι a)) - aux_sym_9748 (w (D (A.z j))) := rfl
  refine ⟨⟨h.1, ?_, fun g g' hle => AuxNs6273.mono A j h hw g g' hle⟩, ?_, ?_, ?_⟩
  · show Odd (aux_sym_9748 (w (A.z j - ι a)))
    rw [hn1]
    cases o <;> decide
  · rw [hd]
    rcases h2 with e | e <;> rw [e] <;> cases o <;> simp [hn1]
  · intro hc ha
    rw [hd, h3 hc ha]
    simp
  · intro ho
    subst ho
    rw [hd]
    rcases h2 with e | e <;> rw [e] <;> simp [hn1]

theorem of_valuation_lem_19 {b : Bool} {w : Valuation F Γ} (hw : (A.H j).Germ b w) :
    AuxNs421 A j 0 (if b then 1 else A.c j) (!b) w := by
  obtain ⟨hc, hw⟩ := hw
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hw g hg
  have hm0 : (0 : ℝ) < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm1 : max r (1 / 2) < (1 : ℝ) := max_lt hr1 (by norm_num)
  have hlm : Real.log (max r (1 / 2)) < 0 := Real.log_neg hm0 hm1
  refine ⟨-Real.log (max r (1 / 2)), by linarith, ?_⟩
  intro σ hσ h_step_51285 hε
  have h_step_41279 : (0 : ℝ) < ‖σ‖ := norm_pos_iff.mpr hσ.2.1
  cases b with
  | true =>
    simp only [Bool.not_true, ite_true, norm_one, Real.log_one, sub_zero] at h_step_51285 hε ⊢
    simp only [Bool.false_eq_true, ite_false] at h_step_51285
    have aux_sym_5417 : Real.log ‖σ‖ < 0 := Real.log_neg h_step_41279 h_step_51285
    rw [abs_of_neg aux_sym_5417] at hε ⊢
    have hgt : max r (1 / 2) < ‖σ‖ := (Real.log_lt_log_iff hm0 h_step_41279).mp (by linarith)
    have h := hr σ hσ (by simpa using lt_of_le_of_lt (le_max_left _ _) hgt)
    simp only [ite_true] at h
    rw [h]
    ring
  | false =>
    have hc' : A.c j ≠ 0 := hc rfl
    have hc0 : (0 : ℝ) < ‖A.c j‖ := norm_pos_iff.mpr hc'
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at h_step_51285 hε ⊢
    have aux_sym_5417 : Real.log ‖A.c j‖ < Real.log ‖σ‖ := Real.log_lt_log hc0 h_step_51285
    rw [abs_of_pos (by linarith)] at hε ⊢
    have aux_sym_2439 : (0 : ℝ) < ‖A.c j‖ / ‖σ‖ := div_pos hc0 h_step_41279
    have h_step_18431 : Real.log (‖A.c j‖ / ‖σ‖) = Real.log ‖A.c j‖ - Real.log ‖σ‖ :=
      Real.log_div hc0.ne' h_step_41279.ne'
    have hgt : max r (1 / 2) < ‖A.c j‖ / ‖σ‖ :=
      (Real.log_lt_log_iff hm0 aux_sym_2439).mp (by rw [h_step_18431]; linarith)
    have h := hr σ hσ (by
      simp only [Bool.false_eq_true, ite_false, norm_div]
      exact lt_of_le_of_lt (le_max_left _ _) hgt)
    simp only [Bool.false_eq_true, ite_false, norm_div] at h
    rw [h, h_step_18431]
    ring


namespace AuxNs6709
open Polynomial

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_ne_zero_lem_324 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem aux_eq_lem_14351 (x : ℝ) (k : ℤ) : aux_sym_6360 (mk x k) = x := by
  unfold aux_sym_6360; rw [dif_neg (aux_ne_zero_lem_324 x k)]; rfl

theorem aux_lem_11150 (x : ℝ) (k : ℤ) : aux_sym_9748 (mk x k) = -k := by
  unfold aux_sym_9748; rw [dif_neg (aux_ne_zero_lem_324 x k)]; rfl

theorem aux_eq_lem_8502 {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem aux_sym_10709 {γ : Γ} (h : γ ≠ 0) : γ = mk (aux_sym_6360 γ) (-aux_sym_9748 γ) := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_8502 h
  rw [aux_eq_lem_14351, aux_lem_11150, neg_neg]

theorem aux_lem_12245 {x y : ℝ} {k m : ℤ} : mk x k < mk y m ↔ x < y ∨ x = y ∧ k < m := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem aux_sym_1385 : aux_sym_6360 (1 : Γ) = 0 := aux_eq_lem_14351 0 0

theorem aux_lem_10854 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : aux_sym_6360 (γ * δ) = aux_sym_6360 γ + aux_sym_6360 δ := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_8502 hγ
  obtain ⟨y, m, rfl⟩ := aux_eq_lem_8502 hδ
  show aux_sym_6360 (mk (x + y) (k + m)) = _
  rw [aux_eq_lem_14351, aux_eq_lem_14351, aux_eq_lem_14351]

theorem eq_of_valuation_lem_60 {u : Valuation F Γ} (hu : aux_sym_9762 K u) {t : K} (ht : t ≠ 0) : u (ι t) = 1 := by
  have h0 : u (ι t) ≠ 0 := (Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero (algebraMap K F)).2 ht)
  rw [aux_sym_10709 h0, hu.1, hu.2, neg_zero]; rfl

theorem aux_lem_24280 {u : Valuation F Γ} (hu : aux_sym_9762 K u) {x : F} (hx : aux_sym_9748 (u x) = 1) :
    u x ≠ 0 ∧ u x < 1 := by
  have h0 : u x ≠ 0 := by
    intro h; rw [h] at hx; simp [aux_sym_9748] at hx
  refine ⟨h0, ?_⟩
  rw [aux_sym_10709 h0, hu.1, hx]
  show mk 0 (-1) < mk 0 0
  rw [aux_lem_12245]; right; exact ⟨rfl, by norm_num⟩

theorem eq_of_valuation_lem_202 {u : Valuation F Γ} (hu : aux_sym_9762 K u) {z : F} {a r : K}
    (ha : aux_sym_9748 (u (z - ι a)) = 1) (hr : r ≠ a) : u (z - ι r) = 1 := by
  have h1 := (aux_lem_24280 hu ha).2
  have h2 : u (ι (a - r)) = 1 := eq_of_valuation_lem_60 hu (sub_ne_zero.2 (Ne.symm hr))
  have e : z - ι r = (z - ι a) + ι (a - r) := by rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_right u (by rw [h2]; exact h1), h2]

theorem prod_eq_of_valuation_multiset_lem {u : Valuation F Γ} (hu : aux_sym_9762 K u) {z : F} {a : K}
    (ha : aux_sym_9748 (u (z - ι a)) = 1) (s : Multiset K) :
    u ((s.map fun r => z - ι r).prod) = u (z - ι a) ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, Multiset.count_cons]
    by_cases h : r = a
    · subst h; simp [pow_succ, mul_comm]
    · rw [eq_of_valuation_lem_202 hu ha h, if_neg (Ne.symm h), one_mul, add_zero]

theorem aeval_prod_eq_of_poly_lem_3 (z : F) (P : K[X]) :
    aeval z P = ι P.leadingCoeff * (P.roots.map fun r => z - ι r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro r _
  simp

theorem aeval_ne_zero_of_derivation_poly_lem {D' : Derivation K F F} {z : F} {c : K} (H : AuxStruct28 D' z c) {g : F} {P Q : K[X]}
    {a t : K} (ha : AuxStruct101 c a) (ht : ‖t‖ < 1)
    (hu : H.u a (g * aeval z Q / aeval z P - 1 - ι t) < 1) :
    aeval z P ≠ 0 ∧ aeval z Q ≠ 0 ∧ (H.u a g ≤ 1 → Q.roots.count a ≤ P.roots.count a) := by
  obtain ⟨aux_sym_7039, aux_sym_1338⟩ := H.place a ha
  have h1t : 1 + t ≠ 0 := by
    intro h0
    have : t = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at ht; exact lt_irrefl _ ht
  have hc1 := eq_of_valuation_lem_60 aux_sym_7039 h1t
  have he : H.u a (g * aeval z Q / aeval z P) = 1 := by
    rw [← hc1]; apply Valuation.map_eq_of_sub_lt
    rw [hc1, map_add, map_one, ← sub_sub]; exact hu
  have aux_sym_8036 : g * aeval z Q / aeval z P ≠ 0 := by
    intro h0; rw [h0, map_zero] at he; exact zero_ne_one he
  have hP : aeval z P ≠ 0 := by intro h0; apply aux_sym_8036; rw [h0, div_zero]
  have hQ : aeval z Q ≠ 0 := by intro h0; apply aux_sym_8036; rw [h0, mul_zero, zero_div]
  refine ⟨hP, hQ, fun hg => ?_⟩
  have hP0 : P ≠ 0 := by rintro rfl; exact hP (map_zero _)
  have h_step_17208 : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  obtain ⟨h0, hlt⟩ := aux_lem_24280 aux_sym_7039 aux_sym_1338
  have aux_sym_2418 : H.u a (aeval z P) = H.u a (z - ι a) ^ P.roots.count a := by
    rw [aeval_prod_eq_of_poly_lem_3, map_mul, eq_of_valuation_lem_60 aux_sym_7039 (leadingCoeff_ne_zero.2 hP0), one_mul,
      prod_eq_of_valuation_multiset_lem aux_sym_7039 aux_sym_1338]
  have aux_sym_1855 : H.u a (aeval z Q) = H.u a (z - ι a) ^ Q.roots.count a := by
    rw [aeval_prod_eq_of_poly_lem_3, map_mul, eq_of_valuation_lem_60 aux_sym_7039 (leadingCoeff_ne_zero.2 h_step_17208), one_mul,
      prod_eq_of_valuation_multiset_lem aux_sym_7039 aux_sym_1338]
  have key : H.u a g * H.u a (z - ι a) ^ Q.roots.count a =
      H.u a (z - ι a) ^ P.roots.count a := by
    rw [← aux_sym_2418, ← aux_sym_1855, ← map_mul]
    have : g * aeval z Q = (g * aeval z Q / aeval z P) * aeval z P := by field_simp
    rw [this, map_mul, he, one_mul]
  have : H.u a (z - ι a) ^ P.roots.count a ≤ H.u a (z - ι a) ^ Q.roots.count a := by
    rw [← key]; exact mul_le_of_le_one_left zero_le' hg
  exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) hlt).1 this

theorem lt_of_derivation_norm_lem {D' : Derivation K F F} {z : F} {c : K} (H : AuxStruct28 D' z c) (a σ : K) {x y : K}
    (h : ‖x‖ < ‖y‖) : H.v a σ (ι x) < H.v a σ (ι y) := by
  have hy : y ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg x))
  have hy' : H.v a σ (ι y) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hy)
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]; exact zero_lt_iff.2 hy'
  have hx' : H.v a σ (ι x) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx)
  rw [aux_sym_10709 hx', aux_sym_10709 hy', H.norm, H.norm, H.real, H.real, aux_lem_12245]
  left; exact Real.log_lt_log (norm_pos_iff.2 hx) h

theorem eq_of_derivation_lem_569 {D' : Derivation K F F} {z : F} {c : K} (H : AuxStruct28 D' z c) {a σ : K}
    (h : aux_sym_7570 c a σ) : H.v a σ (z - ι a) = H.v a σ (ι σ) := by
  have hσ : ι σ ≠ 0 := (_root_.map_ne_zero _).2 h.2.1
  have e : aeval ((z - ι a) / ι σ) (C σ * X) = z - ι a := by
    rw [map_mul, aeval_C, aeval_X]; field_simp
  rw [← e, H.aux_sym_3533 a σ h, support_C_mul_X h.2.1, Finset.sup_singleton]
  simp

theorem norm_log_ne_zero_of_derivation_lem_2 {D' : Derivation K F F} {z : F} {c : K} (H : AuxStruct28 D' z c) {b σ : K}
    (h : aux_sym_7570 c b σ) (r : K) (hr : ‖r - b‖ < ‖σ‖ ∨ ‖σ‖ < ‖r - b‖) :
    H.v b σ (z - ι r) ≠ 0 ∧
      aux_sym_6360 (H.v b σ (z - ι r)) = if ‖r - b‖ < ‖σ‖ then Real.log ‖σ‖ else Real.log ‖r - b‖ := by
  have e : z - ι r = (z - ι b) + ι (b - r) := by rw [map_sub]; ring
  rcases hr with hr | hr
  · have hlt : H.v b σ (ι (b - r)) < H.v b σ (z - ι b) := by
      rw [eq_of_derivation_lem_569 H h]; apply lt_of_derivation_norm_lem; rwa [norm_sub_rev]
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, eq_of_derivation_lem_569 H h, if_pos hr, H.norm]
    exact ⟨(Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 h.2.1), rfl⟩
  · have hlt : H.v b σ (z - ι b) < H.v b σ (ι (b - r)) := by
      rw [eq_of_derivation_lem_569 H h]; apply lt_of_derivation_norm_lem; rwa [norm_sub_rev]
    rw [e, Valuation.map_add_eq_of_lt_right _ hlt, if_neg (not_lt.2 hr.le), H.norm,
      norm_sub_rev]
    have hn : ‖r - b‖ ≠ 0 := (lt_of_le_of_lt (norm_nonneg _) hr).ne'
    refine ⟨(Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ?_), rfl⟩
    rw [← norm_ne_zero_iff, norm_sub_rev]; exact hn

theorem prod_lem_108 {D' : Derivation K F F} {z : F} {c : K} (H : AuxStruct28 D' z c) {b σ ρ : K}
    (h : aux_sym_7570 c b σ) (h_step_18050 : ‖σ‖ < ‖ρ‖) (s : Multiset K)
    (hs : ∀ r ∈ s, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) :
    H.v b σ ((s.map fun r => z - ι r).prod) ≠ 0 ∧
      aux_sym_6360 (H.v b σ ((s.map fun r => z - ι r).prod)) =
        (s.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
          ((s.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) * Real.log ‖σ‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [aux_sym_1385]
  | cons r s ih =>
    have ih := ih (fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr'))
    have hr := hs r (Multiset.mem_cons_self r s)
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
    by_cases aux_sym_7472 : ‖r - b‖ < ‖ρ‖
    · obtain ⟨h1, h2⟩ := norm_log_ne_zero_of_derivation_lem_2 H h r (Or.inl (hr aux_sym_7472))
      refine ⟨mul_ne_zero h1 ih.1, ?_⟩
      rw [aux_lem_10854 h1 ih.1, h2, ih.2, if_pos (hr aux_sym_7472), Multiset.map_cons, Multiset.sum_cons,
        if_pos aux_sym_7472, Multiset.filter_cons_of_pos (p := fun r => ‖r - b‖ < ‖ρ‖) _ aux_sym_7472,
        Multiset.card_cons]
      push_cast; ring
    · have hout : ‖σ‖ < ‖r - b‖ := lt_of_lt_of_le h_step_18050 (not_lt.1 aux_sym_7472)
      obtain ⟨h1, h2⟩ := norm_log_ne_zero_of_derivation_lem_2 H h r (Or.inr hout)
      refine ⟨mul_ne_zero h1 ih.1, ?_⟩
      rw [aux_lem_10854 h1 ih.1, h2, ih.2, if_neg (not_lt.2 hout.le), Multiset.map_cons,
        Multiset.sum_cons, if_neg aux_sym_7472,
        Multiset.filter_cons_of_neg (p := fun r => ‖r - b‖ < ‖ρ‖) _ aux_sym_7472]
      ring

theorem norm_log_lt_of_derivation_lem {D' : Derivation K F F} {z : F} {c : K} (H : AuxStruct28 D' z c) {g : F} {P Q : K[X]}
    {b σ ρ : K} (h : aux_sym_7570 c b σ) (h_step_18050 : ‖σ‖ < ‖ρ‖) (aux_sym_6713 : g ≠ 0) (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0) (aux_sym_6589 : H.v b σ (g * aeval z Q / aeval z P - 1) < 1)
    (hs : ∀ r ∈ P.roots + Q.roots, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) :
    aux_sym_6360 (H.v b σ g) = Real.log ‖P.leadingCoeff‖ - Real.log ‖Q.leadingCoeff‖ +
      (P.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum -
      (Q.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
      (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
        ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ)) * Real.log ‖σ‖ := by
  have he : H.v b σ (g * aeval z Q / aeval z P) = 1 := by
    rw [← map_one (H.v b σ)]; apply Valuation.map_eq_of_sub_lt; rw [map_one]; exact aux_sym_6589
  have key : H.v b σ g * H.v b σ (aeval z Q) = H.v b σ (aeval z P) := by
    rw [← map_mul]
    have : g * aeval z Q = (g * aeval z Q / aeval z P) * aeval z P := by field_simp
    rw [this, map_mul, he, one_mul]
  have size : ∀ R : K[X], aeval z R ≠ 0 → (∀ r ∈ R.roots, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) →
      aux_sym_6360 (H.v b σ (aeval z R)) = Real.log ‖R.leadingCoeff‖ +
        (R.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
        ((R.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) * Real.log ‖σ‖ := by
    intro R hR hs'
    have h_step_12408 : R ≠ 0 := by rintro rfl; exact hR (map_zero _)
    obtain ⟨h1, h2⟩ := prod_lem_108 H h h_step_18050 R.roots hs'
    have hl : H.v b σ (ι R.leadingCoeff) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 h_step_12408))
    rw [aeval_prod_eq_of_poly_lem_3, map_mul, aux_lem_10854 hl h1, H.norm, h2]; ring
  have hg0 : H.v b σ g ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_6713
  have h_step_40344 : H.v b σ (aeval z Q) ≠ 0 := (Valuation.ne_zero_iff _).2 hQ
  have e := congrArg aux_sym_6360 key
  rw [aux_lem_10854 hg0 h_step_40344, size P hP (fun r hr => hs r (Multiset.mem_add.2 (Or.inl hr))),
    size Q hQ (fun r hr => hs r (Multiset.mem_add.2 (Or.inr hr)))] at e
  linear_combination e

theorem bound (s : Multiset K) (b : K) {X : ℝ} (hX : 0 < X) :
    ∃ R : ℝ, 0 ≤ R ∧ R < X ∧ ∀ r ∈ s, ‖r - b‖ < X → ‖r - b‖ ≤ R := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, hX, by simp⟩
  | cons r s ih =>
    obtain ⟨R, h0, h1, h2⟩ := ih
    by_cases hr : ‖r - b‖ < X
    · refine ⟨max R ‖r - b‖, le_max_of_le_left h0, max_lt h1 hr, fun r' hr' hx => ?_⟩
      rcases Multiset.mem_cons.1 hr' with rfl | hr'
      · exact le_max_right _ _
      · exact le_max_of_le_left (h2 r' hr' hx)
    · refine ⟨R, h0, h1, fun r' hr' hx => ?_⟩
      rcases Multiset.mem_cons.1 hr' with rfl | hr'
      · exact absurd hx hr
      · exact h2 r' hr' hx

theorem aux_lem_168 {ρ : K} {R : ℝ} (h0 : 0 ≤ R) (h : R < ‖ρ‖) : ∃ σ : K, R < ‖σ‖ ∧ ‖σ‖ < ‖ρ‖ := by
  have hρ : 0 < ‖ρ‖ := lt_of_le_of_lt h0 h
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
  have ht : R / ‖ρ‖ < 1 := (div_lt_one hρ).2 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 ht
  have aux_sym_1930 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | aux_sym_1930
    · rw [pow_zero] at hn; linarith
    · exact aux_sym_1930
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x aux_sym_1930
  have hna : ‖a‖ ^ n = ‖x‖ := by rw [← norm_pow, ha]
  have aux_sym_4153 : ‖a‖ < 1 := by
    by_contra hc; replace hc := not_lt.1 hc
    have := one_le_pow₀ (n := n) hc
    linarith
  have aux_sym_2090 : R / ‖ρ‖ < ‖a‖ := by
    by_contra hc; replace hc := not_lt.1 hc
    have := pow_le_pow_left₀ (norm_nonneg a) hc n
    linarith
  refine ⟨ρ * a, ?_, ?_⟩
  · rw [norm_mul, mul_comm]; exact (div_lt_iff₀ hρ).1 aux_sym_2090
  · rw [norm_mul]
    calc ‖ρ‖ * ‖a‖ < ‖ρ‖ * 1 := by gcongr
      _ = ‖ρ‖ := mul_one _

end AuxNs6709


theorem AuxNs6709 {b ρ : K} {w : Valuation F Γ} (base : Set F) (h : AuxNs188 (A.c j) b ρ false) (hw : AuxNs421 A j b ρ false w)
    (hz : ∀ a, ‖a - b‖ < ‖ρ‖ → AuxStruct101 (A.c j) a ∧ ∀ g ∈ base, aux_sym_9748 ((A.H j).u a g) = 0) : A.auxDef_9895 base (j, b) w := by
  have h_step_22640 : ρ ≠ 0 := h.2.1
  have h_step_4685 : 0 < ‖ρ‖ := norm_pos_iff.2 h_step_22640
  have h3 : ‖ρ‖ ≤ 1 ∧ ‖A.c j‖ < max ‖b‖ ‖ρ‖ := by simpa using h.2.2
  refine ⟨{a | ‖a - b‖ < ‖ρ‖}, fun a ha => hz a ha, fun g hg => ?_⟩
  by_cases aux_sym_6713 : g = 0
  · rw [aux_sym_6713, map_zero]; simp [aux_sym_9748]
  obtain ⟨P, Q, aux_sym_6589, hu⟩ := (A.H j).split g aux_sym_6713
  have h_step_51704 : ‖b - b‖ < ‖ρ‖ := by rw [sub_self, norm_zero]; exact h_step_4685
  obtain ⟨t, ht, htu⟩ := hu b (hz b h_step_51704).1
  obtain ⟨hP, hQ, -⟩ := AuxNs6709.aeval_ne_zero_of_derivation_poly_lem (A.H j).toAuxStruct28 (hz b h_step_51704).1 ht htu
  have hle : (Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖) ≤
      (P.roots.filter fun r => ‖r - b‖ < ‖ρ‖) := by
    rw [Multiset.le_iff_count]; intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · obtain ⟨t', ht', h_step_41489⟩ := hu a (hz a ha).1
      exact (AuxNs6709.aeval_ne_zero_of_derivation_poly_lem (A.H j).toAuxStruct28 (hz a ha).1 ht' h_step_41489).2.2 (hg a ha)
    · exact le_rfl
  obtain ⟨ε, hε, h_step_51285⟩ := hw g aux_sym_6713
  obtain ⟨R, h_step_12408, h_step_18650, hR⟩ := AuxNs6709.bound (P.roots + Q.roots) b h_step_4685
  set aux_sym_7689 := max R (max (‖ρ‖ * Real.exp (-ε)) (if ‖A.c j‖ < ‖ρ‖ then ‖A.c j‖ else 0)) with h_step_27622
  have h_step_45170 : aux_sym_7689 < ‖ρ‖ := by
    refine max_lt h_step_18650 (max_lt ?_ ?_)
    · exact mul_lt_of_lt_one_right h_step_4685 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε))
    · split_ifs with hc
      · exact hc
      · exact h_step_4685
  have h_step_2433 : 0 ≤ aux_sym_7689 := le_max_of_le_left h_step_12408
  have key : ∀ σ : K, aux_sym_7689 < ‖σ‖ → ‖σ‖ < ‖ρ‖ →
      aux_sym_6360 (w g) - aux_sym_9748 (w g) * (Real.log ‖ρ‖ - Real.log ‖σ‖) =
      Real.log ‖P.leadingCoeff‖ - Real.log ‖Q.leadingCoeff‖ +
      (P.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum -
      (Q.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
      (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
        ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ)) * Real.log ‖σ‖ := by
    intro σ hσ h_step_18050
    have h_step_19439 : 0 < ‖σ‖ := lt_of_le_of_lt h_step_2433 hσ
    have h_step_41279 : σ ≠ 0 := norm_pos_iff.1 h_step_19439
    have hadm : aux_sym_7570 (A.c j) b σ := by
      refine ⟨h.1, h_step_41279, lt_of_lt_of_le h_step_18050 h3.1, ?_⟩
      by_cases hc : ‖A.c j‖ < ‖ρ‖
      · have : ‖A.c j‖ ≤ aux_sym_7689 := le_max_of_le_right (le_max_of_le_right (by rw [if_pos hc]))
        exact lt_max_of_lt_right (lt_of_le_of_lt this hσ)
      · rcases lt_max_iff.1 h3.2 with h4 | h4
        · exact lt_max_of_lt_left h4
        · exact absurd h4 hc
    have aux_sym_5417 : Real.log ‖σ‖ < Real.log ‖ρ‖ := Real.log_lt_log h_step_19439 h_step_18050
    have h_step_11388 : Real.log ‖ρ‖ - ε < Real.log ‖σ‖ := by
      have h5 : ‖ρ‖ * Real.exp (-ε) < ‖σ‖ :=
        lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hσ
      have aux_sym_10106 := Real.log_lt_log (by positivity) h5
      rw [Real.log_mul h_step_4685.ne' (Real.exp_pos _).ne', Real.log_exp] at aux_sym_10106
      linarith
    have hs := h_step_51285 σ hadm (by simpa using h_step_18050)
      (by rw [abs_sub_lt_iff]; constructor <;> linarith)
    rw [abs_of_neg (by linarith)] at hs
    have aux_sym_2965 := AuxNs6709.norm_log_lt_of_derivation_lem (A.H j).toAuxStruct28 hadm h_step_18050 aux_sym_6713 hP hQ (aux_sym_6589 b σ hadm)
      (fun r hr aux_sym_7472 => lt_of_le_of_lt (le_trans (hR r hr aux_sym_7472) (le_max_left _ _)) hσ)
    linear_combination aux_sym_2965 - hs
  obtain ⟨σ2, h_step_30231, h2b⟩ := AuxNs6709.aux_lem_168 h_step_2433 h_step_45170
  obtain ⟨σ1, h_step_55372, h1b⟩ := AuxNs6709.aux_lem_168 h_step_2433 h_step_30231
  have e1 := key σ1 h_step_55372 (h1b.trans h2b)
  have e2 := key σ2 h_step_30231 h2b
  have hl : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log (lt_of_le_of_lt h_step_2433 h_step_55372) h1b
  have hmul : ((aux_sym_9748 (w g) : ℝ) - (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
      ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ))) *
      (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.1 hmul with h7 | h7
  · have h_step_21241 : ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) ≤
        ((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) := by
      exact_mod_cast Multiset.card_le_card hle
    have h_step_256 : (0 : ℝ) ≤ aux_sym_9748 (w g) := by linarith
    exact_mod_cast h_step_256
  · linarith


namespace AuxNs4062

theorem aux_lem_15696 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : 0 < aux_sym_9748 γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [← toLex_ofLex (Multiplicative.toAdd x), ← toLex_zero, Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨by simpa using hl, by simp; omega⟩

theorem aux_lem_65 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : aux_sym_9748 γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  rw [toAdd_one, ofLex_zero]
  exact Prod.ext hl (by simp; omega)


theorem aux_lem_10182 : aux_sym_9748 (1 : Γ) = 0 := by
  unfold aux_sym_9748
  split <;> rfl

theorem eq_of_valuation_lem_60 {u : Valuation F Γ} (hu : aux_sym_9762 K u) {s : K} (hs : s ≠ 0) : u (ι s) = 1 :=
  aux_lem_65 ((Valuation.ne_zero_iff u).mpr
    ((map_ne_zero_iff _ (algebraMap K F).injective).mpr hs)) (hu.1 _) (hu.2 s)

theorem aeval_lem_12 {u : Valuation F Γ} (hu : aux_sym_9762 K u) {x : F} (hx : u x ≤ 1) (R : Polynomial K) :
    u (Polynomial.aeval x R) ≤ 1 := by
  induction R using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact (Valuation.map_add u _ _).trans (max_le hP hQ)
  | monomial n s =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    by_cases hs : s = 0
    · simp [hs]
    · rw [eq_of_valuation_lem_60 hu hs, one_mul]; exact pow_le_one' hx n

theorem poly_aeval_eq_of_valuation_lem_9 {u : Valuation F Γ} (hu : aux_sym_9762 K u) {x : F} {a : K}
    (hx : 0 < aux_sym_9748 (u (x - ι a))) (P : Polynomial K) (hP : P.eval a ≠ 0) : u (Polynomial.aeval x P) = 1 := by
  have hlt : u (x - ι a) < 1 := by
    refine aux_lem_15696 ?_ (hu.1 _) hx
    intro h; rw [h] at hx; simp [aux_sym_9748] at hx
  have hca : u (ι a) ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [eq_of_valuation_lem_60 hu ha]
  have hx1 : u x ≤ 1 := by
    have e : x = (x - ι a) + ι a := by ring
    rw [e]; exact (Valuation.map_add u _ _).trans (max_le hlt.le hca)
  have e := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at e
  rw [← e, map_add, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have h_step_41736 : u ((x - ι a) * Polynomial.aeval x (P /ₘ (Polynomial.X - Polynomial.C a))) < u (ι (P.eval a)) := by
    rw [eq_of_valuation_lem_60 hu hP, map_mul]
    calc u (x - ι a) * u (Polynomial.aeval x (P /ₘ (Polynomial.X - Polynomial.C a))) ≤ u (x - ι a) * 1 :=
          by gcongr; exact aeval_lem_12 hu hx1 _
      _ = u (x - ι a) := mul_one _
      _ < 1 := hlt
  rw [u.map_add_eq_of_lt_left h_step_41736, eq_of_valuation_lem_60 hu hP]

theorem aux_ne_zero_lem_8 {z : F} {c : K} (H : AuxStruct28 D z c) (g : F) :
    {a | AuxStruct101 c a ∧ aux_sym_9748 (H.u a g) ≠ 0}.Finite := by
  by_cases hg : g = 0
  · convert Set.finite_empty
    ext a
    simp [hg, aux_sym_9748]
  obtain ⟨P, Q, -, hPQ⟩ := H.split g hg
  apply (P * Q).roots.toFinset.finite_toSet.subset
  rintro a ⟨ha, aux_sym_1338⟩
  obtain ⟨t, ht, hut⟩ := hPQ a ha
  have hp := H.place a ha
  have aux_sym_799 : (1 + t : K) ≠ 0 := by
    intro h
    have h' : t = -1 := by linear_combination h
    rw [h', norm_neg, norm_one] at ht
    exact lt_irrefl _ ht
  have hq : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - ι t) + ι (1 + t) := by
      rw [map_add, map_one]; ring
    rw [e, (H.u a).map_add_eq_of_lt_right (by rwa [eq_of_valuation_lem_60 hp.1 aux_sym_799]), eq_of_valuation_lem_60 hp.1 aux_sym_799]
  have hP : Polynomial.aeval z P ≠ 0 := by
    intro h; rw [h, div_zero, map_zero] at hq; exact zero_ne_one hq
  have hQ : Polynomial.aeval z Q ≠ 0 := by
    intro h; rw [h, mul_zero, zero_div, map_zero] at hq; exact zero_ne_one hq
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have h_step_17208 : Q ≠ 0 := by rintro rfl; simp at hQ
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero hP0 h_step_17208),
    Polynomial.IsRoot.def, Polynomial.eval_mul]
  by_contra aux_sym_8036
  have hx : 0 < aux_sym_9748 (H.u a (z - ι a)) := by rw [hp.2]; norm_num
  have h1 := poly_aeval_eq_of_valuation_lem_9 hp.1 hx P (left_ne_zero_of_mul aux_sym_8036)
  have h2 := poly_aeval_eq_of_valuation_lem_9 hp.1 hx Q (right_ne_zero_of_mul aux_sym_8036)
  rw [map_div₀, map_mul, h1, h2, mul_one, div_one] at hq
  exact aux_sym_1338 (by rw [hq]; exact aux_lem_10182)

end AuxNs4062

theorem AuxNs4062 (base : Set F) (hb : base.Finite) :
    {a | AuxStruct101 (A.c j) a ∧ ∃ g ∈ base, aux_sym_9748 ((A.H j).u a g) ≠ 0}.Finite := by
  refine (hb.biUnion fun g _ => AuxNs4062.aux_ne_zero_lem_8 (A.H j).toAuxStruct28 g).subset ?_
  rintro a ⟨ha, g, hg, aux_sym_1338⟩
  exact Set.mem_biUnion hg ⟨ha, aux_sym_1338⟩

theorem norm_ne_zero_lem_8 (c : K) (hc : ‖c‖ < 1) : ∃ g : K, g ≠ 0 ∧ ‖c‖ < ‖g‖ ∧ ‖g‖ < 1 := by
  have hp : ‖(p : K)‖ = 1 / (p : ℝ) := by
    rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
    simp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpn : 0 < ‖(p : K)‖ := by rw [hp]; positivity
  have aux_sym_7039 : ‖(p : K)‖ < 1 := by rw [hp, div_lt_one (by linarith)]; exact hp1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖c‖ ^ n < ‖(p : K)‖ := exists_pow_lt_of_lt_one hpn hc
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq (p : K) (Nat.pos_of_ne_zero aux_sym_1930)
  have hgn : ‖g‖ ^ n = ‖(p : K)‖ := by rw [← norm_pow, hg]
  refine ⟨g, ?_, ?_, ?_⟩
  · rintro rfl
    rw [norm_zero, zero_pow aux_sym_1930] at hgn
    linarith
  · by_contra h
    have := pow_le_pow_left₀ (norm_nonneg g) (not_lt.1 h) n
    linarith
  · by_contra h
    have := one_le_pow₀ (n := n) (not_lt.1 h)
    linarith

theorem norm_finset_ne_zero_lem (c : K) (hc : ‖c‖ < 1) (R : Set K) (hR : R.Finite) : ∃ G : Finset K, (∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1) ∧
    (∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g') ∧ (∃ g ∈ G, ‖c‖ < ‖g‖) ∧
    ∀ r ∈ R, r ≠ 0 → ‖r‖ < 1 → ∃ g ∈ G, ‖g‖ = ‖r‖ := by
  obtain ⟨aux_sym_6713, hg0, hcg, hg1⟩ := norm_ne_zero_lem_8 c hc
  let R' : Set K := {r | r ∈ R ∧ r ≠ 0 ∧ ‖r‖ < 1}
  have hR' : R'.Finite := hR.subset (fun r hr => hr.1)
  let N : Set ℝ := insert ‖aux_sym_6713‖ ((fun r => ‖r‖) '' R')
  have hN : N.Finite := (hR'.image _).insert _
  let f : ℝ → K := fun t => if t = ‖aux_sym_6713‖ then aux_sym_6713 else
    if h : ∃ r ∈ R', ‖r‖ = t then h.choose else 0
  have hf : ∀ t ∈ N, ‖f t‖ = t ∧ f t ≠ 0 ∧ ‖f t‖ < 1 := by
    intro t ht
    rcases ht with rfl | ⟨r, hr, rfl⟩
    · have e : f ‖aux_sym_6713‖ = aux_sym_6713 := if_pos rfl
      rw [e]
      exact ⟨rfl, hg0, hg1⟩
    · have hex : ∃ r' ∈ R', ‖r'‖ = ‖r‖ := ⟨r, hr, rfl⟩
      by_cases h : ‖r‖ = ‖aux_sym_6713‖
      · have e : f ‖r‖ = aux_sym_6713 := if_pos h
        rw [e]
        exact ⟨h.symm, hg0, hg1⟩
      · have e : f ‖r‖ = hex.choose := by simp only [f, if_neg h, dif_pos hex]
        obtain ⟨hm, hn⟩ := hex.choose_spec
        rw [e]
        exact ⟨hn, hm.2.1, hm.2.2⟩
  refine ⟨hN.toFinset.image f, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg
    have ht' := hN.mem_toFinset.1 ht
    exact ⟨(hf t ht').2.1, (hf t ht').2.2⟩
  · intro g hg g' hg' he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hg'
    rw [(hf t (hN.mem_toFinset.1 ht)).1, (hf t' (hN.mem_toFinset.1 ht')).1] at he
    rw [he]
  · have ht : ‖aux_sym_6713‖ ∈ N := Set.mem_insert _ _
    refine ⟨f ‖aux_sym_6713‖, Finset.mem_image_of_mem f (hN.mem_toFinset.2 ht), ?_⟩
    rw [(hf _ ht).1]
    exact hcg
  · intro r hr hr0 hr1
    have ht : ‖r‖ ∈ N := Set.mem_insert_of_mem _ ⟨r, ⟨hr, hr0, hr1⟩, rfl⟩
    exact ⟨f ‖r‖, Finset.mem_image_of_mem f (hN.mem_toFinset.2 ht), (hf _ ht).1⟩
end Cut

end AuxNs3877

end aux_sym_5167.AuxNs899
