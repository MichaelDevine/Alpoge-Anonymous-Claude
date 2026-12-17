import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace aux_sym_8492

def AuxStruct291 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  2 * (a 1 / a 3) ^ 4 * lam D a ^ 2

def aux_decl_274 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  2 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a

def aux_sym_323 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (aux_sym_68 D a 0 1 / (a 0 * a 1)) * (a 0 / a 1) ^ 8 * (a 1 / a 3) ^ 4

def Q {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  AuxStruct291 D a * (aux_decl_274 D δ a ^ 2 + aux_decl_274 D δ a) + aux_sym_323 D a / 2

theorem aux_eq_lem_9825 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [aux_sym_6360]

theorem aux_eq_lem_9775 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [aux_sym_9748]

theorem aux_eq_lem_13409 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y) (ho : aux_sym_9748 x = aux_sym_9748 y) :
    x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [aux_eq_lem_9825, aux_eq_lem_9825] at hl
  rw [aux_eq_lem_9775, aux_eq_lem_9775, neg_inj] at ho
  have h : ofLex (Multiplicative.toAdd a) = ofLex (Multiplicative.toAdd b) := Prod.ext hl ho
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem aux_eq_lem_10996 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [← WithZero.coe_mul, aux_eq_lem_9825, aux_eq_lem_9825, aux_eq_lem_9825, aux_eq_lem_9775, aux_eq_lem_9775,
    aux_eq_lem_9775, toAdd_mul]
  exact ⟨rfl, neg_add _ _⟩

theorem aux_iff_lem_1107 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y < aux_sym_9748 x) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [WithZero.coe_lt_coe, aux_eq_lem_9825, aux_eq_lem_9825, aux_eq_lem_9775, aux_eq_lem_9775, neg_lt_neg_iff,
    ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff

theorem alg_hom_iff_of_derivation_lem_4 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) :
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y) ∧
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y < aux_sym_9748 x))) ∧
    (∀ d g (Y : Γ), aux_sym_9748 Y = 0 → (S.aux_sym_6643 g < Y → S.w d g < Y) ∧ (Y < S.aux_sym_6643 g → Y < S.w d g)) ∧
    (∀ g, g ≠ 0 → (∀ d, S.w d g ≤ S.aux_sym_6643 g) →
      ∃ c : K, S.aux_sym_6643 (algebraMap K F c) = S.aux_sym_6643 g ∧ S.aux_sym_6643 (g - algebraMap K F c) < S.aux_sym_6643 g) ∧
    ∀ d g h, g ≠ 0 → h ≠ 0 → S.aux_sym_6643 (symbol D (S.δ d) g h - symbol D S.δ0 g h) ≤
      S.aux_sym_6643 2 * max (S.aux_sym_6643 (D g / g)) (S.aux_sym_6643 (D h / h)) := by
  refine ⟨aux_eq_lem_10996, aux_iff_lem_1107, ?_, ?_, ?_⟩
  · intro d g Y hY
    by_cases hg : g = 0
    · subst hg
      simp only [map_zero]
      exact ⟨id, fun h => absurd h (not_lt_zero)⟩
    have h0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hl := S.size d g
    have ho := S.aux_sym_4058 g
    by_cases h_step_33655 : Y = 0
    · subst h_step_33655
      exact ⟨fun h => absurd h (not_lt_zero), fun _ => zero_lt_iff.2 hd⟩
    constructor
    · intro h
      rw [aux_iff_lem_1107 _ _ h0 h_step_33655, ho, hY] at h
      rw [aux_iff_lem_1107 _ _ hd h_step_33655, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
    · intro h
      rw [aux_iff_lem_1107 _ _ h_step_33655 h0, ho, hY] at h
      rw [aux_iff_lem_1107 _ _ h_step_33655 hd, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
  · intro g hg hle
    obtain ⟨c0, hc0⟩ := S.scale g
    have h0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h_step_43834 : algebraMap K F c0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hc0
      exact h0 hc0
    have h_step_51268 : ∀ d, S.w d (algebraMap K F c0) = S.aux_sym_6643 g := by
      intro d
      refine aux_eq_lem_13409 _ _ ((Valuation.ne_zero_iff _).2 h_step_43834) h0 ?_ ?_
      · rw [S.size, hc0]
      · rw [S.const, S.aux_sym_4058]
    have hreg : ∀ d, S.w d (g / algebraMap K F c0) ≤ 1 := by
      intro d
      rw [map_div₀, h_step_51268]
      calc S.w d g / S.aux_sym_6643 g ≤ S.aux_sym_6643 g / S.aux_sym_6643 g := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_left (hle d) _
        _ = 1 := div_self h0
    obtain ⟨c1, hc1⟩ := S.regular _ hreg
    have hq : S.aux_sym_6643 (g / algebraMap K F c0) = 1 := by
      rw [map_div₀, ← hc0, div_self h0]
    have h_step_53229 : S.aux_sym_6643 (algebraMap K F c1) = 1 := by
      rw [← hq]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap, hq]
      exact hc1
    refine ⟨c0 * c1, ?_, ?_⟩
    · rw [map_mul, map_mul, h_step_53229, mul_one, hc0]
    · have he : g - algebraMap K F (c0 * c1) =
          algebraMap K F c0 * (g / algebraMap K F c0 - algebraMap K F c1) := by
        rw [map_mul]
        field_simp
      rw [he, map_mul, ← hc0]
      calc S.aux_sym_6643 g * S.aux_sym_6643 (g / algebraMap K F c0 - algebraMap K F c1) < S.aux_sym_6643 g * 1 :=
            mul_lt_mul_of_pos_left hc1 (zero_lt_iff.2 h0)
        _ = S.aux_sym_6643 g := mul_one _
  · intro d g h hg hh
    obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : S.aux_sym_6643 ((2 : ℕ) : F) = S.aux_sym_6643 2 := by norm_num
    have key : symbol D (S.δ d) g h - symbol D S.δ0 g h =
        (S.δ d g - S.δ0 g - φ * D g) / g * (D h / h) -
          (S.δ d h - S.δ0 h - φ * D h) / h * (D g / g) := by
      unfold symbol
      field_simp
      ring
    have aux_sym_2926 : ∀ x : F, x ≠ 0 → S.aux_sym_6643 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.aux_sym_6643 2 := by
      intro x hx
      have hx0 : S.aux_sym_6643 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      rw [map_div₀, div_eq_mul_inv]
      calc S.aux_sym_6643 (S.δ d x - S.δ0 x - φ * D x) * (S.aux_sym_6643 x)⁻¹ ≤ S.aux_sym_6643 2 * S.aux_sym_6643 x * (S.aux_sym_6643 x)⁻¹ := by
            refine mul_le_mul_left ?_ _
            rw [← h2]
            exact hφ x
        _ = S.aux_sym_6643 2 := mul_inv_cancel_right₀ hx0 _
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul_left (aux_sym_2926 g hg) _).trans (mul_le_mul_right (le_max_right _ _) _)
    · rw [map_mul]
      exact (mul_le_mul_left (aux_sym_2926 h hh) _).trans (mul_le_mul_right (le_max_left _ _) _)

theorem aux_eq_lem_14511
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y)
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x / y) = aux_sym_6360 x - aux_sym_6360 y ∧ aux_sym_9748 (x / y) = aux_sym_9748 x - aux_sym_9748 y := by
  obtain ⟨h1, h2⟩ := hmul (x / y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h1 h2
  constructor <;> linarith

theorem aux_eq_zero_lem_1479
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y) :
    aux_sym_6360 1 = 0 ∧ aux_sym_9748 1 = 0 := by
  obtain ⟨h1, h2⟩ := hmul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1 h2
  constructor <;> linarith

theorem aux_eq_lem_11149
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y)
    {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x ∧ aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  induction n with
  | zero => simpa using aux_eq_zero_lem_1479 hmul
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hmul (x ^ n) x (pow_ne_zero n hx) hx
    rw [pow_succ, h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem aux_lt_lem_42
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y < aux_sym_9748 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) : x < y :=
  (hlt x y hx hy).2 (Or.inl h)

theorem aux_le_lem_443
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y < aux_sym_9748 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  by_contra h'
  exact absurd h (not_le.2 (aux_lt_lem_42 hlt hy hx (not_le.mp h')))

theorem aux_lt_lem_482
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y < aux_sym_9748 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (aux_sym_1338 : aux_sym_9748 x = aux_sym_9748 y) (h : x < y) : aux_sym_6360 x < aux_sym_6360 y := by
  rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
  · exact h'
  · omega

theorem aux_eq_lem_1768
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y < aux_sym_9748 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y) (ho : aux_sym_9748 x = aux_sym_9748 y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega

theorem aux_eq_lem_9435
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y < aux_sym_9748 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (max x y) = max (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (aux_le_lem_443 hlt hx hy h)]
  · rw [max_eq_left h, max_eq_left (aux_le_lem_443 hlt hy hx h)]

theorem aux_eq_zero_lem_1299 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem finset_eq_lem_38 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]
  simp [Finset.sup_insert, max_assoc]

theorem eq_of_valuation_lem_478 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) (h : aux_sym v a < 1) : aux_sym_43 v a = aux_sym v a ∧ aux_sym v (aux_sym_648 a) = 1 := by
  have aux_sym_10642 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hnA : aux_sym_4 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    finset_eq_lem_38 fun i => v (a i)
  have h23 : max (v (a 2)) (v (a 3)) ≠ 0 := hm _ _ (aux_sym_10642 2) (aux_sym_10642 3)
  have h_step_13577 : max (v (a 0)) (v (a 1)) < max (v (a 2)) (v (a 3)) := by
    by_contra hc
    have he : aux_sym_4 v a = max (v (a 0)) (v (a 1)) := by
      rw [hnA]; exact max_eq_left (not_lt.mp hc)
    have aux_sym_3145 : max (v (a 0)) (v (a 1)) ≠ 0 := hm _ _ (aux_sym_10642 0) (aux_sym_10642 1)
    have h1 : aux_sym v a = 1 := by unfold aux_sym; rw [he]; exact div_self aux_sym_3145
    rw [h1] at h; exact lt_irrefl _ h
  constructor
  · unfold aux_sym_43 aux_sym; rw [min_eq_left (le_of_lt h_step_13577)]
  · have h_step_21100 : aux_sym_4 v (aux_sym_648 a) = max (max (v (a 2)) (v (a 3))) (max (v (a 0)) (v (a 1))) :=
      finset_eq_lem_38 fun i => v (aux_sym_648 a i)
    unfold aux_sym
    rw [h_step_21100, max_eq_left (le_of_lt h_step_13577)]
    exact div_self h23

theorem ne_zero_of_valuation_lem_38
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y < aux_sym_9748 x)))
    {F : Type} [Field F] (v aux_sym_6643 : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : aux_sym_246 a ≠ 0) (M N : ℝ) (hM : M = max (aux_sym_6360 (aux_sym_6643 (a 0))) (aux_sym_6360 (aux_sym_6643 (a 1))))
    (hN : N = max M (max (aux_sym_6360 (aux_sym_6643 (a 2))) (aux_sym_6360 (aux_sym_6643 (a 3)))))
    (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = aux_sym_6360 (aux_sym_6643 g)) :
    aux_sym_4 v a ≠ 0 ∧ aux_sym_6360 (aux_sym_4 v a) = N ∧ aux_sym v a ≠ 0 ∧ aux_sym_6360 (aux_sym v a) = M - N ∧ aux_sym_5 v a ≠ 0 ∧
      aux_sym_6360 (aux_sym_5 v a) = aux_sym_6360 (aux_sym_6643 (aux_sym_246 a)) - 8 * N := by
  have aux_sym_10642 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have aux_sym_3145 := hm _ _ (aux_sym_10642 0) (aux_sym_10642 1)
  have h23 := hm _ _ (aux_sym_10642 2) (aux_sym_10642 3)
  have hnA : aux_sym_4 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    finset_eq_lem_38 fun i => v (a i)
  have aux_sym_1930 : aux_sym_4 v a ≠ 0 := by rw [hnA]; exact hm _ _ aux_sym_3145 h23
  have h_step_5770 : aux_sym_6360 (max (v (a 0)) (v (a 1))) = M := by
    rw [aux_eq_lem_9435 hlt (aux_sym_10642 0) (aux_sym_10642 1), aux_sym_6589, aux_sym_6589, hM]
  have h_step_8977 : aux_sym_6360 (aux_sym_4 v a) = N := by
    rw [hnA, aux_eq_lem_9435 hlt aux_sym_3145 h23, h_step_5770, aux_eq_lem_9435 hlt (aux_sym_10642 2) (aux_sym_10642 3), aux_sym_6589, aux_sym_6589, hN]
  have aux_sym_989 : v (aux_sym_246 a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have hp0 : aux_sym_4 v a ^ 8 ≠ 0 := pow_ne_zero 8 aux_sym_1930
  refine ⟨aux_sym_1930, h_step_8977, div_ne_zero aux_sym_3145 aux_sym_1930, ?_, div_ne_zero aux_sym_989 hp0, ?_⟩
  · unfold aux_sym; rw [(aux_eq_lem_14511 hmul aux_sym_3145 aux_sym_1930).1, h_step_5770, h_step_8977]
  · unfold aux_sym_5; rw [(aux_eq_lem_14511 hmul aux_sym_989 hp0).1, aux_sym_6589, (aux_eq_lem_11149 hmul aux_sym_1930 8).1, h_step_8977]; norm_num

theorem eq_zero_of_valuation_lem_16
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y)
    {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : aux_sym_246 a ≠ 0) (h0 : ∀ g, aux_sym_9748 (v g) = 0) : aux_sym_9748 (aux_sym v a) = 0 ∧ aux_sym_9748 (aux_sym_5 v a) = 0 := by
  have aux_sym_10642 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have aux_sym_3145 := hm _ _ (aux_sym_10642 0) (aux_sym_10642 1)
  have hnA : aux_sym_4 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    finset_eq_lem_38 fun i => v (a i)
  have aux_sym_1930 : aux_sym_4 v a ≠ 0 := by rw [hnA]; exact hm _ _ aux_sym_3145 (hm _ _ (aux_sym_10642 2) (aux_sym_10642 3))
  have aux_sym_989 : v (aux_sym_246 a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have h_step_40889 : aux_sym_9748 (max (v (a 0)) (v (a 1))) = 0 := aux_eq_zero_lem_1299 (h0 _) (h0 _)
  have h_step_25438 : aux_sym_9748 (aux_sym_4 v a) = 0 := by
    rw [hnA]; exact aux_eq_zero_lem_1299 h_step_40889 (aux_eq_zero_lem_1299 (h0 _) (h0 _))
  constructor
  · unfold aux_sym; rw [(aux_eq_lem_14511 hmul aux_sym_3145 aux_sym_1930).2, h_step_40889, h_step_25438]; rfl
  · unfold aux_sym_5
    rw [(aux_eq_lem_14511 hmul aux_sym_989 (pow_ne_zero 8 aux_sym_1930)).2, h0, (aux_eq_lem_11149 hmul aux_sym_1930 8).2, h_step_25438]; rfl

theorem le_of_valuation_derivation_lem_403 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (h : aux_sym v a < 1) (hf : aux_sym_142 D v δ a X) (hnb : aux_sym_5 v a ≠ aux_sym_43 v a ^ 8) :
    aux_sym_644 D v δ a ∧ aux_sym_2658 D v δ a = X ^ 2 ∧ auxDef_5415 D v δ a ≤ v 2 * X ∧ v (aux_sym_2142 D δ a) = X := by
  obtain ⟨⟨s, hr, hz, h_step_45960⟩, aux_sym_6598⟩ := hf
  cases s with
  | true =>
    exfalso
    have hs : aux_sym_389 true a = aux_sym_648 a := by simp [aux_sym_389]
    have hnot : ¬ aux_sym v (aux_sym_648 a) < 1 := by rw [(eq_of_valuation_lem_478 v a ha h).2]; exact lt_irrefl 1
    rw [hs] at hr
    simp only [aux_sym_644, hnot, ↓reduceIte] at hr
    have aux_sym_9233 : aux_sym_648 (aux_sym_648 a) = a := by funext i; fin_cases i <;> rfl
    rw [aux_sym_9233] at hr
    exact absurd hr.1 (ne_of_lt h)
  | false =>
    have hs : aux_sym_389 false a = a := by simp [aux_sym_389]
    rw [hs] at hr hz h_step_45960
    exact ⟨hr, hz, h_step_45960, aux_sym_6598.resolve_left hnb⟩


theorem le_of_derivation_lem_64 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_step_2799 : aux_sym_9970 D a) (aux_sym_10493 : Flat S a X) (hst : auxDef_11277 S a L) (hem : aux_sym S.aux_sym_6643 a < 1)
    (aux_sym_1930 : ¬ aux_sym_7087 S.aux_sym_6643 a) (hn : aux_sym_7087 (S.w d0) a) :
    (∀ d, S.w d 2 < 1 ∧ aux_sym (S.w d) a < 1 ∧ aux_sym_644 D (S.w d) (S.δ d) a ∧
      aux_sym_2658 D (S.w d) (S.δ d) a = X ^ 2 ∧ auxDef_5415 D (S.w d) (S.δ d) a ≤ S.w d 2 * X ∧
      S.w d (aux_sym_2142 D (S.δ d) a) = X) ∧
    S.aux_sym_6643 (a 0) = S.aux_sym_6643 (a 1) ∧ aux_sym_5 S.aux_sym_6643 a = S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 a ^ 8 ∧ aux_sym_644 D S.aux_sym_6643 S.δ0 a ∧
      aux_sym_2658 D S.aux_sym_6643 S.δ0 a = X ^ 2 ∧ auxDef_5415 D S.aux_sym_6643 S.δ0 a ≤ S.aux_sym_6643 2 * X ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 a) = X := by
  obtain ⟨hmul, hlt, -⟩ := alg_hom_iff_of_derivation_lem_4 K F D S
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha := h_step_2799.ne
  have hbe : aux_sym_246 a ≠ 0 := sub_ne_zero.mpr h_step_2799.off.1
  obtain ⟨M, hM⟩ : ∃ M, M = max (aux_sym_6360 (S.aux_sym_6643 (a 0))) (aux_sym_6360 (S.aux_sym_6643 (a 1))) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max M (max (aux_sym_6360 (S.aux_sym_6643 (a 2))) (aux_sym_6360 (S.aux_sym_6643 (a 3)))) := ⟨_, rfl⟩
  have aux_sym_2965 := fun (v : Valuation F Γ) (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = aux_sym_6360 (S.aux_sym_6643 g)) =>
    ne_zero_of_valuation_lem_38 hmul hlt v S.aux_sym_6643 a ha hbe M N hM hN aux_sym_6589
  obtain ⟨-, -, he0, h_step_35814, aux_sym_989, h_step_22289⟩ := aux_sym_2965 S.aux_sym_6643 fun _ => rfl
  obtain ⟨h_step_23859, h_step_55938⟩ := eq_zero_of_valuation_lem_16 hmul S.aux_sym_6643 a ha hbe S.aux_sym_4058
  have aux_sym_3753 := aux_eq_zero_lem_1479 hmul
  have aux_sym_4595 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h4 : (4 : F) ≠ 0 := by norm_num
  have aux_sym_5848 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hL2 : aux_sym_6360 (S.aux_sym_6643 2) < 0 := by
    have h := aux_lt_lem_482 hlt aux_sym_5848 one_ne_zero (by rw [S.aux_sym_4058, aux_sym_3753.2]) aux_sym_4595
    rwa [aux_sym_3753.1] at h
  have aux_sym_2854 : aux_sym_6360 (S.aux_sym_6643 4) < 0 := by
    have h_step_11716 : (4 : F) = 2 * 2 := by norm_num
    rw [h_step_11716, map_mul, (hmul _ _ aux_sym_5848 aux_sym_5848).1]; linarith
  have hMN : M - N < 0 := by
    have h := aux_lt_lem_482 hlt he0 one_ne_zero (by rw [h_step_23859, aux_sym_3753.2]) hem
    rwa [h_step_35814, aux_sym_3753.1] at h
  have h_step_7327 : ∀ d, aux_sym (S.w d) a < 1 := fun d => by
    obtain ⟨-, -, he, hle, -, -⟩ := aux_sym_2965 (S.w d) (S.size d)
    exact aux_lt_lem_42 hlt he one_ne_zero (by rw [hle, aux_sym_3753.1]; exact hMN)
  have aux_sym_7917 : ∀ v : Valuation F Γ, (∀ g, aux_sym_6360 (v g) = aux_sym_6360 (S.aux_sym_6643 g)) → aux_sym v a < 1 →
      v 4 * aux_sym_43 v a ^ 8 ≠ 0 ∧ aux_sym_6360 (v 4 * aux_sym_43 v a ^ 8) = aux_sym_6360 (S.aux_sym_6643 4) + 8 * (M - N) := by
    intro v aux_sym_6589 h
    obtain ⟨-, -, he, hle, -, -⟩ := aux_sym_2965 v aux_sym_6589
    have h_step_31637 : v 4 ≠ 0 := (Valuation.ne_zero_iff _).2 h4
    rw [(eq_of_valuation_lem_478 v a ha h).1]
    refine ⟨mul_ne_zero h_step_31637 (pow_ne_zero 8 he), ?_⟩
    rw [(hmul _ _ h_step_31637 (pow_ne_zero 8 he)).1, (aux_eq_lem_11149 hmul he 8).1, hle, aux_sym_6589]; norm_num
  have h_step_2030 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_246 a)) - 8 * N = aux_sym_6360 (S.aux_sym_6643 4) + 8 * (M - N) := by
    obtain ⟨aux_sym_2439, h_step_49658⟩ := aux_sym_7917 S.aux_sym_6643 (fun _ => rfl) hem
    obtain ⟨h_step_8192, h_step_5936⟩ := aux_sym_7917 (S.w d0) (S.size d0) (h_step_7327 d0)
    obtain ⟨-, -, -, -, h_step_40152, h_step_13770⟩ := aux_sym_2965 (S.w d0) (S.size d0)
    have h_step_8984 : ¬ aux_sym_5 S.aux_sym_6643 a < S.aux_sym_6643 4 * aux_sym_43 S.aux_sym_6643 a ^ 8 := aux_sym_1930
    have hn' : aux_sym_5 (S.w d0) a < S.w d0 4 * aux_sym_43 (S.w d0) a ^ 8 := hn
    have aux_sym_7635 := aux_le_lem_443 hlt aux_sym_2439 aux_sym_989 (not_lt.mp h_step_8984)
    have aux_sym_4725 := aux_le_lem_443 hlt h_step_40152 h_step_8192 (le_of_lt hn')
    rw [h_step_49658, h_step_22289] at aux_sym_7635
    rw [h_step_5936, h_step_13770] at aux_sym_4725
    linarith
  have hnb : ∀ v : Valuation F Γ, (∀ g, aux_sym_6360 (v g) = aux_sym_6360 (S.aux_sym_6643 g)) → aux_sym v a < 1 →
      aux_sym_5 v a ≠ aux_sym_43 v a ^ 8 := by
    intro v aux_sym_6589 h heq
    obtain ⟨-, -, he, hle, -, hlb⟩ := aux_sym_2965 v aux_sym_6589
    rw [(eq_of_valuation_lem_478 v a ha h).1] at heq
    have hl := congrArg aux_sym_6360 heq
    rw [hlb, (aux_eq_lem_11149 hmul he 8).1, hle] at hl
    push_cast at hl
    linarith
  have hc := le_of_valuation_derivation_lem_403 D S.aux_sym_6643 S.δ0 a X ha hem aux_sym_10493.2.2.1 (hnb S.aux_sym_6643 (fun _ => rfl) hem)
  have h_step_36852 : aux_sym_5 S.aux_sym_6643 a = S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 a ^ 8 := by
    obtain ⟨aux_sym_2439, h_step_49658⟩ := aux_sym_7917 S.aux_sym_6643 (fun _ => rfl) hem
    rw [(eq_of_valuation_lem_478 S.aux_sym_6643 a ha hem).1] at aux_sym_2439 h_step_49658
    refine aux_eq_lem_1768 hlt aux_sym_989 aux_sym_2439 (by rw [h_step_22289, h_step_49658]; linarith) ?_
    rw [h_step_55938, (hmul _ _ ((Valuation.ne_zero_iff _).2 h4) (pow_ne_zero 8 he0)).2, S.aux_sym_4058,
      (aux_eq_lem_11149 hmul he0 8).2, h_step_23859]
    simp
  have aux_sym_3145 : S.aux_sym_6643 (a 0) = S.aux_sym_6643 (a 1) := by
    have hx0 : S.aux_sym_6643 (a 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 0)
    have hx1 : S.aux_sym_6643 (a 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 1)
    have p0 := (aux_eq_lem_11149 hmul hx0 8).1
    have p1 := (aux_eq_lem_11149 hmul hx1 8).1
    by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with hl | hl
    · have hlg := aux_lt_lem_482 hlt hx0 hx1 (by rw [S.aux_sym_4058, S.aux_sym_4058]) hl
      have h_step_21241 : S.aux_sym_6643 (a 0 ^ 8) < S.aux_sym_6643 (a 1 ^ 8) := by
        rw [map_pow, map_pow]
        exact aux_lt_lem_42 hlt (pow_ne_zero 8 hx0) (pow_ne_zero 8 hx1)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.aux_sym_6643 (aux_sym_246 a) = S.aux_sym_6643 (a 1 ^ 8) := S.aux_sym_6643.map_sub_eq_of_lt_right h_step_21241
      rw [hb, map_pow, p1, hM, max_eq_right (le_of_lt hlg)] at h_step_2030
      push_cast at h_step_2030
      linarith
    · have hlg := aux_lt_lem_482 hlt hx1 hx0 (by rw [S.aux_sym_4058, S.aux_sym_4058]) hl
      have h_step_21241 : S.aux_sym_6643 (a 1 ^ 8) < S.aux_sym_6643 (a 0 ^ 8) := by
        rw [map_pow, map_pow]
        exact aux_lt_lem_42 hlt (pow_ne_zero 8 hx1) (pow_ne_zero 8 hx0)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.aux_sym_6643 (aux_sym_246 a) = S.aux_sym_6643 (a 0 ^ 8) := S.aux_sym_6643.map_sub_eq_of_lt_left h_step_21241
      rw [hb, map_pow, p0, hM, max_eq_left (le_of_lt hlg)] at h_step_2030
      push_cast at h_step_2030
      linarith
  refine ⟨fun d => ?_, aux_sym_3145, h_step_36852, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have aux_sym_5488 : S.w d 2 < 1 := aux_lt_lem_42 hlt ((Valuation.ne_zero_iff _).2 h2) one_ne_zero
    (by rw [S.size, aux_sym_3753.1]; exact hL2)
  obtain ⟨r1, r2, aux_sym_1252, aux_sym_8663⟩ := le_of_valuation_derivation_lem_403 D (S.w d) (S.δ d) a X ha (h_step_7327 d) (aux_sym_10493.2.2.2 d)
    (hnb _ (S.size d) (h_step_7327 d))
  exact ⟨aux_sym_5488, h_step_7327 d, r1, r2, aux_sym_1252, aux_sym_8663⟩

theorem aux_le_lem_8276 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  have hy : y ≠ 0 := by
    rintro rfl; exact hx (le_antisymm h zero_le)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := by
    exact_mod_cast h
  exact (Prod.Lex.le_iff'.mp h').1

theorem aux_eq_lem_16165 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem aux_eq_lem_6690 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y) (ho : aux_sym_9748 x = aux_sym_9748 y) :
    x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem aux_eq_lem_8189 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x / y) = aux_sym_6360 x - aux_sym_6360 y ∧ aux_sym_9748 (x / y) = aux_sym_9748 x - aux_sym_9748 y := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := aux_eq_lem_16165 hq hy
  rw [div_mul_cancel₀ x hy] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem aux_eq_lem_16429 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    aux_sym_6360 (x ^ n) = n * aux_sym_6360 x ∧ aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  induction n with
  | zero =>
    have h := aux_eq_lem_16165 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  | succ n ih =>
    rw [pow_succ, (aux_eq_lem_16165 (pow_ne_zero n hx) hx).1,
      (aux_eq_lem_16165 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem aux_eq_zero_lem_674 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x * y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simpa [h1] using hy
  rw [(aux_eq_lem_16165 h0 h1).2, hx, hy, add_zero]

theorem aux_eq_zero_lem_654 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x / y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simp [h1, aux_sym_9748]
  rw [(aux_eq_lem_8189 h0 h1).2, hx, hy, sub_zero]

theorem aux_eq_zero_lem_1926 {x : Γ} (hx : aux_sym_9748 x = 0) (n : ℕ) : aux_sym_9748 (x ^ n) = 0 := by
  induction n with
  | zero =>
    by_cases h0 : (1 : Γ) = 0
    · exact absurd h0 one_ne_zero
    have h := (aux_eq_lem_16165 h0 h0).2
    rw [one_mul] at h
    simp only [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact aux_eq_zero_lem_674 ih hx

theorem iff_of_finset_lem_38 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (hz : ∀ i, f i = 0 ↔ g i = 0) (hl : ∀ i, aux_sym_6360 (f i) = aux_sym_6360 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ aux_sym_6360 (s.sup f) = aux_sym_6360 (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, h_step_9107⟩ := Finset.exists_mem_eq_sup s hs g
  have hb : f j ≤ f i := hfi ▸ Finset.le_sup hj
  have ha : g i ≤ g j := h_step_9107 ▸ Finset.le_sup hi
  rw [hfi, h_step_9107]
  by_cases h0 : f i = 0
  · have h_step_17731 : f j = 0 := le_antisymm (h0 ▸ hb) zero_le
    have h_step_9860 : g j = 0 := (hz j).mp h_step_17731
    simp [h0, h_step_9860]
  · have hgi : g i ≠ 0 := fun h => h0 ((hz i).mpr h)
    have h_step_9860 : g j ≠ 0 := fun h => hgi (le_antisymm (h ▸ ha) zero_le)
    have h_step_17731 : f j ≠ 0 := fun h => h_step_9860 ((hz j).mp h)
    refine ⟨⟨fun h => absurd h h0, fun h => absurd h h_step_9860⟩, ?_⟩
    have h1 := aux_le_lem_8276 h_step_17731 hb
    have h2 := aux_le_lem_8276 hgi ha
    rw [hl i] at h1 ⊢; rw [hl j] at h1
    linarith

theorem aux_iff_lem_712 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : (y = 0 ↔ y' = 0) ∧ aux_sym_6360 y = aux_sym_6360 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ aux_sym_6360 (max x y) = aux_sym_6360 (max x' y') := by
  have h := iff_of_finset_lem_38 Finset.univ Finset.univ_nonempty (fun b : Bool => if b then x else y)
    (fun b => if b then x' else y') (by intro b; cases b <;> simp [hx.1, hy.1])
    (by intro b; cases b <;> simp [hx.2, hy.2])
  simpa [Fintype.univ_bool, max_comm] using h

theorem aux_iff_lem_2085 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : (y = 0 ↔ y' = 0) ∧ aux_sym_6360 y = aux_sym_6360 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ aux_sym_6360 (x * y) = aux_sym_6360 (x' * y') := by
  refine ⟨by simp [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have h_step_51736 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_step_48525 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(aux_eq_lem_16165 h0 h1).1, (aux_eq_lem_16165 h_step_51736 h_step_48525).1, hx.2, hy.2]

theorem aux_iff_lem_1436 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ aux_sym_6360 (x ^ n) = aux_sym_6360 (x' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using aux_iff_lem_2085 ih hx

theorem aux_iff_lem_970 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : (y = 0 ↔ y' = 0) ∧ aux_sym_6360 y = aux_sym_6360 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ aux_sym_6360 (x / y) = aux_sym_6360 (x' / y') := by
  refine ⟨by simp [div_eq_zero_iff, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have h_step_51736 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_step_48525 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(aux_eq_lem_8189 h0 h1).1, (aux_eq_lem_8189 h_step_51736 h_step_48525).1, hx.2, hy.2]

theorem eq_of_derivation_lem_418 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_step_2799 : aux_sym_9970 D a) (aux_sym_10493 : Flat S a X) (hst : auxDef_11277 S a L) (hem : aux_sym S.aux_sym_6643 a < 1)
    (aux_sym_1930 : ¬ aux_sym_7087 S.aux_sym_6643 a) (hn : aux_sym_7087 (S.w d0) a)
    (hb : aux_sym_2658 D (S.w d0) (S.δ d0) a ≤ (S.w d0 2 * (aux_sym (S.w d0) a * aux_sym_2 D (S.w d0) a) ^ 2) ^ 2) :
    X = S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 4 * L ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnb, -, h_step_18726, -, -⟩ := le_of_derivation_lem_64 K F D S a X L d0 h_step_2799 aux_sym_10493 hst hem aux_sym_1930 hn
  obtain ⟨-, -, -, h_step_43703, -, -⟩ := hdir d0
  obtain ⟨hX, h_step_51372, -⟩ := aux_sym_10493
  have hw : ∀ g, (S.w d0 g = 0 ↔ S.aux_sym_6643 g = 0) ∧ aux_sym_6360 (S.w d0 g) = aux_sym_6360 (S.aux_sym_6643 g) :=
    fun g => ⟨by simp, S.size d0 g⟩
  have h_step_10935 := iff_of_finset_lem_38 Finset.univ Finset.univ_nonempty (fun i => S.w d0 (a i))
    (fun i => S.aux_sym_6643 (a i)) (fun i => (hw _).1) (fun i => (hw _).2)
  have h_step_49199 : (aux_sym (S.w d0) a = 0 ↔ aux_sym S.aux_sym_6643 a = 0) ∧ aux_sym_6360 (aux_sym (S.w d0) a) = aux_sym_6360 (aux_sym S.aux_sym_6643 a) :=
    aux_iff_lem_970 (aux_iff_lem_712 (hw _) (hw _)) h_step_10935
  have h_step_10557 : (aux_sym_2 D (S.w d0) a = 0 ↔ aux_sym_2 D S.aux_sym_6643 a = 0) ∧ aux_sym_6360 (aux_sym_2 D (S.w d0) a) = aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 a) :=
    aux_iff_lem_970 (iff_of_finset_lem_38 Finset.univ Finset.univ_nonempty _ _ (fun q => (hw _).1)
      (fun q => (hw _).2)) (aux_iff_lem_1436 h_step_10935 2)
  have h_step_28865 := aux_iff_lem_2085 (hw 2) (aux_iff_lem_1436 (aux_iff_lem_2085 h_step_49199 h_step_10557) 2)
  have ha0 : S.aux_sym_6643 (a 0) ≠ 0 := by simpa using h_step_2799.ne 0
  have hnA : aux_sym_4 S.aux_sym_6643 a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0)
    (Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ 0)))
  have hM : max (S.aux_sym_6643 (a 0)) (S.aux_sym_6643 (a 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0) (le_max_left _ _))
  have h_step_16991 : aux_sym S.aux_sym_6643 a ≠ 0 := div_ne_zero hM hnA
  have aux_sym_7039 : S.aux_sym_6643 (aux_sym_68 D a 0 1) ≠ 0 := by simpa using h_step_2799.aux_sym_8187 0 1 (by decide)
  have h_step_20981 : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr aux_sym_7039) ?_)) (pow_ne_zero _ hnA)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
  have hbe : S.aux_sym_6643 (aux_sym_246 a) ≠ 0 := by
    simpa [aux_sym_246, sub_eq_zero] using h_step_2799.off.1
  have h_step_53090 : aux_sym_5 S.aux_sym_6643 a ≠ 0 := div_ne_zero hbe (pow_ne_zero _ hnA)
  have h2 : S.aux_sym_6643 2 ≠ 0 := by simp
  have aux_sym_9897 : aux_sym_43 S.aux_sym_6643 a = aux_sym S.aux_sym_6643 a := by
    have hlt : max (S.aux_sym_6643 (a 0)) (S.aux_sym_6643 (a 1)) < aux_sym_4 S.aux_sym_6643 a :=
      (div_lt_one₀ (zero_lt_iff.mpr hnA)).mp hem
    unfold aux_sym_43 aux_sym
    rw [min_eq_left]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    have hi' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a i) := hi
    fin_cases i
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_left _ _))
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_right _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_left _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_right _ _))
  have hL : L = aux_sym_2 D S.aux_sym_6643 a / aux_sym S.aux_sym_6643 a := by
    rw [← hst.1]; unfold auxDef_189; rw [aux_sym_9897]
  have h_step_14704 : L ≠ 0 := hL ▸ div_ne_zero h_step_20981 h_step_16991
  have h4 : S.aux_sym_6643 4 = S.aux_sym_6643 2 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
  have h_step_40477 : aux_sym_6360 L = aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 a) - aux_sym_6360 (aux_sym S.aux_sym_6643 a) := hL ▸ (aux_eq_lem_8189 h_step_20981 h_step_16991).1
  have h_step_7137 : aux_sym_6360 (aux_sym_5 S.aux_sym_6643 a) = 2 * aux_sym_6360 (S.aux_sym_6643 2) + 8 * aux_sym_6360 (aux_sym S.aux_sym_6643 a) := by
    rw [hnb, h4, (aux_eq_lem_16165 (mul_ne_zero h2 h2) (pow_ne_zero _ h_step_16991)).1,
      (aux_eq_lem_16165 h2 h2).1, (aux_eq_lem_16429 h_step_16991 8).1]
    push_cast; ring
  have hpos : aux_sym_7 D S.aux_sym_6643 a ≤ X ^ 2 := by
    rw [← h_step_18726]; unfold aux_sym_2658; exact le_max_of_le_left (le_max_right _ _)
  have h_step_21294 : aux_sym_6360 (aux_sym_7 D S.aux_sym_6643 a) = 4 * aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 a) + aux_sym_6360 (aux_sym_5 S.aux_sym_6643 a) -
      4 * aux_sym_6360 (aux_sym S.aux_sym_6643 a) := by
    unfold aux_sym_7
    rw [← hnb, max_self,
      (aux_eq_lem_8189 (mul_ne_zero (pow_ne_zero _ h_step_20981) (pow_ne_zero _ h_step_53090))
        (mul_ne_zero (pow_ne_zero _ h_step_16991) h_step_53090)).1,
      (aux_eq_lem_16165 (pow_ne_zero _ h_step_20981) (pow_ne_zero _ h_step_53090)).1,
      (aux_eq_lem_16165 (pow_ne_zero _ h_step_16991) h_step_53090).1, (aux_eq_lem_16429 h_step_20981 4).1,
      (aux_eq_lem_16429 h_step_53090 2).1, (aux_eq_lem_16429 h_step_16991 4).1]
    push_cast; ring
  have h_step_39270 : aux_sym_7 D S.aux_sym_6643 a ≠ 0 := by
    unfold aux_sym_7
    rw [← hnb, max_self]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_20981) (pow_ne_zero _ h_step_53090))
      (mul_ne_zero (pow_ne_zero _ h_step_16991) h_step_53090)
  have hlo := aux_le_lem_8276 h_step_39270 hpos
  rw [(aux_eq_lem_16429 hX 2).1, h_step_21294, h_step_7137] at hlo
  have aux_sym_10764 := hb
  rw [h_step_43703] at aux_sym_10764
  have h_step_30850 : S.w d0 2 * (aux_sym (S.w d0) a * aux_sym_2 D (S.w d0) a) ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at aux_sym_10764
    exact pow_ne_zero 2 hX (le_antisymm aux_sym_10764 zero_le)
  have hhi := aux_le_lem_8276 (pow_ne_zero _ hX) aux_sym_10764
  rw [(aux_eq_lem_16429 hX 2).1, (aux_eq_lem_16429 h_step_30850 2).1, h_step_28865.2,
    (aux_eq_lem_16165 h2 (pow_ne_zero _ (mul_ne_zero h_step_16991 h_step_20981))).1,
    (aux_eq_lem_16429 (mul_ne_zero h_step_16991 h_step_20981) 2).1, (aux_eq_lem_16165 h_step_16991 h_step_20981).1] at hhi
  have h_step_41234 : ∀ {ι : Type} (f : ι → F) (s : Finset ι), aux_sym_9748 (s.sup fun i => S.aux_sym_6643 (f i)) = 0 := by
    intro ι f s
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs, aux_sym_9748]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup s hs (fun i => S.aux_sym_6643 (f i))
    rw [hi]; exact S.aux_sym_4058 _
  have h_step_32264 : aux_sym_9748 (aux_sym S.aux_sym_6643 a) = 0 := by
    unfold aux_sym
    refine aux_eq_zero_lem_654 ?_ (h_step_41234 a Finset.univ)
    rcases max_choice (S.aux_sym_6643 (a 0)) (S.aux_sym_6643 (a 1)) with h | h <;> rw [h] <;> exact S.aux_sym_4058 _
  have h_step_31244 : aux_sym_9748 (aux_sym_2 D S.aux_sym_6643 a) = 0 := by
    unfold aux_sym_2
    exact aux_eq_zero_lem_654 (h_step_41234 (fun q : Fin 4 × Fin 4 => aux_sym_68 D a q.1 q.2) Finset.univ)
      (aux_eq_zero_lem_1926 (h_step_41234 a Finset.univ) 2)
  have h_step_31796 : aux_sym_9748 L = 0 := hL ▸ aux_eq_zero_lem_654 h_step_31244 h_step_32264
  have h_step_33655 : S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 4 * L ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ h_step_16991)) (pow_ne_zero _ h_step_14704)
  have h_step_5984 : aux_sym_6360 (S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 4 * L ^ 2) =
      aux_sym_6360 (S.aux_sym_6643 2) + 4 * aux_sym_6360 (aux_sym S.aux_sym_6643 a) + 2 * aux_sym_6360 L := by
    rw [(aux_eq_lem_16165 (mul_ne_zero h2 (pow_ne_zero _ h_step_16991)) (pow_ne_zero _ h_step_14704)).1,
      (aux_eq_lem_16165 h2 (pow_ne_zero _ h_step_16991)).1, (aux_eq_lem_16429 h_step_16991 4).1,
      (aux_eq_lem_16429 h_step_14704 2).1]
    push_cast; ring
  have h_step_52802 : aux_sym_9748 (S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 4 * L ^ 2) = 0 :=
    aux_eq_zero_lem_674 (aux_eq_zero_lem_674 (S.aux_sym_4058 2) (aux_eq_zero_lem_1926 h_step_32264 4)) (aux_eq_zero_lem_1926 h_step_31796 2)
  refine aux_eq_lem_6690 hX h_step_33655 ?_ (by rw [h_step_51372, h_step_52802])
  rw [h_step_5984, h_step_40477]
  push_cast at hlo hhi
  linarith

theorem le_of_valuation_derivation_lem_27 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (h_step_2799 : aux_sym_9970 D a)
    (hem : aux_sym w a < 1) (h_step_3470 : aux_sym_644 D w δ a) (hb : aux_sym_5 w a < w 2 * aux_sym w a ^ 8) :
    w (a 0) = w (a 1) ∧ w (a 2) = aux_sym_4 w a ∧ w (a 3) = aux_sym_4 w a ∧ w (lam D a) * aux_sym w a = aux_sym_2 D w a ∧
      w (aux_sym_68 D a 2 3) ≤ max (aux_sym w a ^ 6 * w (aux_sym_68 D a 0 1)) (aux_sym_5 w a * w (lam D a) * aux_sym_4 w a ^ 2) := by
  unfold aux_sym_644 at h_step_3470
  simp only [hem, ↓reduceIte] at h_step_3470
  have h_step_51003 := h_step_3470.1
  clear h_step_3470
  unfold aux_sym aux_sym_5 at hb ⊢
  unfold aux_sym at hem
  unfold aux_sym_2030 aux_sym aux_sym_2 at h_step_51003
  unfold aux_sym_2
  set N := aux_sym_4 w a with h_step_50861
  set T := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2) with h_step_53689
  have aux_sym_8036 := h_step_2799.ne
  have hle : ∀ i, w (a i) ≤ N := fun i => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (a i) := fun i => (Valuation.pos_iff w).2 (aux_sym_8036 i)
  have h_step_7190 : 0 < N := lt_of_lt_of_le (hpos 0) (hle 0)
  have aux_sym_6804 : N ≠ 0 := h_step_7190.ne'
  have h_step_54988 : max (w (a 0)) (w (a 1)) < N := (div_lt_one₀ h_step_7190).1 hem
  have hb' : w (aux_sym_246 a) < w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
    have h1 := (div_lt_iff₀ (pow_pos h_step_7190 8)).1 hb
    have e : w 2 * (max (w (a 0)) (w (a 1)) / N) ^ 8 * N ^ 8 =
        w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
      field_simp
    rwa [e] at h1
  have hB : w (aux_sym_246 a) < max (w (a 0)) (w (a 1)) ^ 8 :=
    lt_of_lt_of_le hb' (mul_le_of_le_one_left zero_le h2.le)
  have aux_sym_3145 : w (a 0) = w (a 1) := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have e : w (aux_sym_246 a) = w (a 1) ^ 8 := by
        unfold aux_sym_246
        rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at hB
      exact lt_irrefl _ hB
    · have e : w (aux_sym_246 a) = w (a 0) ^ 8 := by
        unfold aux_sym_246
        rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at hB
      exact lt_irrefl _ hB
  have hM : max (w (a 0)) (w (a 1)) = w (a 0) := by rw [aux_sym_3145, max_self]
  rw [hM] at hb' hB h_step_54988 h_step_51003 ⊢
  have heq : aux_sym_246 a = a 2 ^ 8 - a 3 ^ 8 := by
    unfold aux_sym_246
    linear_combination h_step_2799.eq
  have hBN : w (aux_sym_246 a) < N ^ 8 := lt_trans hB (pow_lt_pow_left₀ h_step_54988 zero_le (by norm_num))
  have h23 : w (a 2) = N ∧ w (a 3) = N := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (a i))
    have hi' : N = w (a i) := hi
    fin_cases i
    · change N = w (a 0) at hi'
      rw [hi'] at h_step_54988
      exact absurd h_step_54988 (lt_irrefl _)
    · change N = w (a 1) at hi'
      rw [hi', ← aux_sym_3145] at h_step_54988
      exact absurd h_step_54988 (lt_irrefl _)
    · change N = w (a 2) at hi'
      refine ⟨hi'.symm, ?_⟩
      by_contra h
      have hlt : w (a 3) < w (a 2) := hi' ▸ lt_of_le_of_ne (hle 3) h
      have e : w (aux_sym_246 a) = w (a 2) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
    · change N = w (a 3) at hi'
      refine ⟨?_, hi'.symm⟩
      by_contra h
      have hlt : w (a 2) < w (a 3) := hi' ▸ lt_of_le_of_ne (hle 2) h
      have e : w (aux_sym_246 a) = w (a 3) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
  have h_step_15702 : (2 : F) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hb'
    exact not_lt_zero hb'
  have h_step_21241 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h_step_15702
  have aux_sym_6653 := congrArg D h_step_2799.eq
  simp only [Derivation.leibniz_pow, map_add, smul_eq_mul, nsmul_eq_mul] at aux_sym_6653
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ h_step_21241
    linear_combination aux_sym_6653
  have hI : a 1 * a 2 ^ 7 * aux_sym_68 D a 2 3 = a 3 * a 0 ^ 7 * aux_sym_68 D a 0 1 - aux_sym_246 a * aux_sym_68 D a 3 1 := by
    unfold aux_sym_68 aux_sym_246
    linear_combination (a 1 * a 3) * hd - (a 1 * D (a 3)) * h_step_2799.eq
  have hc : 0 < w (a 0) * N ^ 7 := mul_pos (hpos 0) (pow_pos h_step_7190 7)
  have hw : w (aux_sym_68 D a 2 3) * (w (a 0) * N ^ 7) ≤
      max (N * w (a 0) ^ 7 * w (aux_sym_68 D a 0 1)) (w (aux_sym_246 a) * w (aux_sym_68 D a 3 1)) := by
    have h := Valuation.map_sub w (a 3 * a 0 ^ 7 * aux_sym_68 D a 0 1) (aux_sym_246 a * aux_sym_68 D a 3 1)
    rw [← hI] at h
    simp only [Valuation.map_mul, Valuation.map_pow, h23.1, h23.2, ← aux_sym_3145] at h
    rw [mul_comm]
    exact h
  have aux_sym_6910 : w (lam D a) = w (aux_sym_68 D a 3 1) / (w (a 0) * N) := by
    unfold lam
    rw [Valuation.map_div, Valuation.map_mul, ← aux_sym_3145, h23.2]
  have h_step_45803 : w (a 0) ≠ 0 := (hpos 0).ne'
  have h5 : w (aux_sym_68 D a 2 3) ≤ max ((w (a 0) / N) ^ 6 * w (aux_sym_68 D a 0 1))
      (w (aux_sym_246 a) / N ^ 8 * w (lam D a) * N ^ 2) := by
    have aux_sym_4936 : (w (a 0) / N) ^ 6 * w (aux_sym_68 D a 0 1) * (w (a 0) * N ^ 7) =
        N * w (a 0) ^ 7 * w (aux_sym_68 D a 0 1) := by
      field_simp
    have aux_sym_7699 : w (aux_sym_246 a) / N ^ 8 * w (lam D a) * N ^ 2 * (w (a 0) * N ^ 7) =
        w (aux_sym_246 a) * w (aux_sym_68 D a 3 1) := by
      rw [aux_sym_6910]
      field_simp
    rcases le_max_iff.1 hw with h | h
    · apply le_max_of_le_left
      rw [← mul_le_mul_iff_of_pos_right hc, aux_sym_4936]
      exact h
    · apply le_max_of_le_right
      rw [← mul_le_mul_iff_of_pos_right hc, aux_sym_7699]
      exact h
  have h_step_16533 : w (aux_sym_68 D a 3 1) ≤ T :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (3, 1))
  have h_step_16741 : w (aux_sym_68 D a 0 1) * N < w (a 0) * T := by
    have h := mul_lt_mul_of_pos_right h_step_51003 (pow_pos h_step_7190 3)
    have e1 : w (aux_sym_68 D a 0 1) / N ^ 2 * N ^ 3 = w (aux_sym_68 D a 0 1) * N := by
      field_simp
    have e2 : w (a 0) / N * (T / N ^ 2) * N ^ 3 = w (a 0) * T := by
      field_simp
    rwa [e1, e2] at h
  have h_step_54640 : w (aux_sym_68 D a 3 1) = T := by
    refine le_antisymm h_step_16533 ?_
    by_contra hlt
    rw [not_le] at hlt
    have h_step_41466 : 0 < T := lt_of_le_of_lt zero_le hlt
    have hanti : ∀ i j, w (aux_sym_68 D a j i) = w (aux_sym_68 D a i j) := by
      intro i j
      rw [show aux_sym_68 D a j i = -aux_sym_68 D a i j by unfold aux_sym_68; ring, Valuation.map_neg]
    have hdiag : ∀ i, w (aux_sym_68 D a i i) = 0 := by
      intro i
      rw [show aux_sym_68 D a i i = 0 by unfold aux_sym_68; ring, map_zero]
    have h_step_35336 : w (aux_sym_68 D a 0 1) < T := by
      have h : w (aux_sym_68 D a 0 1) * N < T * N := by
        refine lt_of_lt_of_le h_step_16741 ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hle 0) zero_le
      exact (mul_lt_mul_iff_of_pos_right h_step_7190).1 h
    have h_step_44721 : w (aux_sym_68 D a 1 3) < T := by
      rw [hanti]
      exact hlt
    have hUc : w (a 0) ^ 8 * T ≤ T * (w (a 0) * N ^ 7) := by
      have e : w (a 0) ^ 8 = w (a 0) * w (a 0) ^ 7 := by rw [← pow_succ']
      rw [mul_comm, e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (hle 0) 7) zero_le) zero_le
    have h_step_7347 : w (aux_sym_68 D a 2 3) < T := by
      have aux_sym_8118 : N * w (a 0) ^ 7 * w (aux_sym_68 D a 0 1) < w (a 0) ^ 8 * T := by
        calc N * w (a 0) ^ 7 * w (aux_sym_68 D a 0 1) = w (a 0) ^ 7 * (w (aux_sym_68 D a 0 1) * N) := by
              ac_rfl
          _ < w (a 0) ^ 7 * (w (a 0) * T) := mul_lt_mul_of_pos_left h_step_16741 (pow_pos (hpos 0) 7)
          _ = w (a 0) ^ 8 * T := by rw [← mul_assoc, ← pow_succ]
      have h31 : 0 < w (aux_sym_68 D a 3 1) := (Valuation.pos_iff w).2 (h_step_2799.aux_sym_8187 3 1 (by decide))
      have aux_sym_3777 : w (aux_sym_246 a) * w (aux_sym_68 D a 3 1) < w (a 0) ^ 8 * T :=
        mul_lt_mul hB h_step_16533 h31 zero_le
      have h : w (aux_sym_68 D a 2 3) * (w (a 0) * N ^ 7) < T * (w (a 0) * N ^ 7) :=
        lt_of_le_of_lt hw (max_lt (lt_of_lt_of_le aux_sym_8118 hUc) (lt_of_lt_of_le aux_sym_3777 hUc))
      exact (mul_lt_mul_iff_of_pos_right hc).1 h
    have h_step_13209 : w (aux_sym_68 D a 1 2) < T := by
      have rel : aux_sym_68 D a 1 2 * a 3 = -(aux_sym_68 D a 2 3 * a 1) - aux_sym_68 D a 3 1 * a 2 := by
        unfold aux_sym_68
        ring
      have h : w (aux_sym_68 D a 1 2) * N < T * N := by
        have e := congrArg w rel
        rw [Valuation.map_mul, h23.2] at e
        rw [e]
        apply Valuation.map_sub_lt
        · rw [Valuation.map_neg, Valuation.map_mul, ← aux_sym_3145]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h_step_7347 (hle 0) zero_le h_step_7190
        · rw [Valuation.map_mul, h23.1]
          exact mul_lt_mul_of_pos_right hlt h_step_7190
      exact (mul_lt_mul_iff_of_pos_right h_step_7190).1 h
    have h_step_9258 : w (aux_sym_68 D a 0 2) < T := by
      have rel : aux_sym_68 D a 0 2 * a 1 = aux_sym_68 D a 0 1 * a 2 + aux_sym_68 D a 1 2 * a 0 := by
        unfold aux_sym_68
        ring
      have h : w (aux_sym_68 D a 0 2) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← aux_sym_3145] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.1, mul_comm T]
          exact h_step_16741
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right h_step_13209 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have h_step_9583 : w (aux_sym_68 D a 0 3) < T := by
      have rel : aux_sym_68 D a 0 3 * a 1 = aux_sym_68 D a 0 1 * a 3 + aux_sym_68 D a 1 3 * a 0 := by
        unfold aux_sym_68
        ring
      have h : w (aux_sym_68 D a 0 3) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← aux_sym_3145] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.2, mul_comm T]
          exact h_step_16741
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right h_step_44721 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have aux_sym_3246 : ∀ q : Fin 4 × Fin 4, w (aux_sym_68 D a q.1 q.2) < T := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact h_step_35336 | exact h_step_9258 | exact h_step_9583 | exact h_step_13209 | exact h_step_44721 | exact h_step_7347 | exact hlt
        | (rw [hanti]; first | exact h_step_35336 | exact h_step_9258 | exact h_step_9583 | exact h_step_13209 | exact h_step_7347)
        | (rw [hdiag]; exact h_step_41466)
    have h : T < T :=
      (Finset.sup_lt_iff (s := Finset.univ) (lt_of_le_of_lt bot_le hlt)).2 (fun q _ => aux_sym_3246 q)
    exact lt_irrefl T h
  refine ⟨aux_sym_3145, h23.1, h23.2, ?_, h5⟩
  rw [aux_sym_6910, h_step_54640]
  field_simp

theorem aux_lt_lem_704 (t em aux_sym_2 aux_sym_2030 aux_sym_6281 nb X r wl : Γ) (ht : t < 1) (hem : em < 1) (h_step_16991 : em ≠ 0)
    (hep : aux_sym_2 ≠ 0) (hpn0 : aux_sym_2030 ≠ 0) (h_step_54353 : X ≠ 0) (hnb : nb < t ^ 2 * em ^ 8)
    (hpn : aux_sym_2030 < em * aux_sym_2) (hX : t * (em * aux_sym_2) ^ 2 < X)
    (aux_sym_4735 : aux_sym_2 * aux_sym_2030 ≤ t * X ∨ aux_sym_2 * aux_sym_2030 ≤ em ^ 7 * aux_sym_6281 ^ 2 ∨ aux_sym_2 * aux_sym_2030 ≤ nb * em * aux_sym_2 ^ 2)
    (aux_sym_2947 : aux_sym_6281 ^ 2 ≤ t * X ∨ aux_sym_6281 ^ 2 ≤ em * aux_sym_2 * aux_sym_2030)
    (hr : r ≤ em ^ 6 * aux_sym_2030 ∨ r ≤ nb * wl) (hwl : wl * em = aux_sym_2) :
    aux_sym_6281 * em * aux_sym_2 < X ∧ max aux_sym_2030 r * aux_sym_2 < X := by
  have h_step_55233 : 0 < X := zero_lt_iff.2 h_step_54353
  have hemp : 0 < em := zero_lt_iff.2 h_step_16991
  have h_step_37649 : 0 < aux_sym_2 := zero_lt_iff.2 hep
  have h_step_26865 : X * (t * (em * aux_sym_2) ^ 2) < X ^ 2 := by
    rw [pow_two X]; exact mul_lt_mul_of_pos_left hX h_step_55233
  have g1 : aux_sym_6281 * em * aux_sym_2 < X := by
    refine lt_of_not_ge fun h => ?_
    have hX2 : X ^ 2 ≤ aux_sym_6281 ^ 2 * (em * aux_sym_2) ^ 2 := by
      calc X ^ 2 ≤ (aux_sym_6281 * em * aux_sym_2) ^ 2 := pow_le_pow_left₀ zero_le h 2
        _ = aux_sym_6281 ^ 2 * (em * aux_sym_2) ^ 2 := by simp only [pow_two]; ac_rfl
    rcases aux_sym_2947 with h2 | h2
    · have : X ^ 2 ≤ X * (t * (em * aux_sym_2) ^ 2) :=
        calc X ^ 2 ≤ aux_sym_6281 ^ 2 * (em * aux_sym_2) ^ 2 := hX2
          _ ≤ (t * X) * (em * aux_sym_2) ^ 2 := mul_le_mul' h2 le_rfl
          _ = X * (t * (em * aux_sym_2) ^ 2) := by ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this h_step_26865)
    rcases aux_sym_4735 with h1 | h1 | h1
    · have : X ^ 2 ≤ X * (t * (em * aux_sym_2) ^ 2) :=
        calc X ^ 2 ≤ aux_sym_6281 ^ 2 * (em * aux_sym_2) ^ 2 := hX2
          _ ≤ (em * aux_sym_2 * aux_sym_2030) * (em * aux_sym_2) ^ 2 := mul_le_mul' h2 le_rfl
          _ = em * ((aux_sym_2 * aux_sym_2030) * (em * aux_sym_2) ^ 2) := by ac_rfl
          _ ≤ 1 * ((t * X) * (em * aux_sym_2) ^ 2) := mul_le_mul' hem.le (mul_le_mul' h1 le_rfl)
          _ = X * (t * (em * aux_sym_2) ^ 2) := by rw [one_mul]; ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this h_step_26865)
    · have hpos : 0 < aux_sym_2 * aux_sym_2030 := zero_lt_iff.2 (mul_ne_zero hep hpn0)
      have h_step_21241 : em ^ 8 < 1 := pow_lt_one₀ zero_le hem (by norm_num)
      have : aux_sym_2 * aux_sym_2030 < aux_sym_2 * aux_sym_2030 :=
        calc aux_sym_2 * aux_sym_2030 ≤ em ^ 7 * aux_sym_6281 ^ 2 := h1
          _ ≤ em ^ 7 * (em * aux_sym_2 * aux_sym_2030) := mul_le_mul' le_rfl h2
          _ = em ^ 8 * (aux_sym_2 * aux_sym_2030) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < 1 * (aux_sym_2 * aux_sym_2030) := mul_lt_mul_of_pos_right h_step_21241 hpos
          _ = aux_sym_2 * aux_sym_2030 := one_mul _
      exact lt_irrefl _ this
    · have hp : aux_sym_2030 ≤ nb * em * aux_sym_2 := by
        refine le_of_mul_le_mul_left ?_ h_step_37649
        calc aux_sym_2 * aux_sym_2030 ≤ nb * em * aux_sym_2 ^ 2 := h1
          _ = aux_sym_2 * (nb * em * aux_sym_2) := by simp only [pow_two]; ac_rfl
      have hY : 0 < (em * aux_sym_2) ^ 4 := pow_pos (mul_pos hemp h_step_37649) 4
      have : X ^ 2 < X ^ 2 :=
        calc X ^ 2 ≤ aux_sym_6281 ^ 2 * (em * aux_sym_2) ^ 2 := hX2
          _ ≤ (em * aux_sym_2 * aux_sym_2030) * (em * aux_sym_2) ^ 2 := mul_le_mul' h2 le_rfl
          _ ≤ (em * aux_sym_2 * (nb * em * aux_sym_2)) * (em * aux_sym_2) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl
          _ = nb * (em * aux_sym_2) ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < (t ^ 2 * em ^ 8) * (em * aux_sym_2) ^ 4 := mul_lt_mul_of_pos_right hnb hY
          _ ≤ (t ^ 2 * 1) * (em * aux_sym_2) ^ 4 :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_one' hem.le 8)) le_rfl
          _ = (t * (em * aux_sym_2) ^ 2) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
          _ < X ^ 2 := pow_lt_pow_left₀ hX zero_le two_ne_zero
      exact lt_irrefl _ this
  have g2 : aux_sym_2030 * aux_sym_2 < X := by
    refine lt_of_not_ge fun h => ?_
    rcases aux_sym_4735 with h1 | h1 | h1
    · have : X < X :=
        calc X ≤ aux_sym_2030 * aux_sym_2 := h
          _ = aux_sym_2 * aux_sym_2030 := mul_comm _ _
          _ ≤ t * X := h1
          _ < 1 * X := mul_lt_mul_of_pos_right ht h_step_55233
          _ = X := one_mul X
      exact lt_irrefl _ this
    · have hg : (aux_sym_6281 * em * aux_sym_2) ^ 2 < X ^ 2 := pow_lt_pow_left₀ g1 zero_le two_ne_zero
      have h7 : 0 < em ^ 7 := pow_pos hemp 7
      have : X * (em * aux_sym_2) ^ 2 < X * (em * aux_sym_2) ^ 2 :=
        calc X * (em * aux_sym_2) ^ 2 ≤ (aux_sym_2 * aux_sym_2030) * (em * aux_sym_2) ^ 2 :=
            mul_le_mul' (by rwa [mul_comm]) le_rfl
          _ ≤ (em ^ 7 * aux_sym_6281 ^ 2) * (em * aux_sym_2) ^ 2 := mul_le_mul' h1 le_rfl
          _ = em ^ 7 * (aux_sym_6281 * em * aux_sym_2) ^ 2 := by simp only [pow_two]; ac_rfl
          _ < em ^ 7 * X ^ 2 := mul_lt_mul_of_pos_left hg h7
          _ = X * (em ^ 7 * X) := by simp only [pow_two]; ac_rfl
          _ ≤ X * (em ^ 7 * (aux_sym_2030 * aux_sym_2)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
          _ ≤ X * (em ^ 7 * (em * aux_sym_2 * aux_sym_2)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hpn.le le_rfl))
          _ = X * ((em * aux_sym_2) ^ 2 * em ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ X * ((em * aux_sym_2) ^ 2 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_one' hem.le 6))
          _ = X * (em * aux_sym_2) ^ 2 := by rw [mul_one]
      exact lt_irrefl _ this
    · have hq : 0 < em * aux_sym_2 ^ 2 := mul_pos hemp (pow_pos h_step_37649 2)
      have : X < X :=
        calc X ≤ aux_sym_2030 * aux_sym_2 := h
          _ = aux_sym_2 * aux_sym_2030 := mul_comm _ _
          _ ≤ nb * em * aux_sym_2 ^ 2 := h1
          _ = nb * (em * aux_sym_2 ^ 2) := mul_assoc _ _ _
          _ < (t ^ 2 * em ^ 8) * (em * aux_sym_2 ^ 2) := mul_lt_mul_of_pos_right hnb hq
          _ = t * (em * aux_sym_2) ^ 2 * (t * em ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ t * (em * aux_sym_2) ^ 2 * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 7))
          _ = t * (em * aux_sym_2) ^ 2 := by rw [mul_one, mul_one]
          _ < X := hX
      exact lt_irrefl _ this
  refine ⟨g1, ?_⟩
  rcases le_total aux_sym_2030 r with hpr | hpr
  · rw [max_eq_right hpr]
    rcases hr with h3 | h3
    · calc r * aux_sym_2 ≤ (em ^ 6 * aux_sym_2030) * aux_sym_2 := mul_le_mul' h3 le_rfl
        _ ≤ (1 * aux_sym_2030) * aux_sym_2 := mul_le_mul' (mul_le_mul' (pow_le_one' hem.le 6) le_rfl) le_rfl
        _ = aux_sym_2030 * aux_sym_2 := by rw [one_mul]
        _ < X := g2
    · refine lt_of_mul_lt_mul_left (a := em) ?_ zero_le
      calc em * (r * aux_sym_2) ≤ em * (nb * wl * aux_sym_2) := mul_le_mul' le_rfl (mul_le_mul' h3 le_rfl)
        _ = nb * aux_sym_2 * (wl * em) := by ac_rfl
        _ = nb * aux_sym_2 ^ 2 := by rw [hwl, pow_two, mul_assoc]
        _ < (t ^ 2 * em ^ 8) * aux_sym_2 ^ 2 := mul_lt_mul_of_pos_right hnb (pow_pos h_step_37649 2)
        _ = em * (t * (em * aux_sym_2) ^ 2) * (t * em ^ 5) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ em * (t * (em * aux_sym_2) ^ 2) * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 5))
        _ = em * (t * (em * aux_sym_2) ^ 2) := by rw [mul_one, mul_one]
        _ < em * X := mul_lt_mul_of_pos_left hX hemp
  · rw [max_eq_left hpr]; exact g2

theorem aux_le_lem_6067 (x aux_sym_2778 y2 h_step_28263 u v1 v2 v3 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 (max v2 v3))
    (hu : u = x * c) (h1 : v1 ≤ aux_sym_2778 * c) (h2 : v2 = y2 * c) (h3 : v3 = h_step_28263 * c) :
    x ≤ aux_sym_2778 ∨ x ≤ y2 ∨ x ≤ h_step_28263 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  rcases le_max_iff.1 h' with h'' | h''
  · exact Or.inr (Or.inl (le_of_mul_le_mul_right (hu ▸ h2 ▸ h'') hcp))
  · exact Or.inr (Or.inr (le_of_mul_le_mul_right (hu ▸ h3 ▸ h'') hcp))

theorem aux_le_lem_6901 (x aux_sym_2778 y2 u v1 v2 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 v2)
    (hu : u = x * c) (h1 : v1 ≤ aux_sym_2778 * c) (h2 : v2 = y2 * c) : x ≤ aux_sym_2778 ∨ x ≤ y2 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  · exact Or.inr (le_of_mul_le_mul_right (hu ▸ h2 ▸ h') hcp)

theorem eq_of_derivation_lem_640 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : aux_sym_3 D δ (aux_sym_648 a) 0 = aux_sym_3 D δ a 2 := by
  unfold aux_sym_3
  congr 1
  simp [aux_sym_14, Matrix.det_fin_three, aux_sym_648, Fin.succAbove]
  ring

theorem lt_of_valuation_derivation_lem_56 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (h_step_2799 : aux_sym_9970 D a)
    (hem : aux_sym w a < 1) (h_step_3470 : aux_sym_644 D w δ a) (hn : aux_sym_7087 w a) (hX : X ≠ 0)
    (hz : aux_sym_2658 D w δ a = X ^ 2) (h_step_47722 : ¬ aux_sym_2658 D w δ a ≤ (w 2 * (aux_sym w a * aux_sym_2 D w a) ^ 2) ^ 2)
    (h_step_33569 : finsetDef_69 D w δ a ≤ w 2 * X) :
    aux_sym_6281 D w δ a 2 * aux_sym w a * aux_sym_2 D w a < X ∧ aux_sym_6 D w a * aux_sym_2 D w a < X := by
  have hw0 : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (h_step_2799.ne i)
  have hle : ∀ i, w (a i) ≤ aux_sym_4 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have aux_sym_6804 : aux_sym_4 w a ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hw0 0 (le_antisymm h0 zero_le)
  have h_step_16365 : 0 < aux_sym_4 w a := zero_lt_iff.2 aux_sym_6804
  have hmax : max (w (a 0)) (w (a 1)) < aux_sym_4 w a := by
    have h := hem
    rw [aux_sym, div_lt_iff₀ h_step_16365, one_mul] at h
    exact h
  have aux_sym_9897 : aux_sym_43 w a = aux_sym w a := by
    have h23 : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      have key : ∀ i, w (a i) ≤ max (w (a 0)) (w (a 1)) := by
        intro i
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
        · exact (le_max_left _ _).trans hc'.le
        · exact (le_max_right _ _).trans hc'.le
      exact absurd (Finset.sup_le fun i _ => key i) (not_le.2 hmax)
    rw [aux_sym_43, aux_sym, min_eq_left h23]
  have aux_sym_4785 : w (4 : F) = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, pow_two]
  have hnb : aux_sym_5 w a < w 2 ^ 2 * aux_sym w a ^ 8 := by
    have h := hn
    rw [aux_sym_7087, aux_sym_9897, aux_sym_4785] at h
    exact h
  have hb : aux_sym_5 w a < w 2 * aux_sym w a ^ 8 :=
    hnb.trans_le (mul_le_mul' (by rw [pow_two]; exact mul_le_of_le_one_right' h2.le) le_rfl)
  obtain ⟨aux_sym_3145, h_step_16116, h_step_5069, aux_sym_6910, h23⟩ := le_of_valuation_derivation_lem_27 K F D w δ a h2 h_step_2799 hem h_step_3470 hb
  have hP : w (aux_sym_68 D a 0 1) = aux_sym_2030 D w a * aux_sym_4 w a ^ 2 := by
    rw [aux_sym_2030, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
  have hM : w (aux_sym_3 D δ a 2) = aux_sym_6281 D w δ a 2 * aux_sym_4 w a ^ 3 := by
    rw [aux_sym_6281, div_mul_cancel₀ _ (pow_ne_zero 3 aux_sym_6804)]
  have hB : w (aux_sym_246 a) = aux_sym_5 w a * aux_sym_4 w a ^ 8 := by
    rw [aux_sym_5, div_mul_cancel₀ _ (pow_ne_zero 8 aux_sym_6804)]
  have hA : w (a 0) = aux_sym w a * aux_sym_4 w a := by
    rw [aux_sym, ← aux_sym_3145, max_self, div_mul_cancel₀ _ aux_sym_6804]
  have hA1 : w (a 1) = aux_sym w a * aux_sym_4 w a := aux_sym_3145 ▸ hA
  have h_step_16991 : aux_sym w a ≠ 0 := by
    intro h
    have h' := hA
    rw [h, zero_mul] at h'
    exact hw0 0 h'
  have hQ : w (aux_sym_68 D a 3 1) = aux_sym_2 D w a * aux_sym_4 w a ^ 2 := by
    have aux_sym_8036 : aux_sym w a * aux_sym_4 w a * aux_sym_4 w a ≠ 0 := mul_ne_zero (mul_ne_zero h_step_16991 aux_sym_6804) aux_sym_6804
    rw [← aux_sym_6910, lam, map_div₀, map_mul, hA1, h_step_5069]
    calc w (aux_sym_68 D a 3 1)
        = w (aux_sym_68 D a 3 1) / (aux_sym w a * aux_sym_4 w a * aux_sym_4 w a) * (aux_sym w a * aux_sym_4 w a * aux_sym_4 w a) :=
          (div_mul_cancel₀ _ aux_sym_8036).symm
      _ = w (aux_sym_68 D a 3 1) / (aux_sym w a * aux_sym_4 w a * aux_sym_4 w a) * aux_sym w a * aux_sym_4 w a ^ 2 := by
          rw [pow_two]; ac_rfl
  have h_step_20981 : aux_sym_2 D w a ≠ 0 := by
    intro h
    have h' := hQ
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (h_step_2799.aux_sym_8187 3 1 (by decide)) h'
  have hpn0 : aux_sym_2030 D w a ≠ 0 := by
    intro h
    have h' := hP
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (h_step_2799.aux_sym_8187 0 1 (by decide)) h'
  have h_step_17129 := h_step_3470
  rw [aux_sym_644, if_pos hem] at h_step_17129
  have h_step_37235 : w 2 * (aux_sym w a * aux_sym_2 D w a) ^ 2 < X := by
    rw [hz] at h_step_47722
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_not_ge h_step_47722)
  have h_step_9254 : w (a 0) ≠ aux_sym_4 w a := fun h => (ne_of_lt hmax) (by rw [← aux_sym_3145, max_self, h])
  have h_step_6591 : aux_sym_8363 D w δ a ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k a)) (Finset.mem_univ 0)) h_step_33569
  rw [aux_sym_8363, if_neg h_step_9254, if_pos h_step_16116] at h_step_6591
  have h_step_46373 : auxDef_6083 D δ a * a 2 ^ 14 = a 0 ^ 7 * aux_sym_3 D δ a 2 ^ 2 +
      aux_sym_68 D a 1 3 * (a 2 ^ 8 * a 3 * aux_sym_68 D a 0 1 + aux_sym_246 a * a 0 * aux_sym_68 D a 1 3) := by
    rw [auxDef_6083, div_mul_cancel₀ _ (pow_ne_zero 14 (h_step_2799.ne 2))]
  have aux_sym_10464 : aux_sym_68 D a 1 3 * (a 2 ^ 8 * a 3 * aux_sym_68 D a 0 1) = auxDef_6083 D δ a * a 2 ^ 14 -
      (a 0 ^ 7 * aux_sym_3 D δ a 2 ^ 2 + aux_sym_68 D a 1 3 * (aux_sym_246 a * a 0 * aux_sym_68 D a 1 3)) := by
    rw [h_step_46373]; ring
  have h_step_39048 : w (aux_sym_68 D a 1 3) = w (aux_sym_68 D a 3 1) := by
    rw [show aux_sym_68 D a 1 3 = -aux_sym_68 D a 3 1 by simp only [aux_sym_68]; ring, Valuation.map_neg]
  have h_step_23807 : w (aux_sym_68 D a 1 3 * (a 2 ^ 8 * a 3 * aux_sym_68 D a 0 1)) ≤ max (w (auxDef_6083 D δ a * a 2 ^ 14))
      (max (w (a 0 ^ 7 * aux_sym_3 D δ a 2 ^ 2)) (w (aux_sym_68 D a 1 3 * (aux_sym_246 a * a 0 * aux_sym_68 D a 1 3)))) := by
    rw [aux_sym_10464]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl (Valuation.map_add _ _ _))
  have aux_sym_4735 := aux_le_lem_6067 (aux_sym_2 D w a * aux_sym_2030 D w a) (w 2 * X) (aux_sym w a ^ 7 * aux_sym_6281 D w δ a 2 ^ 2)
    (aux_sym_5 w a * aux_sym w a * aux_sym_2 D w a ^ 2) _ _ _ _ (aux_sym_4 w a ^ 13) (pow_ne_zero 13 aux_sym_6804) h_step_23807
    (by simp only [map_mul, map_pow, h_step_39048, hQ, h_step_16116, h_step_5069, hP]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (auxDef_6083 D δ a * a 2 ^ 14) = aux_sym_4 w a * w (auxDef_6083 D δ a) * aux_sym_4 w a ^ 13 := by
            rw [map_mul, map_pow, h_step_16116]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * aux_sym_4 w a ^ 13 := mul_le_mul' h_step_6591 le_rfl)
    (by simp only [map_mul, map_pow, hA, hM]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by simp only [map_mul, h_step_39048, hQ, hB, hA]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have h_step_55367 : aux_sym_4 w (aux_sym_648 a) = aux_sym_4 w a := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i
      · exact hle 2
      · exact hle 3
      · exact hle 0
      · exact hle 1
    · rw [← h_step_16116]
      exact Finset.le_sup (f := fun i => w (aux_sym_648 a i)) (Finset.mem_univ 0)
  have h_step_41101 : aux_sym_8363 D w δ (aux_sym_648 a) ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k a)) (Finset.mem_univ 2)) h_step_33569
  rw [aux_sym_8363, h_step_55367, if_pos (show w (aux_sym_648 a 0) = aux_sym_4 w a from h_step_16116)] at h_step_41101
  have h_step_4786 : aux_decl_519 D δ (aux_sym_648 a) * a 2 ^ 7 =
      aux_sym_3 D δ a 2 ^ 2 + a 3 * a 0 * aux_sym_68 D a 3 1 * aux_sym_68 D a 0 1 := by
    have h_step_28134 : aux_sym_68 D (aux_sym_648 a) 1 3 = aux_sym_68 D a 3 1 := rfl
    have h_step_23490 : aux_sym_68 D (aux_sym_648 a) 2 3 = aux_sym_68 D a 0 1 := rfl
    have e0 : aux_sym_648 a 0 = a 2 := rfl
    have e1 : aux_sym_648 a 1 = a 3 := rfl
    have e2 : aux_sym_648 a 2 = a 0 := rfl
    rw [aux_decl_519, h_step_28134, h_step_23490, e0, e1, e2, eq_of_derivation_lem_640, div_mul_cancel₀ _ (pow_ne_zero 7 (h_step_2799.ne 2))]
  have h_step_33840 : w (aux_sym_3 D δ a 2 ^ 2) ≤
      max (w (aux_decl_519 D δ (aux_sym_648 a) * a 2 ^ 7)) (w (a 3 * a 0 * aux_sym_68 D a 3 1 * aux_sym_68 D a 0 1)) := by
    rw [show aux_sym_3 D δ a 2 ^ 2 = aux_decl_519 D δ (aux_sym_648 a) * a 2 ^ 7 - a 3 * a 0 * aux_sym_68 D a 3 1 * aux_sym_68 D a 0 1
      by rw [h_step_4786]; ring]
    exact Valuation.map_sub _ _ _
  have aux_sym_2947 := aux_le_lem_6901 (aux_sym_6281 D w δ a 2 ^ 2) (w 2 * X) (aux_sym w a * aux_sym_2 D w a * aux_sym_2030 D w a) _ _ _
    (aux_sym_4 w a ^ 6) (pow_ne_zero 6 aux_sym_6804) h_step_33840
    (by simp only [map_pow, hM]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (aux_decl_519 D δ (aux_sym_648 a) * a 2 ^ 7) = aux_sym_4 w a * w (aux_decl_519 D δ (aux_sym_648 a)) * aux_sym_4 w a ^ 6 := by
            rw [map_mul, map_pow, h_step_16116]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * aux_sym_4 w a ^ 6 := mul_le_mul' h_step_41101 le_rfl)
    (by simp only [map_mul, h_step_5069, hA, hQ, hP]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hr := aux_le_lem_6901 (w (aux_sym_68 D a 2 3) / aux_sym_4 w a ^ 2) (aux_sym w a ^ 6 * aux_sym_2030 D w a)
    (aux_sym_5 w a * w (lam D a)) _ _ _ (aux_sym_4 w a ^ 2) (pow_ne_zero 2 aux_sym_6804) h23
    (div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)).symm
    (by rw [hP, mul_assoc])
    rfl
  obtain ⟨g1, g2⟩ := aux_lt_lem_704 (w 2) (aux_sym w a) (aux_sym_2 D w a) (aux_sym_2030 D w a) (aux_sym_6281 D w δ a 2) (aux_sym_5 w a)
    X (w (aux_sym_68 D a 2 3) / aux_sym_4 w a ^ 2) (w (lam D a)) h2 hem h_step_16991 h_step_20981 hpn0 hX hnb h_step_17129.1 h_step_37235
    aux_sym_4735 aux_sym_2947 hr aux_sym_6910
  refine ⟨g1, lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) g2⟩
  rw [aux_sym_6]
  rcases le_total (w (aux_sym_68 D a 0 1)) (w (aux_sym_68 D a 2 3)) with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h, aux_sym_2030]; exact le_max_left _ _

theorem le_of_valuation_lem_410 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (g : F) : w (δ (g ^ 2) - 2 * g * δ g) ≤ w 2 * w g ^ 2 := by
  have hm := hap.mul g g
  simp only [Nat.cast_ofNat] at hm
  have e : δ (g ^ 2) - 2 * g * δ g = δ (g * g) - g * δ g - g * δ g := by rw [sq]; ring
  rw [e, sq (w g)]
  exact hm

theorem le_of_valuation_lem_367 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : w 2 < 1) (h : F) : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have t1 := le_of_valuation_lem_410 w δ hap (h ^ 4)
  have t2 := le_of_valuation_lem_410 w δ hap (h ^ 2)
  have aux_sym_9222 := le_of_valuation_lem_410 w δ hap h
  have e1 : (h ^ 4) ^ 2 = h ^ 8 := by ring
  have e2 : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [e1] at t1
  rw [e2] at t2
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - 2 * h ^ 4 * δ (h ^ 4)) +
      (2 * h ^ 4) * (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2)) +
      (4 * h ^ 6) * (δ (h ^ 2) - 2 * h * δ h) := by ring
  have aux_sym_5848 : w 2 ≤ 1 := h2.le
  have h_step_18870 : w (4 : F) = w 2 * w 2 := by
    rw [← map_mul]; norm_num
  rw [e]
  refine le_trans (w.map_add _ _) (max_le (le_trans (w.map_add _ _) (max_le ?_ ?_)) ?_)
  · calc _ ≤ _ := t1
      _ = w 2 * w h ^ 8 := by rw [map_pow, ← pow_mul]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2))
        ≤ w 2 * w h ^ 4 * (w 2 * (w h ^ 2) ^ 2) := by
          rw [map_pow] at t2; exact mul_le_mul_right t2 _
      _ = w 2 * (w 2 * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := mul_le_mul_right (mul_le_mul_left aux_sym_5848 _) _
      _ = w 2 * w h ^ 8 := by rw [one_mul]
  · rw [map_mul, map_mul, map_pow, h_step_18870]
    calc w 2 * w 2 * w h ^ 6 * w (δ (h ^ 2) - 2 * h * δ h)
        ≤ w 2 * w 2 * w h ^ 6 * (w 2 * w h ^ 2) := mul_le_mul_right aux_sym_9222 _
      _ = w 2 * ((w 2 * w 2) * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := by
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          calc w 2 * w 2 ≤ 1 * 1 := mul_le_mul' aux_sym_5848 aux_sym_5848
            _ = 1 := one_mul 1
      _ = w 2 * w h ^ 8 := by rw [one_mul]

theorem aux_lem_15590 {F : Type} [Field F] (A h G dA aux_sym_1602 x y u v z : F) (hh : h ≠ 0)
    (hG : G ≠ 0) (h_step_53698 : aux_sym_1602 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * G / 2 * (aux_sym_1602 / h) *
        ((u * aux_sym_1602 - y * (8 * h ^ 7 * aux_sym_1602 * G + h ^ 8 * (8 * A ^ 7 * dA))) / (h ^ 8 * G * h)) -
      h ^ 4 * (aux_sym_1602 / h) ^ 2 * (A ^ 8 * (4 * ((x * aux_sym_1602 - y * dA) / (A * h)) / (aux_sym_1602 / h)) + A ^ 4 - 1) =
    h ^ 4 * (aux_sym_1602 / h) ^ 2 * ((z / 2 - 4 * A ^ 7 * x - (A ^ 4 - 1)) +
      ((u - h ^ 8 * z - G * v) + G * (v - 8 * h ^ 7 * y)) / (2 * h ^ 8)) := by
  field_simp
  ring

theorem le_of_valuation_derivation_lem_60 (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h_step_2799 : aux_sym_9970 D a) (hA : w (a 0 / a 1 - 1) < 1) :
    w (aux_sym_2142 D δ a - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) ≤
      w ((a 1 / a 3) ^ 4 * lam D a ^ 2) *
        max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) := by
  obtain ⟨-, aux_sym_8036, hoff, h_step_27897⟩ := h_step_2799
  have ha0 := aux_sym_8036 0
  have aux_sym_4153 := aux_sym_8036 1
  have aux_sym_8664 := aux_sym_8036 3
  have h_step_15702 : (2 : F) ≠ 0 := two_ne_zero
  have hR' := hR (a 0 / a 1) hA
  set A := a 0 / a 1 with h_step_53407
  set h := a 1 / a 3 with h_step_41166
  have hh : h ≠ 0 := div_ne_zero aux_sym_4153 aux_sym_8664
  have hG : A ^ 8 - 1 ≠ 0 := by
    rw [h_step_53407, div_pow, sub_ne_zero, Ne, div_eq_one_iff_eq (pow_ne_zero _ aux_sym_4153)]
    exact hoff.1
  have e1 : a 1 = h * a 3 := by rw [h_step_41166]; field_simp
  have hD1 : D (a 1) = h * D (a 3) + a 3 * D h := by
    conv_lhs => rw [e1]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hl : lam D a = D h / h := by
    simp only [lam, aux_sym_68]
    rw [hD1, e1]
    field_simp
    ring
  have h_step_17229 : lam D a ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (h_step_27897 3 1 (by decide)) (mul_ne_zero aux_sym_4153 aux_sym_8664)
  have h_step_53698 : D h ≠ 0 := by
    intro h0
    rw [hl, h0, zero_div] at h_step_17229
    exact h_step_17229 rfl
  have hbe : aux_sym_246 a / a 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
    simp only [aux_sym_246, h_step_53407, h_step_41166]
    field_simp
  have h_step_43565 : aux_sym_246 a / (2 * a 1 ^ 4 * a 3 ^ 4) = h ^ 4 * (A ^ 8 - 1) / 2 := by
    simp only [aux_sym_246, h_step_53407, h_step_41166]
    field_simp
  have h_step_20143 : aux_sym_2142 D δ a = aux_sym_246 a / (2 * a 1 ^ 4 * a 3 ^ 4) * lam D a *
      symbol D δ (h ^ 8 * (A ^ 8 - 1)) h := by
    simp only [aux_sym_2142]
    rw [hbe]
    ring
  have h_step_30293 : D (h ^ 8 * (A ^ 8 - 1)) =
      8 * h ^ 7 * D h * (A ^ 8 - 1) + h ^ 8 * (8 * A ^ 7 * D A) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have key : aux_sym_2142 D δ a - h ^ 4 * lam D a ^ 2 *
      (A ^ 8 * (4 * symbol D δ A h / lam D a) + A ^ 4 - 1) =
      h ^ 4 * lam D a ^ 2 * ((δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) +
        ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
          (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) / (2 * h ^ 8)) := by
    rw [h_step_20143, h_step_43565, hl]
    simp only [symbol]
    rw [h_step_30293]
    exact aux_lem_15590 A h (A ^ 8 - 1) (D A) (D h) (δ A) (δ h) (δ (h ^ 8 * (A ^ 8 - 1)))
      (δ (h ^ 8)) (δ (A ^ 8 - 1)) hh hG h_step_53698 h_step_15702
  rw [key, map_mul (w) (h ^ 4 * lam D a ^ 2)]
  refine mul_le_mul_right ?_ _
  refine le_trans (w.map_add _ _) (max_le hR' ?_)
  have hP := hap.mul (h ^ 8) (A ^ 8 - 1)
  simp only [Nat.cast_ofNat] at hP
  have hQ := le_of_valuation_lem_367 w δ hap h2 h
  have hN : w ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
      (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
    refine le_trans (w.map_add _ _) (max_le ?_ ?_)
    · calc _ ≤ _ := hP
        _ = w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
          simp only [mul_comm, mul_left_comm]
    · rw [map_mul, map_pow (w) h 8]
      exact mul_le_mul_right hQ _
  have hpos : (0 : Γ) < w (2 * h ^ 8) :=
    (Valuation.pos_iff w).2 (mul_ne_zero h_step_15702 (pow_ne_zero _ hh))
  rw [map_div₀, div_le_iff₀ hpos]
  calc _ ≤ _ := hN
    _ = w (A ^ 8 - 1) * w (2 * h ^ 8) := by rw [map_mul (w) 2]
    _ ≤ max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1))) * w (2 * h ^ 8) :=
      mul_le_mul_left (le_max_of_le_right (le_max_right _ _)) _

theorem le_of_valuation_lem_249 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y) / (x / y) - (δ x / x - δ y / y)) ≤ w 2 := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  simp only [Nat.cast_ofNat] at h
  have he : δ (x / y) / (x / y) - (δ x / x - δ y / y) =
      -(δ x - x / y * δ y - y * δ (x / y)) * x⁻¹ := by
    field_simp
    ring
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [he, map_mul, Valuation.map_neg, map_inv₀]
  calc w (δ x - x / y * δ y - y * δ (x / y)) * (w x)⁻¹ ≤ w 2 * (w (x / y) * w y) * (w x)⁻¹ :=
        mul_le_mul_of_nonneg_right h zero_le
    _ = w 2 := by rw [← map_mul, div_mul_cancel₀ x hy, mul_assoc, mul_inv_cancel₀ hwx, mul_one]

theorem of_derivation_lem_130 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    aux_sym_3 D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) =
      4 * (a 0 * a 1 * a 3) * (D (a 0 / a 1) / (a 0 / a 1) *
        -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) := by
  have e0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have e1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have e2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [aux_sym_3, aux_sym_14, symbol, lam, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, e0, e1, e2,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
    Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_64 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (hap : aux_sym_49 2 w δ) (h_step_2799 : aux_sym_9970 D a) :
    w (aux_sym_3 D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) ≤
      w 8 * (w (a 0 * a 1 * a 3) * max (w (D (a 0 / a 1) / (a 0 / a 1))) (w (lam D a))) := by
  have h0 := h_step_2799.ne 0
  have h1 := h_step_2799.ne 1
  have h3 := h_step_2799.ne 3
  rw [of_derivation_lem_130 D δ a h0 h1 h3]
  have hp := le_of_valuation_lem_249 w δ hap (a 0) (a 1) h0 h1
  have hq := le_of_valuation_lem_249 w δ hap (a 1) (a 3) h1 h3
  have h_step_21241 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  set U := D (a 0 / a 1) / (a 0 / a 1)
  set M := max (w U) (w (lam D a))
  have hS : w (U * -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
      lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) ≤ w 2 * M := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg]
      calc w U * w (δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3))
          ≤ w U * w 2 := mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 * w U := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
    · rw [map_mul]
      calc w (lam D a) * w (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))
          ≤ w (lam D a) * w 2 := mul_le_mul_of_nonneg_left hp zero_le
        _ = w 2 * w (lam D a) := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
  rw [map_mul, map_mul]
  calc w 4 * w (a 0 * a 1 * a 3) * w (U * -(δ (a 1 / a 3) / (a 1 / a 3) -
        (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1)))
      ≤ w 4 * w (a 0 * a 1 * a 3) * (w 2 * M) := mul_le_mul_of_nonneg_left hS zero_le
    _ = w 8 * (w (a 0 * a 1 * a 3) * M) := by rw [h_step_21241]; ac_rfl

theorem eq_of_valuation_derivation_lem_52 (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h_step_2799 : aux_sym_9970 D a) (hem : aux_sym w a < 1) (h_step_3470 : aux_sym_644 D w δ a) (hn : aux_sym_7087 w a)
    (hz : aux_sym_2658 D w δ a = X ^ 2) (h_step_47722 : ¬ aux_sym_2658 D w δ a ≤ (w 2 * (aux_sym w a * aux_sym_2 D w a) ^ 2) ^ 2)
    (h_step_7003 : aux_sym_6 D w a * aux_sym_2 D w a < X) :
    aux_sym_6281 D w δ a 2 * aux_sym w a * aux_sym_2 D w a = X := by
  have aux_sym_8036 := h_step_2799.ne
  have aux_sym_6589 : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hn1 := aux_sym_8036 1
  have hn3 := aux_sym_8036 3
  have aux_sym_1930 := aux_sym_8036 0
  have aux_sym_6910 : lam D a ≠ 0 :=
    div_ne_zero (h_step_2799.aux_sym_8187 3 1 (by decide)) (mul_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
  have hle : ∀ i, w (a i) ≤ aux_sym_4 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have aux_sym_6804 : 0 < aux_sym_4 w a := lt_of_lt_of_le (aux_sym_6589 _ (aux_sym_8036 0)) (hle 0)
  have hMN : max (w (a 0)) (w (a 1)) < aux_sym_4 w a := by
    have h := hem
    unfold aux_sym at h
    rwa [div_lt_iff₀ aux_sym_6804, one_mul] at h
  have h_step_14646 : max (w (a 2)) (w (a 3)) = aux_sym_4 w a := by
    apply le_antisymm (max_le (hle 2) (hle 3))
    have h : aux_sym_4 w a ≤ max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
      apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [le_max_iff]
    rcases le_or_gt (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h' | h'
    · exact h.trans (max_le h' le_rfl)
    · exact absurd (h.trans (max_le le_rfl h'.le)) (not_le.2 hMN)
  have aux_sym_9897 : aux_sym_43 w a = aux_sym w a := by
    unfold aux_sym_43 aux_sym
    rw [h_step_14646, min_eq_left (le_of_lt hMN)]
  have h_step_55853 : aux_sym_5 w a < w 4 * aux_sym w a ^ 8 := by
    have h := hn
    unfold aux_sym_7087 at h
    rwa [aux_sym_9897] at h
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h2.le
  have h_step_22870 : w 4 < 1 := lt_of_le_of_lt h42 h2
  have h_step_21241 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_of_le_one_right zero_le h_step_22870.le
  have hb : aux_sym_5 w a < w 2 * aux_sym w a ^ 8 :=
    lt_of_lt_of_le h_step_55853 (mul_le_mul_of_nonneg_right h42 zero_le)
  obtain ⟨aux_sym_3145, -, h3, hl, -⟩ := le_of_valuation_derivation_lem_27 K F D w δ a h2 h_step_2799 hem h_step_3470 hb
  have hM : max (w (a 0)) (w (a 1)) = w (a 1) := by rw [aux_sym_3145, max_self]
  have h_step_7172 : aux_sym w a = w (a 1 / a 3) := by unfold aux_sym; rw [hM, map_div₀, h3]
  have hP : aux_sym_2 D w a = w (lam D a * (a 1 / a 3)) := by rw [← hl, h_step_7172, map_mul]
  have hr0 : 0 < w (a 1 / a 3) := aux_sym_6589 _ (div_ne_zero hn1 hn3)
  have h_step_16991 : 0 < aux_sym w a := by rw [h_step_7172]; exact hr0
  have h_step_25076 : (w 2 * (aux_sym w a * aux_sym_2 D w a) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.1 h_step_47722
  have h_step_19622 : w 2 * (aux_sym w a * aux_sym_2 D w a) ^ 2 < X := lt_of_pow_lt_pow_left₀ 2 zero_le h_step_25076
  have h_step_28139 : aux_sym_5 w a < aux_sym w a ^ 8 :=
    lt_of_lt_of_le h_step_55853 (mul_le_of_le_one_left zero_le h_step_22870.le)
  have h_step_3163 : aux_sym_7 D w a < X ^ 2 := by
    refine lt_of_le_of_lt ?_ h_step_25076
    unfold aux_sym_7
    rw [max_eq_right h_step_55853.le, div_le_iff₀ (mul_pos (pow_pos h_step_16991 4)
      (mul_pos (aux_sym_6589 4 (by norm_num)) (pow_pos h_step_16991 8)))]
    calc aux_sym_2 D w a ^ 4 * aux_sym_5 w a ^ 2 ≤ aux_sym_2 D w a ^ 4 * (w 4 * aux_sym w a ^ 8) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h_step_55853.le 2) zero_le
      _ = _ := by
          rw [h_step_7172, hP]
          simp only [← map_pow, ← map_mul]
          congr 1
          ring
  have h_step_19919 : (aux_sym_6 D w a * aux_sym_2 D w a) ^ 2 < X ^ 2 := pow_lt_pow_left₀ h_step_7003 zero_le two_ne_zero
  have h_step_20143 : w (aux_sym_2142 D δ a) = X := by
    have hz' := hz
    unfold aux_sym_2658 at hz'
    simp only [h_step_28139, ↓reduceIte] at hz'
    have hsq : w (aux_sym_2142 D δ a) ^ 2 = X ^ 2 := by
      rcases lt_trichotomy (w (aux_sym_2142 D δ a) ^ 2) (X ^ 2) with h | h | h
      · exact absurd hz' (ne_of_lt (max_lt (max_lt h_step_19919 h_step_3163) h))
      · exact h
      · exact absurd hz' (ne_of_gt (lt_of_lt_of_le h (le_max_right _ _)))
    exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.ge)
  have hA1 : w (a 0 / a 1) = 1 := by
    rw [map_div₀, aux_sym_3145, div_self ((Valuation.ne_zero_iff w).2 hn1)]
  have hG : w ((a 0 / a 1) ^ 8 - 1) < w 4 := by
    have he : (a 0 / a 1) ^ 8 - 1 = (aux_sym_246 a / a 3 ^ 8) / (a 1 / a 3) ^ 8 := by
      unfold aux_sym_246
      field_simp
    have hnb : aux_sym_5 w a = w (aux_sym_246 a / a 3 ^ 8) := by unfold aux_sym_5; rw [map_div₀, map_pow, h3]
    rw [he, map_div₀, map_pow, div_lt_iff₀ (pow_pos hr0 8)]
    rw [hnb, h_step_7172] at h_step_55853
    exact h_step_55853
  have hsq : ∀ x : F, w 2 < w (x - 1) → w (x ^ 2 - 1) = w (x - 1) ^ 2 := by
    intro x hx
    rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul,
      Valuation.map_add_eq_of_lt_left _ hx, sq]
  have aux_sym_10764 : ∀ x : F, w (x ^ 2 - 1) < 1 → w (x - 1) < 1 := by
    intro x hx
    by_contra hc
    rw [not_lt] at hc
    rw [hsq x (lt_of_lt_of_le h2 hc)] at hx
    exact absurd hx (not_lt.2 (one_le_pow₀ hc))
  have hA : w (a 0 / a 1 - 1) < 1 := by
    apply aux_sym_10764; apply aux_sym_10764; apply aux_sym_10764
    rw [show (((a 0 / a 1) ^ 2) ^ 2) ^ 2 = (a 0 / a 1) ^ 8 by ring]
    exact lt_trans hG h_step_22870
  have aux_sym_9466 : w ((a 0 / a 1) ^ 4 - 1) ≤ w 2 := by
    by_contra hc
    rw [not_le] at hc
    have h := hsq _ hc
    rw [show ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8 by ring] at h
    rw [h, h4] at hG
    exact absurd hG (not_lt.2 (pow_le_pow_left₀ zero_le hc.le 2))
  have hF := le_of_valuation_derivation_lem_60 K F D w δ a h2 hap hR h_step_2799 hA
  have hWl : w ((a 1 / a 3) ^ 4 * lam D a ^ 2) = (aux_sym w a * aux_sym_2 D w a) ^ 2 := by
    rw [h_step_7172, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    ring
  have hA2 : w ((a 0 / a 1) ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq w.map_one))
    rw [map_pow, hA1, one_pow]
  have hE : max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) ≤ w 2 := by
    refine max_le ?_ (max_le h42 (le_trans hG.le h42))
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le hA2
  have h_step_41736 : (aux_sym w a * aux_sym_2 D w a) ^ 2 * w 2 < X := by rw [mul_comm]; exact h_step_19622
  have hT : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) = X := by
    rw [← h_step_20143]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_step_20143]
    refine lt_of_le_of_lt hF (lt_of_le_of_lt ?_ h_step_41736)
    rw [hWl]
    exact mul_le_mul_of_nonneg_left hE zero_le
  have hU : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a))) = X := by
    rw [← hT]
    apply Valuation.map_eq_of_sub_lt
    rw [hT, show (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
        (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) = -((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 4 - 1)) by ring,
      Valuation.map_neg, map_mul, hWl]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left aux_sym_9466 zero_le) h_step_41736
  have h_step_17129 := h_step_3470
  unfold aux_sym_644 at h_step_17129
  simp only [hem, ↓reduceIte] at h_step_17129
  obtain ⟨hpn, -⟩ := h_step_17129
  have h_step_36811 : aux_sym w a * aux_sym_2 D w a * aux_sym_4 w a ^ 2 = w (lam D a * (a 0 * a 1)) := by
    rw [map_mul w (lam D a), map_mul w (a 0), aux_sym_3145, h_step_7172, hP, ← h3]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have aux_sym_7039 : w (aux_sym_68 D a 0 1) < w (lam D a * (a 0 * a 1)) := by
    unfold aux_sym_2030 at hpn
    rw [div_lt_iff₀ (pow_pos aux_sym_6804 2)] at hpn
    rw [← h_step_36811]
    exact hpn
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -aux_sym_68 D a 0 1 / (a 0 * a 1) := by
    rw [Derivation.leibniz_div]
    simp only [aux_sym_68, smul_eq_mul]
    field_simp
    ring
  have h_step_25054 : w (D (a 0 / a 1) / (a 0 / a 1)) ≤ w (lam D a) := by
    rw [hDA, map_div₀, Valuation.map_neg, div_le_iff₀ (aux_sym_6589 _ (mul_ne_zero aux_sym_1930 hn1)), ← map_mul]
    exact aux_sym_7039.le
  have hG' := le_of_valuation_derivation_lem_64 K F D w δ a hap h_step_2799
  rw [max_eq_right h_step_25054] at hG'
  have h_step_1054 : 0 < w (lam D a * a 1 ^ 2 / a 3 ^ 5) :=
    aux_sym_6589 _ (div_ne_zero (mul_ne_zero aux_sym_6910 (pow_ne_zero _ hn1)) (pow_ne_zero _ hn3))
  have h_step_16888 : (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) =
      4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) *
        (lam D a * a 1 ^ 2 / a 3 ^ 5) * (a 0 / a 1) ^ 7 := by
    field_simp
  rw [h_step_16888, map_mul, map_pow, hA1, one_pow, mul_one, map_mul] at hU
  have h_step_53198 : w (a 0 * a 1 * a 3) * w (lam D a) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) =
      (aux_sym w a * aux_sym_2 D w a) ^ 2 := by
    rw [map_mul w (a 0 * a 1), map_mul w (a 0), aux_sym_3145, h_step_7172, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have h_step_1806 : w 8 * (w (a 0 * a 1 * a 3) * w (lam D a)) <
      w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← mul_lt_mul_iff_of_pos_right h_step_1054, hU, mul_assoc, h_step_53198]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_step_21241 zero_le) h_step_19622
  have hmi : w (aux_sym_3 D δ a 2) = w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← Valuation.map_neg w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3))]
    apply Valuation.map_eq_of_sub_lt
    rw [sub_neg_eq_add, Valuation.map_neg]
    exact lt_of_le_of_lt hG' h_step_1806
  have hgoal : aux_sym_6281 D w δ a 2 * aux_sym w a * aux_sym_2 D w a =
      w (aux_sym_3 D δ a 2) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) := by
    unfold aux_sym_6281
    rw [h_step_7172, hP, ← h3]
    simp only [← map_pow, ← map_mul, ← map_div₀]
    congr 1
    field_simp
  rw [hgoal, hmi, hU]

theorem lt_of_valuation_lem_116 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine not_le.1 fun hc => ?_
  have e1 : w (x + 1) = w (x - 1) := by
    rw [show x + 1 = (x - 1) + 2 by ring]
    exact Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le h2 hc)
  have e2 : w ((x - 1) * (x + 1)) = w (x - 1) ^ 2 := by rw [map_mul, e1, sq]
  have aux_sym_7858 : w ((x ^ 2 + 1) * ((x - 1) * (x + 1))) = w (x - 1) ^ 4 := by
    have : w (x ^ 2 + 1) = w (x - 1) ^ 2 := by
      rw [show x ^ 2 + 1 = (x - 1) * (x + 1) + 2 by ring, Valuation.map_add_eq_of_lt_left w
        (by rw [e2]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), e2]
    rw [map_mul, this, e2, ← pow_add]
  have aux_sym_755 : w (x ^ 4 + 1) = w (x - 1) ^ 4 := by
    rw [show x ^ 4 + 1 = (x ^ 2 + 1) * ((x - 1) * (x + 1)) + 2 by ring,
      Valuation.map_add_eq_of_lt_left w (by rw [aux_sym_7858]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), aux_sym_7858]
  have aux_sym_6595 : x ^ 8 - 1 = (x ^ 4 + 1) * ((x ^ 2 + 1) * ((x - 1) * (x + 1))) := by ring
  rw [aux_sym_6595, map_mul, aux_sym_755, aux_sym_7858] at hx
  exact absurd hx (not_lt.2 (one_le_mul (one_le_pow₀ hc) (one_le_pow₀ hc)))

theorem lt_of_valuation_lem_177 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) < 1) : w (x ^ 2 - 1) < 1 := by
  rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_add_lt w hx h2).le) hx

theorem lt_of_valuation_lem_194 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hy : y ≠ 0) (hz : w z < 1) : w x < w y := by
  rw [h, map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)) hz

theorem le_of_valuation_lem_270 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hz : w z ≤ 1) : w x ≤ w y := by
  rw [h, map_mul]
  exact mul_le_of_le_one_right' hz

theorem le_of_valuation_lem_153 {F : Type} [Field F] (w : Valuation F Γ) {y z : F} (hy : y ≠ 0)
    (h : w (y * z) ≤ w y) : w z ≤ 1 := by
  rw [map_mul] at h
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))

theorem lt_of_valuation_lem_35 {F : Type} [Field F] (w : Valuation F Γ) {y z : F}
    (h : w (y * z) < w y) : w z < 1 := by
  rw [map_mul] at h
  exact lt_of_mul_lt_mul_left' (by rwa [mul_one])

theorem le_of_valuation_lem_314 {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * x) ≤ w (c * y) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl h

theorem le_of_valuation_lem_387 {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * (x * x)) ≤ w (c * (y * y)) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl (mul_le_mul' h h)

theorem le_of_derivation_lem_18 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_step_2799 : aux_sym_9970 D a) (aux_sym_10493 : Flat S a X) (hst : auxDef_11277 S a L) (hem : aux_sym S.aux_sym_6643 a < 1)
    (aux_sym_1930 : ¬ aux_sym_7087 S.aux_sym_6643 a) (hn : aux_sym_7087 (S.w d0) a) (aux_sym_9300 : AuxNs297) (h1 : X = S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : ¬ aux_sym_2658 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (aux_sym (S.w d) a * aux_sym_2 D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha0 : a 0 ≠ 0 := h_step_2799.ne 0
  have aux_sym_4153 : a 1 ≠ 0 := h_step_2799.ne 1
  have aux_sym_2090 : a 2 ≠ 0 := h_step_2799.ne 2
  have aux_sym_8664 : a 3 ≠ 0 := h_step_2799.ne 3
  have h_step_42132 : aux_sym_68 D a 3 1 ≠ 0 := h_step_2799.aux_sym_8187 3 1 (by decide)
  have aux_sym_6910 : lam D a ≠ 0 := div_ne_zero h_step_42132 (mul_ne_zero aux_sym_4153 aux_sym_8664)
  have hA : a 0 / a 1 ≠ 0 := div_ne_zero ha0 aux_sym_4153
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero aux_sym_4153 aux_sym_8664
  have h_step_20551 : AuxStruct291 D a ≠ 0 := by
    rw [AuxStruct291]; exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hh)) (pow_ne_zero _ aux_sym_6910)
  have aux_sym_6589 : ∀ (v : Valuation F Γ) {x : F}, x ≠ 0 → v x ≠ 0 := fun v x hx =>
    (Valuation.ne_zero_iff v).2 hx
  obtain ⟨hdir, -, h_step_41211, h_step_13886, h_step_22454, h_step_43675, h_step_50893⟩ :=
    le_of_derivation_lem_64 K F D S a X L d0 h_step_2799 aux_sym_10493 hst hem aux_sym_1930 hn
  obtain ⟨h_step_38452, h_step_7327, h_step_26745, h_step_27246, h_step_46065, h_step_11819⟩ := hdir d
  obtain ⟨-, hcmp, aux_sym_6778, -, hsym⟩ := alg_hom_iff_of_derivation_lem_4 K F D S
  have h_step_41701 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_31637 : S.aux_sym_6643 4 < S.aux_sym_6643 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 (aux_sym_6589 _ two_ne_zero)) h_step_41701
  have h4 : S.aux_sym_6643 4 < 1 := h_step_31637.trans h_step_41701
  have h_step_21241 : S.aux_sym_6643 8 < 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h4.le) h_step_41701
  have h_step_17156 : S.aux_sym_6643 16 < 1 := by
    rw [show (16 : F) = 2 * 8 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h_step_21241.le) h_step_41701
  have hnA : ∀ v : Valuation F Γ, v (a 0) ≤ aux_sym_4 v a := fun v =>
    Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0)
  have h_step_13780 : ∀ v : Valuation F Γ, aux_sym v a ≠ 0 := fun v => div_ne_zero
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_6589 v ha0)) (le_max_left _ _)))
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_6589 v ha0)) (hnA v)))
  have aux_sym_989 : aux_sym_5 S.aux_sym_6643 a < S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 8 := by
    rw [h_step_41211]; exact mul_lt_mul_of_pos_right h_step_31637 (zero_lt_iff.2 (pow_ne_zero _ (h_step_13780 _)))
  obtain ⟨h_step_43067, h_step_30504, h_step_42195, h_step_18850, -⟩ := le_of_valuation_derivation_lem_27 K F D S.aux_sym_6643 S.δ0 a h_step_41701 h_step_2799 hem h_step_13886 aux_sym_989
  have h_step_3203 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = aux_sym_4 v a →
      aux_sym v a = v (a 1 / a 3) := by
    intro v aux_sym_3145 h3; rw [aux_sym, aux_sym_3145, max_self, ← h3, map_div₀]
  have h_step_46342 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = aux_sym_4 v a →
      v (lam D a) * aux_sym v a = aux_sym_2 D v a → aux_sym_2 D v a = v (lam D a * (a 1 / a 3)) := by
    intro v aux_sym_3145 h3 hl; rw [← hl, h_step_3203 v aux_sym_3145 h3, map_mul]
  have h_step_10078 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = aux_sym_4 v a →
      v (lam D a) * aux_sym v a = aux_sym_2 D v a → v 2 * (aux_sym v a * aux_sym_2 D v a) ^ 2 = v (AuxStruct291 D a) := by
    intro v aux_sym_3145 h3 hl
    rw [h_step_46342 v aux_sym_3145 h3 hl, h_step_3203 v aux_sym_3145 h3]
    simp only [← map_pow, ← map_mul]
    congr 1; rw [AuxStruct291]; ring
  have h_step_16991 := h_step_3203 _ h_step_43067 h_step_42195
  have h_step_20981 := h_step_46342 _ h_step_43067 h_step_42195 h_step_18850
  have aux_sym_8602 : S.aux_sym_6643 (a 1 / a 3) < 1 := by rw [← h_step_16991]; exact hem
  have h_step_48665 : aux_sym_43 S.aux_sym_6643 a = aux_sym S.aux_sym_6643 a := by
    rw [aux_sym_43, aux_sym, h_step_43067, max_self, h_step_30504, h_step_42195, max_self, min_eq_left (h_step_43067.symm.le.trans (hnA _))]
  have hL : L = S.aux_sym_6643 (lam D a) := by
    rw [← hst.1, auxDef_189, h_step_48665, h_step_20981, h_step_16991, ← map_div₀, mul_div_cancel_right₀ _ hh]
  have hX : X = S.aux_sym_6643 (AuxStruct291 D a) := by
    rw [h1, h_step_16991, hL, AuxStruct291]; simp only [map_mul, map_pow]
  have h_step_37854 : S.aux_sym_6643 (a 0 / a 1) = 1 := by rw [map_div₀, h_step_43067, div_self (aux_sym_6589 _ aux_sym_4153)]
  have hu0 : S.aux_sym_6643 ((a 0 / a 1) ^ 8 - 1) = S.aux_sym_6643 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = aux_sym_246 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [aux_sym_246]; field_simp
    have h' := h_step_41211
    rw [aux_sym_5, h_step_16991, ← h_step_42195] at h'
    simp only [← map_pow, ← map_div₀, ← map_mul] at h'
    rw [e, map_div₀ S.aux_sym_6643 (aux_sym_246 a / a 3 ^ 8), h', map_mul, mul_div_assoc,
      div_self (aux_sym_6589 _ (pow_ne_zero _ hh)), mul_one]
  have h_step_42140 : S.aux_sym_6643 (a 0 / a 1 - 1) < 1 := lt_of_valuation_lem_116 S.aux_sym_6643 h_step_41701 _ (by rw [hu0]; exact h4)
  have h_step_16887 : S.aux_sym_6643 ((a 0 / a 1) ^ 2 - 1) < 1 := lt_of_valuation_lem_177 S.aux_sym_6643 h_step_41701 _ h_step_42140
  have aux_sym_9449 : S.aux_sym_6643 ((a 0 / a 1) ^ 4 - 1) ≤ S.aux_sym_6643 2 := by
    refine not_lt.1 fun hc => ?_
    have e := Valuation.map_add_eq_of_lt_left S.aux_sym_6643 hc
    have : S.aux_sym_6643 ((a 0 / a 1) ^ 8 - 1) =
        S.aux_sym_6643 ((a 0 / a 1) ^ 4 - 1) * S.aux_sym_6643 ((a 0 / a 1) ^ 4 - 1) := by
      rw [show (a 0 / a 1) ^ 8 - 1 = ((a 0 / a 1) ^ 4 - 1) * ((a 0 / a 1) ^ 4 - 1 + 2) by ring,
        map_mul, e]
    rw [hu0, show (4 : F) = 2 * 2 by norm_num, map_mul] at this
    exact absurd this (ne_of_lt (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hc (zero_lt_iff.2 (aux_sym_6589 _ two_ne_zero))) (mul_le_mul' le_rfl hc.le)))
  have h_step_40140 : aux_sym_2658 D S.aux_sym_6643 S.δ0 a ≤ (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a) ^ 2) ^ 2 := by
    rw [h_step_22454, h_step_10078 _ h_step_43067 h_step_42195 h_step_18850, ← hX]
  have h_step_31553 : aux_sym_6 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a ≤ S.aux_sym_6643 2 * X := by
    have := h_step_43675; simpa only [auxDef_5415, h_step_40140, ↓reduceIte] using this
  have h_step_10526 : S.aux_sym_6643 (aux_sym_68 D a 0 1 / a 3 ^ 2) ≤ aux_sym_6 D S.aux_sym_6643 a := by
    rw [aux_sym_6, ← h_step_42195, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h_step_22344 : S.aux_sym_6643 (aux_sym_68 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3))) ≤ S.aux_sym_6643 (2 * AuxStruct291 D a) := by
    rw [map_mul, map_mul S.aux_sym_6643 2, ← h_step_20981, ← hX]; exact (mul_le_mul' h_step_10526 le_rfl).trans h_step_31553
  have h_step_12603 : S.aux_sym_6643 (aux_sym_68 D a 0 1 / (a 0 * a 1)) ≤ S.aux_sym_6643 (4 * lam D a * (a 1 / a 3)) := by
    have h_step_13467 : 2 * AuxStruct291 D a ≠ 0 := mul_ne_zero two_ne_zero h_step_20551
    have hz : S.aux_sym_6643 (aux_sym_68 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * AuxStruct291 D a)) ≤ 1 :=
      le_of_valuation_lem_153 S.aux_sym_6643 h_step_13467 (by rw [mul_div_cancel₀ _ h_step_13467]; exact h_step_22344)
    refine le_of_valuation_lem_270 S.aux_sym_6643
      (z := aux_sym_68 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * AuxStruct291 D a) * (a 1 / a 0)) ?_ ?_
    · rw [AuxStruct291]; field_simp; ring
    · rw [map_mul, map_div₀ S.aux_sym_6643 (a 1), ← h_step_43067, div_self (aux_sym_6589 _ ha0), mul_one]; exact hz
  have h_step_30662 : S.aux_sym_6643 (aux_sym_68 D a 0 1 / (a 0 * a 1)) ≤ S.aux_sym_6643 (lam D a) := by
    refine h_step_12603.trans (le_of_valuation_lem_270 S.aux_sym_6643 (z := 4 * (a 1 / a 3)) (by ring) ?_)
    rw [map_mul]; exact mul_le_one' h4.le aux_sym_8602.le
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(aux_sym_68 D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]; simp only [aux_sym_68, smul_eq_mul]; field_simp; ring
  have h_step_39816 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]; simp only [lam, aux_sym_68, smul_eq_mul]; field_simp
  have h_step_30988 : S.aux_sym_6643 (D (a 0 / a 1) / (a 0 / a 1)) ≤ S.aux_sym_6643 (lam D a) := by
    rw [hDA, Valuation.map_neg]; exact h_step_30662
  have h_step_39656 : S.aux_sym_6643 (aux_sym_323 D a / 2) < X := by
    rw [hX]
    have aux_sym_8036 : 4 * lam D a * (a 1 / a 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) aux_sym_6910) hh
    refine lt_of_valuation_lem_194 S.aux_sym_6643 (z := aux_sym_68 D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3)) *
      (a 1 / a 3) * (a 0 / a 1) ^ 8) ?_ h_step_20551 ?_
    · rw [aux_sym_323, AuxStruct291]; field_simp; ring
    · have hq : S.aux_sym_6643 (aux_sym_68 D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3))) ≤ 1 :=
        le_of_valuation_lem_153 S.aux_sym_6643 aux_sym_8036 (by rw [mul_div_cancel₀ _ aux_sym_8036]; exact h_step_12603)
      rw [map_mul, map_mul, map_pow, h_step_37854, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) aux_sym_8602
  have h_step_12408 := (aux_sym_9300 K F S.aux_sym_6643 S.δ0 h_step_41701 S.aux_sym_1668).2
  have hF0 := le_of_valuation_derivation_lem_60 K F D S.aux_sym_6643 S.δ0 a h_step_41701 S.aux_sym_1668 h_step_12408 h_step_2799 h_step_42140
  have aux_sym_4289 := hsym d (a 0 / a 1) (a 1 / a 3) hA hh
  have hT : ∀ g, S.aux_sym_6643 g < X → S.w d g < X := fun g hg => (aux_sym_6778 d g X aux_sym_10493.2.1).1 hg
  have h_step_3834 : aux_sym_9748 (1 : Γ) = 0 := by simpa using S.aux_sym_4058 1
  have aux_sym_9572 : ∀ g, S.aux_sym_6643 g < 1 → S.w d g < 1 := fun g hg => (aux_sym_6778 d g 1 h_step_3834).1 hg
  have h_step_33990 : S.w d (a 0 / a 1 - 1) < 1 := aux_sym_9572 _ h_step_42140
  have aux_sym_1012 : S.w d (a 0 / a 1) = 1 := by
    have := Valuation.map_one_add_of_lt (S.w d) h_step_33990; rwa [add_sub_cancel] at this
  have h_step_30415 : S.w d 2 = S.aux_sym_6643 2 := by
    have hl := S.size d 2
    have ho : aux_sym_9748 (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
    have h_step_6475 := S.aux_sym_4058 2
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · rcases (hcmp _ _ (aux_sym_6589 _ two_ne_zero) (aux_sym_6589 _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, h_step_6475] at h'; exact lt_irrefl _ h'
    · rcases (hcmp _ _ (aux_sym_6589 _ two_ne_zero) (aux_sym_6589 _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, h_step_6475] at h'; exact lt_irrefl _ h'
  have hud : S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d 2 := by
    rw [h_step_30415]; exact (aux_sym_6778 d _ (S.aux_sym_6643 2) (S.aux_sym_4058 2)).1 (by rw [hu0]; exact h_step_31637)
  have aux_sym_7917 : aux_sym_5 (S.w d) a < S.w d 2 * aux_sym (S.w d) a ^ 8 := by
    have aux_sym_8036 : aux_sym_4 (S.w d) a ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_6589 _ ha0)) (hnA _))
    rw [aux_sym_5, aux_sym, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.2 (inv_ne_zero (pow_ne_zero _ aux_sym_8036)))
    rw [show aux_sym_246 a = a 1 ^ 8 * ((a 0 / a 1) ^ 8 - 1) by rw [aux_sym_246]; field_simp, map_mul, map_pow,
      mul_comm (S.w d 2)]
    calc S.w d (a 1) ^ 8 * S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d (a 1) ^ 8 * S.w d 2 :=
          mul_lt_mul_of_pos_left hud (zero_lt_iff.2 (pow_ne_zero _ (aux_sym_6589 _ aux_sym_4153)))
      _ ≤ max (S.w d (a 0)) (S.w d (a 1)) ^ 8 * S.w d 2 :=
          mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 8) le_rfl
  obtain ⟨h_step_38473, aux_sym_5488, h_step_56180, h_step_31266, -⟩ := le_of_valuation_derivation_lem_27 K F D (S.w d) (S.δ d) a h_step_38452 h_step_2799 h_step_7327 h_step_26745 aux_sym_7917
  have h_step_16643 := h_step_3203 _ h_step_38473 h_step_56180
  have h_step_54753 := h_step_46342 _ h_step_38473 h_step_56180 h_step_31266
  have h_step_37007 : S.w d (AuxStruct291 D a) < X := by
    have h := hd
    rw [h_step_27246, h_step_10078 _ h_step_38473 h_step_56180 h_step_31266] at h
    exact lt_of_pow_lt_pow_left' 2 (not_le.1 h)
  have h_step_29834 := (aux_sym_9300 K F (S.w d) (S.δ d) h_step_38452 (S.ap d)).2
  have h_step_55963 := le_of_valuation_derivation_lem_60 K F D (S.w d) (S.δ d) a h_step_38452 (S.ap d) h_step_29834 h_step_2799 h_step_33990
  have hG := le_of_valuation_derivation_lem_64 K F D (S.w d) (S.δ d) a (S.ap d) h_step_2799
  set s0 := symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) with h_step_33431
  set s := symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) with h_step_2211
  set P := (a 1 / a 3) ^ 4 * lam D a ^ 2 with h_step_45036
  have h_step_2573 : AuxStruct291 D a = 2 * P := by rw [AuxStruct291, h_step_45036]; ring
  have hX2 : S.aux_sym_6643 P * S.aux_sym_6643 2 = X := by rw [hX, h_step_2573, map_mul S.aux_sym_6643 2 P]; exact mul_comm _ _
  have h_step_41221 : max (S.aux_sym_6643 (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.aux_sym_6643 4) (S.aux_sym_6643 ((a 0 / a 1) ^ 8 - 1))) ≤ S.aux_sym_6643 2 := by
    refine max_le ?_ (max_le h_step_31637.le (by rw [hu0]; exact h_step_31637.le))
    rw [map_mul]; exact mul_le_of_le_one_right' h_step_16887.le
  have h_step_45179 : S.aux_sym_6643 (aux_sym_2142 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2]; exact hF0.trans (mul_le_mul' le_rfl h_step_41221)
  have h_step_55213 : S.aux_sym_6643 (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2, map_mul]; exact mul_le_mul' le_rfl aux_sym_9449
  have hs0 : S.aux_sym_6643 (2 * s0) ≤ S.aux_sym_6643 (lam D a) := by
    have hk : S.aux_sym_6643 (P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a))) ≤ X := by
      rw [show P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) = aux_sym_2142 D S.δ0 a -
        P * ((a 0 / a 1) ^ 4 - 1) - (aux_sym_2142 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
        (a 0 / a 1) ^ 4 - 1)) by ring]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_step_50893.le h_step_55213) h_step_45179
    have hu : S.aux_sym_6643 ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) ≤ 1 := by
      refine le_of_valuation_lem_153 S.aux_sym_6643 h_step_20551 ?_
      rw [show AuxStruct291 D a * ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) =
        P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) by rw [h_step_2573]; ring, ← hX]
      exact hk
    refine le_of_valuation_lem_270 S.aux_sym_6643 (z := (a 0 / a 1) ^ 8 * (2 * s0 / lam D a) / (a 0 / a 1) ^ 8)
      (by field_simp) ?_
    rw [map_div₀, map_pow, h_step_37854, one_pow, div_one]; exact hu
  have h_step_55931 : S.aux_sym_6643 (s - s0) ≤ S.aux_sym_6643 (2 * lam D a) := by
    rw [h_step_39816, max_eq_right h_step_30988, ← map_mul] at aux_sym_4289; exact aux_sym_4289
  have hs : S.aux_sym_6643 (2 * s) ≤ S.aux_sym_6643 (lam D a) := by
    rw [show 2 * s = 2 * s0 + 2 * (s - s0) by ring]
    refine Valuation.map_add_le _ hs0 ?_
    refine (le_of_valuation_lem_270 S.aux_sym_6643 (z := 2) (by ring) h_step_41701.le).trans (h_step_55931.trans ?_)
    exact le_of_valuation_lem_270 S.aux_sym_6643 (z := 2) (by ring) h_step_41701.le
  have h_step_32907 : S.aux_sym_6643 (2 * (s0 - s)) ≤ S.aux_sym_6643 (4 * lam D a) := by
    rw [map_mul, Valuation.map_sub_swap, show (4 : F) * lam D a = 2 * (2 * lam D a) by ring,
      map_mul S.aux_sym_6643 2 (2 * lam D a)]
    exact mul_le_mul' le_rfl h_step_55931
  have h_step_1871 : S.aux_sym_6643 (2 * (s0 + s)) ≤ S.aux_sym_6643 (lam D a) := by
    rw [mul_add]; exact Valuation.map_add_le _ hs0 hs
  have h_step_227 : S.aux_sym_6643 (4 * lam D a) < S.aux_sym_6643 (lam D a) :=
    lt_of_valuation_lem_194 S.aux_sym_6643 (z := 4) (by ring) aux_sym_6910 h4
  have h_step_28801 : aux_sym_4 (S.w d) (aux_sym_648 a) = aux_sym_4 (S.w d) a := by
    unfold aux_sym_4
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 1)
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (aux_sym_648 a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (aux_sym_648 a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (aux_sym_648 a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (aux_sym_648 a i)) (Finset.mem_univ 1)
  have hmi : aux_sym_3 D (S.δ d) (aux_sym_648 a) 0 = aux_sym_3 D (S.δ d) a 2 := by
    unfold aux_sym_3; congr 1; simp [aux_sym_14, aux_sym_648, Matrix.det_fin_three, Fin.succAbove]; ring
  have h_step_13830 : S.w d (a 2) * S.w d (aux_decl_519 D (S.δ d) (aux_sym_648 a)) ≤ S.w d 2 * X := by
    have h_step_48525 : aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_648 a) ≤ finsetDef_69 D (S.w d) (S.δ d) a :=
      Finset.le_sup (f := fun k => aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k a)) (Finset.mem_univ 2)
    have h2' : finsetDef_69 D (S.w d) (S.δ d) a ≤ S.w d 2 * X := by
      have := h_step_46065; simpa only [auxDef_5415, hd, ↓reduceIte] using this
    have e : S.w d (aux_sym_648 a 0) = aux_sym_4 (S.w d) (aux_sym_648 a) := by rw [h_step_28801]; exact aux_sym_5488
    have h_step_54981 : aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_648 a) =
        S.w d (a 2) * S.w d (aux_decl_519 D (S.δ d) (aux_sym_648 a)) := by
      rw [aux_sym_8363, ite_cond_eq_true _ _ (eq_true e), h_step_28801, ← aux_sym_5488]
    rw [← h_step_54981]; exact h_step_48525.trans h2'
  have hE : S.w d ((aux_sym_3 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * aux_sym_68 D a 3 1 * aux_sym_68 D a 0 1) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ X := by
    have e : 2 * ((aux_sym_3 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * aux_sym_68 D a 3 1 * aux_sym_68 D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) =
        a 2 * aux_decl_519 D (S.δ d) (aux_sym_648 a) * (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) := by
      have h_step_4786 : aux_decl_519 D (S.δ d) (aux_sym_648 a) =
          (aux_sym_3 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * aux_sym_68 D a 3 1 * aux_sym_68 D a 0 1) / a 2 ^ 7 := by
        rw [aux_decl_519, hmi]; rfl
      rw [h_step_4786]; field_simp
    have hu : S.w d (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) = 1 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, aux_sym_1012, aux_sym_5488, ← h_step_56180, one_pow, mul_one,
        div_self (pow_ne_zero _ (aux_sym_6589 _ aux_sym_8664))]
    have h' : S.w d 2 * S.w d ((aux_sym_3 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * aux_sym_68 D a 3 1 * aux_sym_68 D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ S.w d 2 * X := by
      rw [← map_mul, e, map_mul, hu, mul_one, map_mul]; exact h_step_13830
    exact le_of_mul_le_mul_left h' (zero_lt_iff.2 (aux_sym_6589 _ two_ne_zero))
  have h_step_26776 : S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rcases le_or_gt (S.w d ((a 0 / a 1) ^ 4 - 1)) (S.w d 2) with ht | ht
    · refine le_of_lt (lt_of_le_of_lt ?_ h_step_37007)
      rw [h_step_2573, map_mul (S.w d) 2 P, map_mul (S.w d) P, mul_comm (S.w d 2)]
      exact mul_le_mul' le_rfl ht
    · have htne : (a 0 / a 1) ^ 4 - 1 ≠ 0 := by
        intro h; rw [h, map_zero] at ht; exact absurd ht (not_lt.2 zero_le)
      have e := Valuation.map_add_eq_of_lt_left (S.w d) ht
      have hnb : aux_sym_5 (S.w d) a = S.w d ((a 1 / a 3) ^ 8 * ((a 0 / a 1) ^ 4 - 1) ^ 2) := by
        rw [aux_sym_5, ← h_step_56180, show aux_sym_246 a = a 3 ^ 8 * ((a 1 / a 3) ^ 8 * (((a 0 / a 1) ^ 4 - 1) *
          ((a 0 / a 1) ^ 4 - 1 + 2))) by rw [aux_sym_246]; field_simp; ring, map_mul (S.w d) (a 3 ^ 8),
          map_pow (S.w d) (a 3) 8, mul_div_cancel_left₀ _ (pow_ne_zero _ (aux_sym_6589 _ aux_sym_8664))]
        simp only [map_mul, map_pow, e, sq]
      have hle : S.w d 4 * aux_sym (S.w d) a ^ 8 ≤ aux_sym_5 (S.w d) a := by
        rw [hnb, h_step_16643, show (4 : F) = 2 * 2 by norm_num]
        simp only [map_mul, map_pow, sq]
        rw [mul_comm (S.w d 2 * S.w d 2)]
        exact mul_le_mul' le_rfl (mul_le_mul' ht.le ht.le)
      have hpos : aux_sym_7 D (S.w d) a = S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ^ 2 := by
        rw [aux_sym_7, max_eq_left hle, hnb, h_step_54753, h_step_16643]
        simp only [← map_pow, ← map_mul, ← map_div₀]
        congr 1; rw [h_step_45036]; field_simp
      have hz : aux_sym_7 D (S.w d) a ≤ X ^ 2 := by
        rw [← h_step_27246, aux_sym_2658]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      rw [hpos] at hz
      exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hz
  have h_step_30284 : S.w d (aux_sym_2142 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) < X := by
    refine lt_of_le_of_lt h_step_55963 ?_
    have aux_sym_5336 : S.w d P * S.w d (2 * ((a 0 / a 1) ^ 2 - 1)) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact lt_of_valuation_lem_194 S.aux_sym_6643 (z := (a 0 / a 1) ^ 2 - 1) (by rw [h_step_2573]; ring) h_step_20551 h_step_16887
    have aux_sym_5555 : S.w d P * S.w d 4 < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact lt_of_valuation_lem_194 S.aux_sym_6643 (z := 2) (by rw [h_step_2573]; ring) h_step_20551 h_step_41701
    have aux_sym_3657 : S.w d P * S.w d ((a 0 / a 1) ^ 8 - 1) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      refine lt_of_valuation_lem_194 S.aux_sym_6643 (z := ((a 0 / a 1) ^ 8 - 1) / 2) (by rw [h_step_2573]; ring) h_step_20551 ?_
      rw [map_div₀, hu0, show (4 : F) = 2 * 2 by norm_num, map_mul,
        mul_div_cancel_right₀ _ (aux_sym_6589 _ two_ne_zero)]
      exact h_step_41701
    rcases max_cases (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact aux_sym_5336
    · rcases max_cases (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
      · exact aux_sym_5555
      · exact aux_sym_3657
  generalize hg : aux_sym_3 D (S.δ d) a 2 + 4 * (a 0 * a 1 * a 3) * s = g at hG
  have hc : 2 * a 3 ^ 6 * (a 0 / a 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ aux_sym_8664)) (pow_ne_zero _ hA)
  have hq : S.aux_sym_6643 (2 * s / lam D a) ≤ 1 :=
    le_of_valuation_lem_153 S.aux_sym_6643 aux_sym_6910 (by rw [mul_div_cancel₀ _ aux_sym_6910]; exact hs)
  have h_step_47437 : S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
    have key : ∀ z : F, S.aux_sym_6643 z ≤ S.aux_sym_6643 (lam D a) →
        S.w d g ≤ S.w d (8 * (a 0 * a 1 * a 3) * z) →
        S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
      intro z hz h_step_5611
      have h_step_33655 : S.aux_sym_6643 (8 * (a 0 * a 1 * a 3) * z) ≤ S.aux_sym_6643 (8 * (a 0 * a 1 * a 3) * lam D a) :=
        le_of_valuation_lem_314 S.aux_sym_6643 (8 * (a 0 * a 1 * a 3)) hz
      rw [show (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) =
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (g * g) +
          -((2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (8 * (a 0 * a 1 * a 3) * s) * g) by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · refine lt_of_le_of_lt (le_of_valuation_lem_387 (S.w d) _ h_step_5611) (hT _ ?_)
        refine lt_of_le_of_lt (le_of_valuation_lem_387 S.aux_sym_6643 _ h_step_33655) ?_
        rw [hX]
        exact lt_of_valuation_lem_194 S.aux_sym_6643 (z := 16) (by rw [AuxStruct291]; field_simp; ring) h_step_20551 h_step_17156
      · rw [Valuation.map_neg]
        refine lt_of_le_of_lt (le_of_valuation_lem_314 (S.w d) _ h_step_5611) (hT _ ?_)
        refine lt_of_le_of_lt (le_of_valuation_lem_314 S.aux_sym_6643 _ h_step_33655) ?_
        rw [hX]
        refine lt_of_valuation_lem_194 S.aux_sym_6643 (z := 8 * (2 * s / lam D a)) (by rw [AuxStruct291]; field_simp; ring) h_step_20551 ?_
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) h_step_21241
    rcases le_total (S.w d (D (a 0 / a 1) / (a 0 / a 1))) (S.w d (lam D a)) with hm | hm
    · rw [max_eq_right hm] at hG
      exact key (lam D a) le_rfl (by simpa only [map_mul, mul_assoc] using hG)
    · rw [max_eq_left hm] at hG
      exact key _ h_step_30988 (by simpa only [map_mul, mul_assoc] using hG)
  have h_step_50869 : S.aux_sym_6643 (8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2)) < X := by
    rw [hX]
    refine lt_of_valuation_lem_194 S.aux_sym_6643 (z := 4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2)
      (by rw [AuxStruct291]; field_simp; ring) h_step_20551 ?_
    refine lt_of_valuation_lem_35 S.aux_sym_6643 (y := lam D a ^ 2) ?_
    rw [show lam D a ^ 2 * (4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2) =
      2 * (s0 - s) * (2 * (s0 + s)) by field_simp; ring]
    calc S.aux_sym_6643 (2 * (s0 - s) * (2 * (s0 + s))) ≤ S.aux_sym_6643 (4 * lam D a) * S.aux_sym_6643 (lam D a) := by
          rw [map_mul]; exact mul_le_mul' h_step_32907 h_step_1871
      _ < S.aux_sym_6643 (lam D a ^ 2) := by
          rw [← map_mul]
          exact lt_of_valuation_lem_194 S.aux_sym_6643 (z := 4) (by ring) (pow_ne_zero _ aux_sym_6910) h4
  have aux_sym_10464 : S.aux_sym_6643 (aux_sym_323 D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8)) < X := by
    refine lt_of_le_of_lt (le_of_valuation_lem_270 S.aux_sym_6643 rfl ?_) h_step_39656
    refine le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_one]) ?_)
    rw [map_div₀, map_one, map_pow, h_step_37854, one_pow, div_one]
  have aux_sym_9278 : S.aux_sym_6643 (4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s)) < X := by
    rw [hX]
    refine lt_of_valuation_lem_194 S.aux_sym_6643 (z := 2 * (s0 - s) / lam D a) (by rw [AuxStruct291]; field_simp; ring) h_step_20551 ?_
    refine lt_of_valuation_lem_35 S.aux_sym_6643 (y := lam D a) ?_
    rw [mul_div_cancel₀ _ aux_sym_6910]
    exact lt_of_le_of_lt h_step_32907 h_step_227
  have hM : S.w d ((aux_sym_2142 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
      (aux_sym_2142 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
      (a 0 / a 1) ^ 8) ≤ X := by
    rw [map_div₀, map_pow, aux_sym_1012, one_pow, div_one]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_step_11819.le h_step_26776) h_step_30284.le
  have aux_sym_7039 : aux_sym_68 D a 3 1 = lam D a * (a 1 * a 3) := by rw [lam]; field_simp
  have h_step_7688 : Q D S.δ0 a =
      (aux_sym_3 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * aux_sym_68 D a 3 1 * aux_sym_68 D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2) + aux_sym_323 D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8) -
      (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      (aux_sym_2142 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
        (aux_sym_2142 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
        (a 0 / a 1) ^ 8 +
      4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s) := by
    rw [Q, aux_decl_274, ← h_step_33431, aux_sym_323, AuxStruct291, ← hg, aux_sym_7039, h_step_45036]
    field_simp
    ring
  rw [h_step_7688]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ hE (hT _ h_step_50869).le) (hT _ aux_sym_10464).le)
    h_step_47437.le) hM) (hT _ aux_sym_9278).le

theorem lt_of_derivation_lem_119 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (d : S.Dir) (x y : F) (h : S.aux_sym_6643 x < S.aux_sym_6643 y) : S.w d x < S.w d y := by
  obtain ⟨-, h2, -, -, -⟩ := alg_hom_iff_of_derivation_lem_4 K F D S
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero' h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  have hx0 : S.aux_sym_6643 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hy0 : S.aux_sym_6643 y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hxd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h_step_33282 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hl : aux_sym_6360 (S.aux_sym_6643 x) < aux_sym_6360 (S.aux_sym_6643 y) := by
    rcases (h2 _ _ hx0 hy0).1 h with h' | ⟨-, h'⟩
    · exact h'
    · rw [S.aux_sym_4058, S.aux_sym_4058] at h'
      exact absurd h' (lt_irrefl _)
  exact (h2 _ _ hxd h_step_33282).2 (Or.inl (by rw [S.size, S.size]; exact hl))

theorem le_of_derivation_lem_78 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (d : S.Dir) (x y : F) (h : S.w d x ≤ S.w d y) : S.aux_sym_6643 x ≤ S.aux_sym_6643 y :=
  not_lt.1 fun h' => not_lt.2 h (lt_of_derivation_lem_119 K F D S d y x h')

theorem eq_of_derivation_lem_717 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) (X : Γ) (hX : X ≠ 0) (aux_sym_1338 : aux_sym_9748 X = 0)
    (h : S.w d g = X) : S.aux_sym_6643 g = X := by
  obtain ⟨-, h2, -, -, -⟩ := alg_hom_iff_of_derivation_lem_4 K F D S
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact hX h.symm
  have hg0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hs := S.size d g
  rw [h] at hs
  rcases lt_trichotomy (S.aux_sym_6643 g) X with hlt | heq | hgt
  · exfalso
    rcases (h2 _ _ hg0 hX).1 hlt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.aux_sym_4058, aux_sym_1338] at h'
      exact lt_irrefl _ h'
  · exact heq
  · exfalso
    rcases (h2 _ _ hX hg0).1 hgt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.aux_sym_4058, aux_sym_1338] at h'
      exact lt_irrefl _ h'

theorem lt_of_valuation_lem_175 {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 < t)
    (h : w (y ^ 2 - 1) < t ^ 2) : w (y - 1) < t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_lt_of_le h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 (pow_le_pow_left₀ zero_le' H 2) h

theorem le_of_valuation_lem_273 {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 ≤ t)
    (h : w (y ^ 2 - 1) ≤ t ^ 2) : w (y - 1) ≤ t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_le_of_lt h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 h (pow_lt_pow_left₀ H zero_le' two_ne_zero)

theorem lt_of_valuation_lem_4 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) : 0 < aux_sym w a := by
  have h0 : 0 < w (a 0) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (ha 0))
  have hA : 0 < aux_sym_4 w a :=
    lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  exact div_pos (lt_of_lt_of_le h0 (le_max_left _ _)) hA

theorem eq_of_valuation_derivation_lem_338 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (L : Γ) (h2 : w 2 < 1) (h_step_2799 : aux_sym_9970 D a)
    (hem : aux_sym w a < 1) (h_step_3470 : aux_sym_644 D w δ a) (hb : aux_sym_5 w a < w 2 * aux_sym w a ^ 8)
    (aux_sym_2720 : auxDef_189 D w a = L) :
    w (a 0) = w (a 1) ∧ aux_sym_4 w a = w (a 3) ∧ aux_sym w a = w (a 1 / a 3) ∧ w (lam D a) = L ∧
      aux_sym_2 D w a = L * w (a 1 / a 3) ∧ aux_sym_5 w a = w (aux_sym_246 a / a 3 ^ 8) := by
  obtain ⟨aux_sym_3145, h_step_22664, h_step_30268, hl, -⟩ := le_of_valuation_derivation_lem_27 K F D w δ a h2 h_step_2799 hem h_step_3470 hb
  have hle : max (w (a 0)) (w (a 1)) ≤ aux_sym_4 w a :=
    max_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1))
  have h23 : max (w (a 2)) (w (a 3)) = aux_sym_4 w a := by rw [h_step_22664, h_step_30268, max_self]
  have aux_sym_9897 : aux_sym_43 w a = aux_sym w a := by
    rw [aux_sym_43, aux_sym, h23, min_eq_left hle]
  have h_step_7172 : aux_sym w a = w (a 1 / a 3) := by
    rw [aux_sym, aux_sym_3145, max_self, ← h_step_30268, map_div₀]
  have aux_sym_8036 : aux_sym w a ≠ 0 := (lt_of_valuation_lem_4 w a h_step_2799.ne).ne'
  have hep : aux_sym_2 D w a = L * aux_sym w a := by
    rw [auxDef_189, aux_sym_9897] at aux_sym_2720
    rw [← aux_sym_2720, div_mul_cancel₀ _ aux_sym_8036]
  refine ⟨aux_sym_3145, h_step_30268.symm, h_step_7172, ?_, by rw [hep, h_step_7172], ?_⟩
  · rw [hep] at hl
    exact mul_right_cancel₀ aux_sym_8036 hl
  · rw [aux_sym_5, ← h_step_30268, map_div₀, map_pow]

theorem lt_of_valuation_lem_118 {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (AuxStruct291 N u v α A E : F)
    (h_step_20551 : w AuxStruct291 = X) (hN : w N = X) (hX : X ≠ 0) (hA : w A = 1) (h_step_45589 : w (A ^ 8 - 1) < 1)
    (h2 : w 2 < 1) (hα : w α ≤ 1) (hE : E = N - AuxStruct291 * (A ^ 8 * v + α)) (h_step_37732 : w E < X)
    (huv : w (u - v) < 1) :
    w (AuxStruct291 * (u ^ 2 + u) - AuxStruct291 * (α ^ 2 + α) - N ^ 2 / AuxStruct291 - N) < X := by
  have h_step_14704 : AuxStruct291 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_20551
    exact hX h_step_20551.symm
  have h_step_37854 : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact zero_ne_one hA
  have h_step_55233 : 0 < X := zero_lt_iff.2 hX
  have h_step_10567 : w (N / AuxStruct291) = 1 := by rw [map_div₀, hN, h_step_20551, div_self hX]
  have hy1 : w (N / AuxStruct291 - α) ≤ 1 := Valuation.map_sub_le _ h_step_10567.le hα
  have h_step_54773 : w (E / AuxStruct291) < 1 := by rw [map_div₀, h_step_20551, div_lt_one₀ h_step_55233]; exact h_step_37732
  have hvy : w (v - (N / AuxStruct291 - α)) < 1 := by
    have e : v - (N / AuxStruct291 - α) = ((N / AuxStruct291 - α) * (1 - A ^ 8) - E / AuxStruct291) / A ^ 8 := by
      rw [hE]; field_simp; try ring
    rw [e, map_div₀, map_pow, hA, one_pow, div_one]
    refine Valuation.map_sub_lt _ ?_ h_step_54773
    rw [map_mul, Valuation.map_sub_swap _ 1 (A ^ 8)]
    exact (mul_le_mul_left hy1 _).trans_lt (by rw [one_mul]; exact h_step_45589)
  have huy : w (u - (N / AuxStruct291 - α)) < 1 := by
    have e : u - (N / AuxStruct291 - α) = (u - v) + (v - (N / AuxStruct291 - α)) := by ring
    rw [e]
    exact Valuation.map_add_lt _ huv hvy
  have hu1 : w (u + (N / AuxStruct291 - α) + 1) ≤ 1 := by
    have e : u + (N / AuxStruct291 - α) + 1 = (u - (N / AuxStruct291 - α)) + 2 * (N / AuxStruct291 - α) + 1 := by ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ huy.le ?_) (by rw [map_one])
    rw [map_mul]
    exact mul_le_one' h2.le hy1
  have e : AuxStruct291 * (u ^ 2 + u) - AuxStruct291 * (α ^ 2 + α) - N ^ 2 / AuxStruct291 - N =
      AuxStruct291 * (u - (N / AuxStruct291 - α)) * (u + (N / AuxStruct291 - α) + 1) - 2 * α * (N + AuxStruct291) := by
    field_simp; try ring
  rw [e]
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul, map_mul, h_step_20551]
    exact (mul_le_mul_right hu1 _).trans_lt
      (by rw [mul_one]; exact mul_lt_of_lt_one_right h_step_55233 huy)
  · rw [map_mul, map_mul]
    have h_step_20969 : w (N + AuxStruct291) ≤ X := Valuation.map_add_le _ hN.le h_step_20551.le
    calc w 2 * w α * w (N + AuxStruct291) ≤ w 2 * 1 * X := mul_le_mul' (mul_le_mul_right hα _) h_step_20969
      _ < X := by rw [mul_one]; exact mul_lt_of_lt_one_left h_step_55233 h2

theorem le_of_derivation_lem_26 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_step_2799 : aux_sym_9970 D a) (aux_sym_10493 : Flat S a X) (hst : auxDef_11277 S a L) (hem : aux_sym S.aux_sym_6643 a < 1)
    (aux_sym_1930 : ¬ aux_sym_7087 S.aux_sym_6643 a) (hn : aux_sym_7087 (S.w d0) a) (aux_sym_9300 : AuxNs297) (h1 : X = S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : aux_sym_2658 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (aux_sym (S.w d) a * aux_sym_2 D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnbc, h_step_7034, h_step_51166, h_step_38264, -⟩ :=
    le_of_derivation_lem_64 K F D S a X L d0 h_step_2799 aux_sym_10493 hst hem aux_sym_1930 hn
  obtain ⟨h_step_38452, h_step_7327, h_step_26745, h_step_27246, -, h_step_11819⟩ := hdir d
  obtain ⟨h_step_54353, h_step_36992, -⟩ := aux_sym_10493
  obtain ⟨h_step_53017, h_step_46670, -⟩ := hst
  have h_step_55233 : 0 < X := zero_lt_iff.2 h_step_54353
  have h_step_41701 : S.aux_sym_6643 2 < 1 := S.small
  have aux_sym_8036 := h_step_2799.ne
  have ha0 := aux_sym_8036 0
  have aux_sym_4153 := aux_sym_8036 1
  have aux_sym_8664 := aux_sym_8036 3
  have h_step_21213 : (2 : F) ≠ 0 := two_ne_zero
  have aux_sym_6910 : lam D a ≠ 0 := div_ne_zero (h_step_2799.aux_sym_8187 3 1 (by decide)) (mul_ne_zero aux_sym_4153 aux_sym_8664)
  have h_step_8747 : aux_sym_246 a / a 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.2 h_step_2799.off.1) (pow_ne_zero _ aux_sym_8664)
  have hpos : ∀ (v : Valuation F Γ) (x : F), x ≠ 0 → 0 < v x :=
    fun v x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  have aux_sym_5848 : 0 < S.aux_sym_6643 2 := hpos _ _ h_step_21213
  have h4 : ∀ v : Valuation F Γ, v 4 = v 2 * v 2 := fun v => by
    rw [← map_mul]; norm_num
  have h42 : ∀ v : Valuation F Γ, v 2 < 1 → v 4 < v 2 := fun v aux_sym_6589 => by
    rw [h4]
    exact mul_lt_of_lt_one_left (hpos _ _ h_step_21213) aux_sym_6589
  have hT : ∀ x y : F, S.aux_sym_6643 x < S.aux_sym_6643 y → S.w d x < S.w d y := lt_of_derivation_lem_119 K F D S d
  have aux_sym_6804 : S.aux_sym_6643 (aux_sym_2142 D (S.δ d) a) = X := eq_of_derivation_lem_717 K F D S d _ X h_step_54353 h_step_36992 h_step_11819
  have h_step_1003 : ∀ x : F, S.aux_sym_6643 x < X → S.w d x < X := fun x hx => by
    rw [← h_step_11819]; exact hT _ _ (by rwa [aux_sym_6804])
  have aux_sym_989 : aux_sym_5 S.aux_sym_6643 a < S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 8 := by
    rw [hnbc]
    exact mul_lt_mul_of_pos_right (h42 _ h_step_41701) (pow_pos (lt_of_valuation_lem_4 _ a aux_sym_8036) 8)
  obtain ⟨h_step_39727, h_step_24993, h_step_16991, h_step_17229, h_step_20981, h_step_53090⟩ :=
    eq_of_valuation_derivation_lem_338 K F D S.aux_sym_6643 S.δ0 a L h_step_41701 h_step_2799 hem h_step_7034 aux_sym_989 h_step_53017
  have hA1 : S.aux_sym_6643 (a 0 / a 1) = 1 := by
    rw [map_div₀, h_step_39727, div_self ((Valuation.ne_zero_iff _).2 aux_sym_4153)]
  have hLp : 0 < L := by rw [← h_step_17229]; exact hpos _ _ aux_sym_6910
  have hbe : S.aux_sym_6643 (aux_sym_246 a / a 3 ^ 8) < S.aux_sym_6643 (2 * (a 1 / a 3) ^ 8) := by
    rw [← h_step_53090, hnbc, h_step_16991, map_mul, map_pow]
    exact mul_lt_mul_of_pos_right (h42 _ h_step_41701)
      (pow_pos (hpos _ _ (div_ne_zero aux_sym_4153 aux_sym_8664)) 8)
  have aux_sym_7917 : aux_sym_5 (S.w d) a < S.w d 2 * aux_sym (S.w d) a ^ 8 := by
    have h_step_48525 := hT _ _ hbe
    have h3 : 0 < S.w d (a 3 ^ 8) := hpos _ _ (pow_ne_zero _ aux_sym_8664)
    have e : 2 * (a 1 / a 3) ^ 8 = 2 * a 1 ^ 8 / a 3 ^ 8 := by ring
    rw [e, map_div₀, map_div₀, div_lt_div_iff_of_pos_right h3] at h_step_48525
    have hA : 0 < aux_sym_4 (S.w d) a ^ 8 := pow_pos (lt_of_lt_of_le (hpos _ _ ha0)
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0))) 8
    calc aux_sym_5 (S.w d) a = S.w d (aux_sym_246 a) / aux_sym_4 (S.w d) a ^ 8 := rfl
      _ < S.w d (2 * a 1 ^ 8) / aux_sym_4 (S.w d) a ^ 8 := div_lt_div_of_pos_right h_step_48525 hA
      _ = S.w d 2 * (S.w d (a 1) / aux_sym_4 (S.w d) a) ^ 8 := by
        rw [map_mul, map_pow, div_pow, mul_div_assoc]
      _ ≤ S.w d 2 * aux_sym (S.w d) a ^ 8 := mul_le_mul_right (pow_le_pow_left₀ zero_le'
          (div_le_div_of_nonneg_right (le_max_right _ _) zero_le') 8) _
  obtain ⟨-, -, h_step_16643, h_step_42921, h_step_54753, h_step_9380⟩ :=
    eq_of_valuation_derivation_lem_338 K F D (S.w d) (S.δ d) a L h_step_38452 h_step_2799 h_step_7327 h_step_26745 aux_sym_7917 (h_step_46670 d)
  have h_step_50962 : ∀ v : Valuation F Γ,
      v (AuxStruct291 D a) = v 2 * v (a 1 / a 3) ^ 4 * v (lam D a) ^ 2 := fun v => by
    rw [AuxStruct291, map_mul, map_mul, map_pow, map_pow]
  have hG : ∀ c e l : Γ, c * (e * (l * e)) ^ 2 = c * e ^ 4 * l ^ 2 := fun c e l => by
    simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_18881 : S.aux_sym_6643 (AuxStruct291 D a) = X := by
    rw [h_step_50962, h_step_17229, ← h_step_16991, h1]
  have h_step_37007 : X ≤ S.w d (AuxStruct291 D a) := by
    have e : S.w d 2 * (aux_sym (S.w d) a * aux_sym_2 D (S.w d) a) ^ 2 = S.w d (AuxStruct291 D a) := by
      rw [h_step_50962, h_step_42921, h_step_54753, h_step_16643, hG]
    rw [h_step_27246, e] at hd
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hd
  have h_step_40158 : 0 < S.w d (AuxStruct291 D a) := h_step_55233.trans_le h_step_37007
  have h_step_40140 : aux_sym_2658 D S.aux_sym_6643 S.δ0 a ≤ (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a) ^ 2) ^ 2 := by
    have e : S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a) ^ 2 = S.aux_sym_6643 (AuxStruct291 D a) := by
      rw [h_step_50962, h_step_17229, h_step_20981, h_step_16991, hG]
    rw [h_step_51166, e, h_step_18881]
  have hnn : aux_sym_6 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a ≤ S.aux_sym_6643 2 * X := by
    rw [auxDef_5415, if_pos h_step_40140] at h_step_38264
    exact h_step_38264
  have hp : S.aux_sym_6643 (aux_sym_68 D a 0 1 / a 3 ^ 2) ≤ aux_sym_6 D S.aux_sym_6643 a := by
    rw [aux_sym_6, h_step_24993, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le'
  have aux_sym_7163 : S.aux_sym_6643 (aux_sym_323 D a / 2) < X := by
    have e : aux_sym_323 D a / 2 = aux_sym_68 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) * (a 1 / a 3) *
        (a 0 / a 1) ^ 7 / 2 := by
      rw [aux_sym_323]; field_simp; try ring
    have e2 : S.aux_sym_6643 (aux_sym_323 D a / 2) = S.aux_sym_6643 (aux_sym_68 D a 0 1 / a 3 ^ 2) *
        (S.aux_sym_6643 (lam D a) * S.aux_sym_6643 (a 1 / a 3)) * S.aux_sym_6643 (a 1 / a 3) * S.aux_sym_6643 (a 0 / a 1) ^ 7 /
        S.aux_sym_6643 2 := by
      rw [e]; simp only [map_mul, map_pow, map_div₀]
    rw [e2, hA1, one_pow, mul_one, h_step_17229, div_lt_iff₀ aux_sym_5848]
    have h5 : S.aux_sym_6643 (aux_sym_68 D a 0 1 / a 3 ^ 2) * (L * S.aux_sym_6643 (a 1 / a 3)) ≤ S.aux_sym_6643 2 * X := by
      rw [← h_step_20981]; exact (mul_le_mul_left hp _).trans hnn
    have aux_sym_10106 : S.aux_sym_6643 (a 1 / a 3) < 1 := by rw [← h_step_16991]; exact hem
    calc S.aux_sym_6643 (aux_sym_68 D a 0 1 / a 3 ^ 2) * (L * S.aux_sym_6643 (a 1 / a 3)) * S.aux_sym_6643 (a 1 / a 3)
        ≤ S.aux_sym_6643 2 * X * S.aux_sym_6643 (a 1 / a 3) := mul_le_mul_left h5 _
      _ < S.aux_sym_6643 2 * X := mul_lt_of_lt_one_right (mul_pos aux_sym_5848 h_step_55233) aux_sym_10106
      _ = X * S.aux_sym_6643 2 := mul_comm _ _
  have h_step_45589 : S.aux_sym_6643 ((a 0 / a 1) ^ 8 - 1) = S.aux_sym_6643 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = aux_sym_246 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [aux_sym_246]; field_simp
    rw [e, map_div₀, map_pow, ← h_step_53090, hnbc, ← h_step_16991,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (lt_of_valuation_lem_4 _ a aux_sym_8036).ne')]
  have aux_sym_9466 : S.aux_sym_6643 ((a 0 / a 1) ^ 4 - 1) ≤ S.aux_sym_6643 2 := by
    refine le_of_valuation_lem_273 _ ((a 0 / a 1) ^ 4) (S.aux_sym_6643 2) le_rfl ?_
    rw [(by ring : ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8), h_step_45589, h4, pow_two]
  have hA2 : S.aux_sym_6643 ((a 0 / a 1) ^ 2 - 1) < 1 := by
    refine lt_of_valuation_lem_175 _ _ 1 h_step_41701 ?_
    rw [one_pow, (by ring : ((a 0 / a 1) ^ 2) ^ 2 = (a 0 / a 1) ^ 4)]
    exact lt_of_le_of_lt aux_sym_9466 h_step_41701
  have h_step_5902 : S.aux_sym_6643 (a 0 / a 1 - 1) < 1 :=
    lt_of_valuation_lem_175 _ _ 1 h_step_41701 (by rw [one_pow]; exact hA2)
  have aux_sym_1012 : S.w d (a 0 / a 1 - 1) < 1 := by
    have := hT _ _ (by rwa [map_one] : S.aux_sym_6643 (a 0 / a 1 - 1) < S.aux_sym_6643 1)
    rwa [map_one] at this
  have hR := (aux_sym_9300 K F (S.w d) (S.δ d) h_step_38452 (S.ap d)).2
  have h_step_55963 := le_of_valuation_derivation_lem_60 K F D (S.w d) (S.δ d) a h_step_38452 (S.ap d) hR h_step_2799 aux_sym_1012
  set E := aux_sym_2142 D (S.δ d) a - (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
    (4 * symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1) with h_step_41183
  have h_step_4308 : S.aux_sym_6643 E < X := by
    have hm : ∀ m : F, S.aux_sym_6643 m < S.aux_sym_6643 2 →
        S.w d E ≤ S.w d ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.w d m → S.aux_sym_6643 E < X := by
      intro m hm hle
      rw [← map_mul] at hle
      have h7 := le_of_derivation_lem_78 K F D S d _ _ hle
      rw [map_mul] at h7
      refine h7.trans_lt ?_
      have hq : 0 < S.aux_sym_6643 ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
        hpos _ _ (mul_ne_zero (pow_ne_zero _ (div_ne_zero aux_sym_4153 aux_sym_8664)) (pow_ne_zero _ aux_sym_6910))
      calc S.aux_sym_6643 ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.aux_sym_6643 m
          < S.aux_sym_6643 ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.aux_sym_6643 2 := mul_lt_mul_of_pos_left hm hq
        _ = X := by rw [← h_step_18881, h_step_50962, map_mul, map_pow, map_pow]; ac_rfl
    rcases max_choice (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with hc | hc <;> rw [hc] at h_step_55963
    · exact hm _ (by rw [map_mul]; exact mul_lt_of_lt_one_right aux_sym_5848 hA2) h_step_55963
    · rcases max_choice (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with hc' | hc' <;>
        rw [hc'] at h_step_55963
      · exact hm _ (h42 _ h_step_41701) h_step_55963
      · exact hm _ (by rw [h_step_45589]; exact h42 _ h_step_41701) h_step_55963
  have h_step_39816 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]
    simp only [lam, aux_sym_68, smul_eq_mul]
    field_simp
    try ring
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(aux_sym_68 D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]
    simp only [aux_sym_68, smul_eq_mul]
    field_simp
    try ring
  have h_step_17129 := h_step_7034
  rw [aux_sym_644, if_pos hem] at h_step_17129
  have hpn : S.aux_sym_6643 (aux_sym_68 D a 0 1 / a 3 ^ 2) <
      S.aux_sym_6643 (lam D a) * S.aux_sym_6643 (a 1 / a 3 * (a 1 / a 3)) := by
    have e1 : aux_sym_2030 D S.aux_sym_6643 a = S.aux_sym_6643 (aux_sym_68 D a 0 1 / a 3 ^ 2) := by
      rw [aux_sym_2030, h_step_24993, map_div₀, map_pow]
    have e2 : aux_sym S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a = S.aux_sym_6643 (lam D a) * S.aux_sym_6643 (a 1 / a 3 * (a 1 / a 3)) := by
      rw [h_step_20981, h_step_16991, ← h_step_17229, map_mul]; ac_rfl
    rw [← e1, ← e2]; exact h_step_17129.1
  have h_step_53110 : S.aux_sym_6643 (D (a 0 / a 1) / (a 0 / a 1)) < L := by
    have e : D (a 0 / a 1) / (a 0 / a 1) =
        -(aux_sym_68 D a 0 1 / a 3 ^ 2 / (a 1 / a 3 * (a 1 / a 3)) / (a 0 / a 1)) := by
      rw [hDA]; field_simp; try ring
    have h_step_10293 : 0 < S.aux_sym_6643 (a 1 / a 3 * (a 1 / a 3)) :=
      hpos _ _ (mul_ne_zero (div_ne_zero aux_sym_4153 aux_sym_8664) (div_ne_zero aux_sym_4153 aux_sym_8664))
    rw [e, Valuation.map_neg, map_div₀, hA1, div_one, map_div₀, div_lt_iff₀ h_step_10293, ← h_step_17229]
    exact hpn
  obtain ⟨-, -, -, -, aux_sym_1810⟩ := alg_hom_iff_of_derivation_lem_4 K F D S
  have hsym := aux_sym_1810 d (a 0 / a 1) (a 1 / a 3) (div_ne_zero ha0 aux_sym_4153) (div_ne_zero aux_sym_4153 aux_sym_8664)
  rw [h_step_39816, h_step_17229] at hsym
  have h_step_33385 : S.aux_sym_6643 (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
      symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.aux_sym_6643 2 * L :=
    hsym.trans (mul_le_mul_right (max_le h_step_53110.le le_rfl) _)
  have huv : S.aux_sym_6643 (aux_decl_274 D S.δ0 a - aux_decl_274 D (S.δ d) a) < 1 := by
    have e : aux_decl_274 D S.δ0 a - aux_decl_274 D (S.δ d) a = 2 * (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
        symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) / lam D a * (-1) := by
      simp only [aux_decl_274]; ring
    rw [e]
    simp only [map_mul, map_div₀, Valuation.map_neg, map_one, mul_one]
    rw [h_step_17229, div_lt_one₀ hLp]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
          symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.aux_sym_6643 2 * (S.aux_sym_6643 2 * L) :=
          mul_le_mul_right h_step_33385 _
      _ < L := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_left hLp (by rw [← h4]; exact (h42 _ h_step_41701).trans h_step_41701)
  have hα : S.aux_sym_6643 (((a 0 / a 1) ^ 4 - 1) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ aux_sym_5848]; exact aux_sym_9466
  have h_step_1806 := lt_of_valuation_lem_118 S.aux_sym_6643 X (AuxStruct291 D a) (aux_sym_2142 D (S.δ d) a) (aux_decl_274 D S.δ0 a) (aux_decl_274 D (S.δ d) a)
    (((a 0 / a 1) ^ 4 - 1) / 2) (a 0 / a 1) E h_step_18881 aux_sym_6804 h_step_54353 hA1
    (by rw [h_step_45589]; exact (h42 _ h_step_41701).trans h_step_41701) h_step_41701 hα
    (by rw [h_step_41183]; simp only [AuxStruct291, aux_decl_274]; ring) h_step_4308 huv
  have h_step_18899 : aux_sym_1755 D a = lam D a ^ 2 * (aux_sym_246 a / a 3 ^ 8) / (2 * (a 1 / a 3) ^ 4) := by
    simp only [aux_sym_1755]; field_simp; try ring
  have aux_sym_5764 : S.w d (aux_sym_1755 D a) ≤ X := by
    have hp2 : aux_sym_7 D (S.w d) a ≤ X ^ 2 := by
      rw [← h_step_27246, aux_sym_2658]; exact le_max_of_le_left (le_max_right _ _)
    rw [aux_sym_7, h_step_54753, h_step_9380, h_step_16643, ← h_step_42921] at hp2
    rcases max_choice (S.w d (aux_sym_246 a / a 3 ^ 8)) (S.w d 4 * S.w d (a 1 / a 3) ^ 8) with hc | hc <;>
      rw [hc] at hp2
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (aux_sym_246 a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * S.w d (aux_sym_246 a / a 3 ^ 8)) = S.w d ((lam D a * (a 1 / a 3)) ^ 4 *
          (aux_sym_246 a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (aux_sym_246 a / a 3 ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (aux_sym_246 a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (aux_sym_246 a / a 3 ^ 8)) = aux_sym_1755 D a * AuxStruct291 D a := by
        rw [h_step_18899, AuxStruct291]; field_simp; try ring
      rw [e1, e2, map_mul, pow_two] at hp2
      exact le_of_mul_le_mul_right (hp2.trans (mul_le_mul_right h_step_37007 X)) h_step_40158
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (aux_sym_246 a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * (S.w d 4 * S.w d (a 1 / a 3) ^ 8)) = S.w d ((lam D a *
          (a 1 / a 3)) ^ 4 * (aux_sym_246 a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (aux_sym_246 a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8)) = aux_sym_1755 D a ^ 2 := by
        rw [h_step_18899]; field_simp; try ring
      rw [e1, e2, map_pow] at hp2
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hp2
  have hNN : S.w d (aux_sym_2142 D (S.δ d) a ^ 2 / AuxStruct291 D a) ≤ X := by
    rw [map_div₀, map_pow, h_step_11819, div_le_iff₀ h_step_40158, pow_two]
    exact mul_le_mul_right h_step_37007 X
  have hQ : Q D S.δ0 a = (AuxStruct291 D a * (aux_decl_274 D S.δ0 a ^ 2 + aux_decl_274 D S.δ0 a) -
      AuxStruct291 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) -
      aux_sym_2142 D (S.δ d) a ^ 2 / AuxStruct291 D a - aux_sym_2142 D (S.δ d) a) + aux_sym_1755 D a +
      aux_sym_2142 D (S.δ d) a ^ 2 / AuxStruct291 D a + aux_sym_2142 D (S.δ d) a + aux_sym_323 D a / 2 := by
    have e : aux_sym_1755 D a = AuxStruct291 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
      simp only [aux_sym_1755, AuxStruct291, aux_sym_246]; field_simp; try ring
    rw [e, Q]; ring
  rw [hQ]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (h_step_1003 _ h_step_1806).le aux_sym_5764) hNN) h_step_11819.le) (h_step_1003 _ aux_sym_7163).le

theorem lt_of_valuation_lem_11 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (t : F)
    (ht : w t ≤ 1) (hq : w (t ^ 2 + 2 * t) < 1) : w t < 1 := by
  by_contra h
  have h1 : w t = 1 := le_antisymm ht (not_lt.1 h)
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, h1, one_pow, mul_one]; exact h2
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, h1, one_pow] at hq
  exact lt_irrefl _ hq

theorem le_of_valuation_lem_67 {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (hq : w (t ^ 2 + 2 * t) ≤ w 4) : w t ≤ w 2 := by
  by_contra h
  rw [not_le] at h
  have h0 : 0 < w t := lt_of_le_of_lt zero_le h
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, sq]; exact mul_lt_mul_of_pos_right h h0
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow,
    show (4 : F) = 2 ^ 2 by norm_num, map_pow] at hq
  exact absurd hq (not_le.2 (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem le_of_valuation_lem_435 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h_step_21241 : w (A ^ 8 - 1) ≤ w 4) :
    w (A ^ 4 - 1) ≤ w 2 ∧ w (A ^ 2 - 1) < 1 ∧ w (A - 1) < 1 := by
  have h4 : w (A ^ 4 - 1) ≤ w 2 :=
    le_of_valuation_lem_67 w _ (by rw [show (A ^ 4 - 1) ^ 2 + 2 * (A ^ 4 - 1) = A ^ 8 - 1 by ring]; exact h_step_21241)
  have hle : ∀ B : F, w B = 1 → w (B - 1) ≤ 1 := fun B hB =>
    (Valuation.map_sub _ _ _).trans (by rw [hB, map_one, max_self])
  have hA2 : w (A ^ 2 - 1) < 1 := lt_of_valuation_lem_11 w h2 _ (hle _ (by rw [map_pow, hA, one_pow]))
    (by rw [show (A ^ 2 - 1) ^ 2 + 2 * (A ^ 2 - 1) = A ^ 4 - 1 by ring]
        exact lt_of_le_of_lt h4 h2)
  exact ⟨h4, hA2, lt_of_valuation_lem_11 w h2 _ (hle _ hA)
    (by rw [show (A - 1) ^ 2 + 2 * (A - 1) = A ^ 2 - 1 by ring]; exact hA2)⟩

theorem eq_of_derivation_lem_483 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hb : aux_sym_246 a ≠ 0) :
    D (aux_sym_246 a / a 3 ^ 8) / (aux_sym_246 a / a 3 ^ 8) = 8 * lam D a -
      8 * (a 0 / a 1) ^ 8 * (aux_sym_68 D a 0 1 / (a 0 * a 1)) / ((a 0 / a 1) ^ 8 - 1) := by
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  have hA : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp
  rw [hA, Derivation.leibniz_div]
  simp only [aux_sym_246, lam, aux_sym_68, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_568 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    aux_sym_1755 D a = AuxStruct291 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
  unfold aux_sym_1755 AuxStruct291 aux_sym_246; field_simp; ring

theorem alg_hom_lt_of_derivation_lem_6 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_step_2799 : aux_sym_9970 D a) (aux_sym_10493 : Flat S a X) (hst : auxDef_11277 S a L) (hem : aux_sym S.aux_sym_6643 a < 1)
    (aux_sym_1930 : ¬ aux_sym_7087 S.aux_sym_6643 a) (hn : aux_sym_7087 (S.w d0) a) (aux_sym_9300 : AuxNs297) (h1 : X = S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 4 * L ^ 2) :
    ∃ c c' : K, S.aux_sym_6643 (algebraMap K F c) = X ∧
      S.aux_sym_6643 (aux_sym_1755 D a * AuxStruct291 D a - algebraMap K F c' * AuxStruct291 D a + algebraMap K F c ^ 2) < X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, aux_sym_3145, hnb, h_step_3470, hz2, h_step_46842, hN⟩ :=
    le_of_derivation_lem_64 K F D S a X L d0 h_step_2799 aux_sym_10493 hst hem aux_sym_1930 hn
  obtain ⟨-, -, aux_sym_5044, aux_sym_9466, aux_sym_1810⟩ := alg_hom_iff_of_derivation_lem_4 K F D S
  have h_step_54353 : X ≠ 0 := aux_sym_10493.1
  have h_step_36992 : aux_sym_9748 X = 0 := aux_sym_10493.2.1
  have h_step_24650 : (0 : Γ) < X := zero_lt_iff.2 h_step_54353
  have ha := h_step_2799.ne
  have ha0 := ha 0
  have aux_sym_4153 := ha 1
  have aux_sym_8664 := ha 3
  have hw0 : ∀ {g : F}, g ≠ 0 → S.aux_sym_6643 g ≠ 0 := fun hg => (Valuation.ne_zero_iff _).2 hg
  have h2 : S.aux_sym_6643 2 < 1 := S.small
  have h_step_41701 : (0 : Γ) < S.aux_sym_6643 2 := zero_lt_iff.2 (hw0 two_ne_zero)
  have h4 : S.aux_sym_6643 4 = S.aux_sym_6643 2 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
  have h42 : S.aux_sym_6643 4 < S.aux_sym_6643 2 := by rw [h4]; exact mul_lt_of_lt_one_left h_step_41701 h2
  have h_step_22870 : S.aux_sym_6643 4 < 1 := h42.trans h2
  have h_step_21241 : S.aux_sym_6643 8 ≤ 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_one' h2.le h_step_22870.le
  have h_step_35814 : S.aux_sym_6643 (a 0) ≤ aux_sym_4 S.aux_sym_6643 a :=
    Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ 0)
  have h_step_22516 : S.aux_sym_6643 (a 1) ≤ aux_sym_4 S.aux_sym_6643 a :=
    Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ 1)
  have h_step_24993 : aux_sym_4 S.aux_sym_6643 a ≠ 0 := fun h => hw0 (ha 0) (le_antisymm (h ▸ h_step_35814) zero_le)
  have h_step_16991 : aux_sym S.aux_sym_6643 a ≠ 0 := by
    unfold aux_sym
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hw0 (ha 0)))
      (le_max_left _ _))) h_step_24993
  have h_step_53955 : aux_sym_5 S.aux_sym_6643 a < S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 8 := by
    rw [hnb]; exact mul_lt_mul_of_pos_right h42 (pow_pos (zero_lt_iff.2 h_step_16991) 8)
  obtain ⟨-, h2n, h_step_27707, aux_sym_6910, -⟩ := le_of_valuation_derivation_lem_27 K F D S.aux_sym_6643 S.δ0 a h2 h_step_2799 hem h_step_3470 h_step_53955
  have h_step_48424 : aux_sym S.aux_sym_6643 a = S.aux_sym_6643 (a 1 / a 3) := by
    unfold aux_sym; rw [aux_sym_3145, max_self, ← h_step_27707, map_div₀]
  have aux_sym_9897 : aux_sym_43 S.aux_sym_6643 a = aux_sym S.aux_sym_6643 a := by
    unfold aux_sym_43 aux_sym; rw [h2n, h_step_27707, max_self, min_eq_left (max_le h_step_35814 h_step_22516)]
  have h_step_41741 : lam D a ≠ 0 :=
    div_ne_zero (h_step_2799.aux_sym_8187 3 1 (by decide)) (mul_ne_zero (ha 1) (ha 3))
  have h_step_17229 : S.aux_sym_6643 (lam D a) ≠ 0 := hw0 h_step_41741
  have hL : L = S.aux_sym_6643 (lam D a) := by
    have := hst.1; unfold auxDef_189 at this
    rw [aux_sym_9897, ← aux_sym_6910, mul_div_cancel_right₀ _ h_step_16991] at this; exact this.symm
  have h_step_12481 : X = S.aux_sym_6643 (AuxStruct291 D a) := by
    rw [h1, h_step_48424, hL]; unfold AuxStruct291; simp only [map_mul, map_pow]
  have aux_sym_7333 : S.aux_sym_6643 (a 1 / a 3) ≠ 0 := hw0 (div_ne_zero (ha 1) (ha 3))
  have hM1 : S.aux_sym_6643 (a 1 / a 3) < 1 := h_step_48424 ▸ hem
  have h_step_40140 : auxDef_5415 D S.aux_sym_6643 S.δ0 a = aux_sym_6 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a := by
    have hc : aux_sym_2658 D S.aux_sym_6643 S.δ0 a ≤ (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a) ^ 2) ^ 2 := by
      rw [hz2, ← aux_sym_6910, h_step_48424, h_step_12481]
      apply le_of_eq
      congr 1
      rw [show AuxStruct291 D a = 2 * (a 1 / a 3 * (lam D a * (a 1 / a 3))) ^ 2 by unfold AuxStruct291; ring]
      simp only [map_mul, map_pow]
    simp only [auxDef_5415, hc, ↓reduceIte]
  have hnn : aux_sym_6 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a ≤ S.aux_sym_6643 2 * X := h_step_40140 ▸ h_step_46842
  have h_step_10023 : S.aux_sym_6643 (a 0 / a 3) = S.aux_sym_6643 (a 1 / a 3) := by rw [map_div₀, map_div₀, aux_sym_3145]
  have hq : S.aux_sym_6643 (aux_sym_68 D a 0 1 / (a 0 * a 1)) ≤ S.aux_sym_6643 (4 * (a 1 / a 3) * lam D a) := by
    have hpn : S.aux_sym_6643 (aux_sym_68 D a 0 1) / aux_sym_4 S.aux_sym_6643 a ^ 2 ≤ aux_sym_6 D S.aux_sym_6643 a := by
      unfold aux_sym_6; exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    have h := (mul_le_mul_of_nonneg_right hpn zero_le).trans hnn
    have e1 : S.aux_sym_6643 (aux_sym_68 D a 0 1) / aux_sym_4 S.aux_sym_6643 a ^ 2 * aux_sym_2 D S.aux_sym_6643 a =
        S.aux_sym_6643 (aux_sym_68 D a 0 1 / (a 0 * a 1)) * S.aux_sym_6643 (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      have aux_sym_3055 := hw0 (ha 1)
      have aux_sym_9490 := hw0 (ha 3)
      rw [← h_step_27707, ← aux_sym_6910, h_step_48424]
      simp only [map_mul, map_div₀, map_pow, aux_sym_3145]
      field_simp
    have e2 : S.aux_sym_6643 2 * X =
        S.aux_sym_6643 (4 * (a 1 / a 3) * lam D a) * S.aux_sym_6643 (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      rw [h_step_12481, ← map_mul, ← map_mul]
      exact congrArg S.aux_sym_6643 (by unfold AuxStruct291; ring)
    rw [e1, e2] at h
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (hw0 (mul_ne_zero
      (div_ne_zero (ha 1) (ha 3)) (mul_ne_zero (pow_ne_zero 2 (div_ne_zero (ha 1) (ha 3)))
      h_step_41741))))).1 h
  have hA1 : S.aux_sym_6643 (a 0 / a 1) = 1 := by rw [map_div₀, aux_sym_3145, div_self (hw0 (ha 1))]
  have h_step_45589 : S.aux_sym_6643 ((a 0 / a 1) ^ 8 - 1) = S.aux_sym_6643 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = aux_sym_246 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      unfold aux_sym_246; field_simp
    have h_step_38445 : S.aux_sym_6643 (aux_sym_246 a / a 3 ^ 8) = S.aux_sym_6643 4 * S.aux_sym_6643 (a 1 / a 3) ^ 8 := by
      rw [← h_step_48424, ← hnb]; unfold aux_sym_5; rw [← h_step_27707, map_div₀, map_pow]
    rw [e, map_div₀, h_step_38445, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero 8 aux_sym_7333)]
  obtain ⟨h_step_14865, h_step_37619, h_step_29660⟩ := le_of_valuation_lem_435 S.aux_sym_6643 h2 (a 0 / a 1) hA1 h_step_45589.le
  have h_step_19541 : (0 : Γ) < S.aux_sym_6643 4 := zero_lt_iff.2 (hw0 (by norm_num : (4 : F) ≠ 0))
  have h_step_30767 : (0 : Γ) < S.aux_sym_6643 ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
    zero_lt_iff.2 (hw0 (mul_ne_zero (pow_ne_zero 4 (div_ne_zero aux_sym_4153 aux_sym_8664)) (pow_ne_zero 2 h_step_41741)))
  have h_step_30188 : S.aux_sym_6643 (AuxStruct291 D a) = X := h_step_12481.symm
  have h_step_18941 : S.aux_sym_6643 (AuxStruct291 D a) = S.aux_sym_6643 2 * S.aux_sym_6643 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
    rw [← map_mul]; exact congrArg S.aux_sym_6643 (by unfold AuxStruct291; ring)
  have hE := le_of_valuation_derivation_lem_60 K F D S.aux_sym_6643 S.δ0 a h2 S.aux_sym_1668 (aux_sym_9300 K F S.aux_sym_6643 S.δ0 h2 S.aux_sym_1668).2 h_step_2799 h_step_29660
  obtain ⟨R, h_step_40938⟩ : ∃ R : F, R = (a 1 / a 3) ^ 4 * lam D a ^ 2 *
      ((a 0 / a 1) ^ 8 * (4 * symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) := ⟨_, rfl⟩
  rw [← h_step_40938] at hE
  have h_step_42370 : S.aux_sym_6643 (aux_sym_2142 D S.δ0 a - R) < X := by
    refine hE.trans_lt ?_
    rw [h_step_12481, h_step_18941, mul_comm (S.aux_sym_6643 2)]
    refine mul_lt_mul_of_pos_left (max_lt ?_ (max_lt h42 (h_step_45589 ▸ h42))) h_step_30767
    rw [map_mul]; exact mul_lt_of_lt_one_right h_step_41701 h_step_37619
  have h_step_3819 : R = AuxStruct291 D a * ((a 0 / a 1) ^ 8 * aux_decl_274 D S.δ0 a + ((a 0 / a 1) ^ 4 - 1) / 2) := by
    rw [h_step_40938]; unfold AuxStruct291 aux_decl_274; field_simp; ring
  have hbe : aux_sym_246 a ≠ 0 := fun h => h_step_2799.off.1 (sub_eq_zero.1 h)
  have hg0 : aux_sym_246 a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero 8 aux_sym_8664)
  have aux_sym_8602 : a 1 / a 3 ≠ 0 := div_ne_zero aux_sym_4153 aux_sym_8664
  have h_step_32202 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    unfold lam aux_sym_68; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hq4 : S.aux_sym_6643 (aux_sym_68 D a 0 1 / (a 0 * a 1)) ≤ S.aux_sym_6643 4 * S.aux_sym_6643 (lam D a) := by
    refine hq.trans ?_
    rw [map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le hM1.le) zero_le
  have hlg : S.aux_sym_6643 (D (aux_sym_246 a / a 3 ^ 8) / (aux_sym_246 a / a 3 ^ 8)) ≤ S.aux_sym_6643 (lam D a) := by
    rw [eq_of_derivation_lem_483 D a aux_sym_4153 aux_sym_8664 hbe]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left zero_le h_step_21241
    · rw [map_div₀, h_step_45589, div_le_iff₀ h_step_19541, map_mul, map_mul, map_pow, hA1, one_pow, mul_one]
      calc S.aux_sym_6643 8 * S.aux_sym_6643 (aux_sym_68 D a 0 1 / (a 0 * a 1)) ≤ 1 * (S.aux_sym_6643 4 * S.aux_sym_6643 (lam D a)) :=
            mul_le_mul' h_step_21241 hq4
        _ = S.aux_sym_6643 (lam D a) * S.aux_sym_6643 4 := by rw [one_mul, mul_comm]
  have h_step_3918 : ∀ d, S.w d (aux_sym_2142 D S.δ0 a) ≤ S.aux_sym_6643 (aux_sym_2142 D S.δ0 a) := by
    intro d
    obtain ⟨-, -, -, -, -, h_step_3918⟩ := hdir d
    have e : aux_sym_2142 D S.δ0 a - aux_sym_2142 D (S.δ d) a = aux_sym_246 a * lam D a / (a 1 ^ 4 * a 3 ^ 4) *
        ((symbol D S.δ0 (aux_sym_246 a / a 3 ^ 8) (a 1 / a 3) -
          symbol D (S.δ d) (aux_sym_246 a / a 3 ^ 8) (a 1 / a 3)) / 2) := by
      unfold aux_sym_2142; ring
    have hs : S.aux_sym_6643 ((symbol D S.δ0 (aux_sym_246 a / a 3 ^ 8) (a 1 / a 3) -
        symbol D (S.δ d) (aux_sym_246 a / a 3 ^ 8) (a 1 / a 3)) / 2) ≤ S.aux_sym_6643 (lam D a) := by
      rw [map_div₀, div_le_iff₀ h_step_41701, Valuation.map_sub_swap, mul_comm]
      exact (aux_sym_1810 d _ _ hg0 aux_sym_8602).trans (mul_le_mul_of_nonneg_left
        (max_le hlg (le_of_eq (congrArg S.aux_sym_6643 h_step_32202))) zero_le)
    have aux_sym_2158 : aux_sym_246 a * lam D a / (a 1 ^ 4 * a 3 ^ 4) * lam D a =
        ((a 0 / a 1) ^ 8 - 1) * ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
      unfold aux_sym_246; field_simp
    have hdiff : S.aux_sym_6643 (aux_sym_2142 D S.δ0 a - aux_sym_2142 D (S.δ d) a) < X := by
      rw [e, map_mul]
      calc _ ≤ S.aux_sym_6643 (aux_sym_246 a * lam D a / (a 1 ^ 4 * a 3 ^ 4)) * S.aux_sym_6643 (lam D a) :=
            mul_le_mul_of_nonneg_left hs zero_le
        _ = S.aux_sym_6643 4 * S.aux_sym_6643 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
            rw [← map_mul, aux_sym_2158, map_mul, h_step_45589]
        _ < S.aux_sym_6643 2 * S.aux_sym_6643 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := mul_lt_mul_of_pos_right h42 h_step_30767
        _ = X := by rw [h_step_12481, h_step_18941]
    have h' := (aux_sym_5044 d _ X h_step_36992).1 hdiff
    rw [hN, ← sub_add_cancel (aux_sym_2142 D S.δ0 a) (aux_sym_2142 D (S.δ d) a)]
    exact Valuation.map_add_le _ h'.le h_step_3918.le
  have aux_sym_6804 : aux_sym_2142 D S.δ0 a ≠ 0 := fun h => h_step_54353 (by rw [← hN, h, map_zero])
  obtain ⟨k, hk, h_step_35146⟩ := aux_sym_9466 _ aux_sym_6804 h_step_3918
  rw [hN] at hk h_step_35146
  have h_step_17269 : ∀ d, S.w d (Q D S.δ0 a) ≤ X := fun d => by
    by_cases hd : aux_sym_2658 D (S.w d) (S.δ d) a ≤
        (S.w d 2 * (aux_sym (S.w d) a * aux_sym_2 D (S.w d) a) ^ 2) ^ 2
    · exact le_of_derivation_lem_26 K F D S a X L d0 h_step_2799 aux_sym_10493 hst hem aux_sym_1930 hn aux_sym_9300 h1 d hd
    · exact le_of_derivation_lem_18 K F D S a X L d0 h_step_2799 aux_sym_10493 hst hem aux_sym_1930 hn aux_sym_9300 h1 d hd
  obtain ⟨aux_sym_8218, h_step_9736⟩ : ∃ aux_sym_8218 : K, S.aux_sym_6643 (Q D S.δ0 a - algebraMap K F aux_sym_8218) < X := by
    rcases lt_trichotomy (S.aux_sym_6643 (Q D S.δ0 a)) X with hlt | heq | hgt
    · exact ⟨0, by rwa [map_zero, sub_zero]⟩
    · have h_step_17208 : Q D S.δ0 a ≠ 0 := fun h => h_step_54353 (by rw [← heq, h, map_zero])
      obtain ⟨c, -, hc⟩ := aux_sym_9466 _ h_step_17208 (fun d => (h_step_17269 d).trans heq.ge)
      exact ⟨c, hc.trans_eq heq⟩
    · exact absurd (h_step_17269 d0) (not_le.2 ((aux_sym_5044 d0 _ X h_step_36992).2 hgt))
  refine ⟨k, k - aux_sym_8218, hk, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : F, u = ((a 0 / a 1) ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : F, b = aux_decl_274 D S.δ0 a := ⟨_, rfl⟩
  have hu1 : S.aux_sym_6643 u ≤ 1 := by rw [hu, map_div₀, div_le_one₀ h_step_41701]; exact h_step_14865
  have hR : S.aux_sym_6643 R ≤ X := by
    rw [show R = aux_sym_2142 D S.δ0 a - (aux_sym_2142 D S.δ0 a - R) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hN.le h_step_42370.le)
  have h_step_47151 : S.aux_sym_6643 (AuxStruct291 D a * b) ≤ X := by
    have e : AuxStruct291 D a * b * (a 0 / a 1) ^ 8 = R - AuxStruct291 D a * u := by rw [h_step_3819, hu, hb]; ring
    have h := congrArg S.aux_sym_6643 e
    rw [map_mul (S.aux_sym_6643) (AuxStruct291 D a * b), map_pow, hA1, one_pow, mul_one] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans (max_le hR ?_)
    rw [map_mul, h_step_30188]; exact mul_le_of_le_one_right zero_le hu1
  have h_step_16686 : S.aux_sym_6643 (R - AuxStruct291 D a * (b + u)) < X := by
    rw [show R - AuxStruct291 D a * (b + u) = AuxStruct291 D a * b * ((a 0 / a 1) ^ 8 - 1) by rw [h_step_3819, hu, hb]; ring,
      map_mul, h_step_45589]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_step_47151 zero_le) (mul_lt_of_lt_one_right h_step_24650 h_step_22870)
  have h_step_13760 : S.aux_sym_6643 (AuxStruct291 D a * (b + u) - algebraMap K F k) < X := by
    rw [show AuxStruct291 D a * (b + u) - algebraMap K F k = (aux_sym_2142 D S.δ0 a - algebraMap K F k) -
      (aux_sym_2142 D S.δ0 a - R) - (R - AuxStruct291 D a * (b + u)) by ring]
    exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ h_step_35146 h_step_42370) h_step_16686
  have h_step_49706 : S.aux_sym_6643 (AuxStruct291 D a * (b + u) + algebraMap K F k) ≤ X := by
    rw [show AuxStruct291 D a * (b + u) + algebraMap K F k =
      (AuxStruct291 D a * (b + u) - algebraMap K F k) + 2 * algebraMap K F k by ring]
    refine Valuation.map_add_le _ h_step_13760.le ?_
    rw [map_mul, hk]; exact mul_le_of_le_one_left zero_le h2.le
  have aux_sym_7163 : S.aux_sym_6643 (aux_sym_323 D a / 2) < X := by
    have aux_sym_7858 : S.aux_sym_6643 (aux_sym_323 D a) ≤ S.aux_sym_6643 (2 * AuxStruct291 D a) * S.aux_sym_6643 (a 1 / a 3) := by
      have e : S.aux_sym_6643 (aux_sym_323 D a) = S.aux_sym_6643 (lam D a) * S.aux_sym_6643 (aux_sym_68 D a 0 1 / (a 0 * a 1)) *
          S.aux_sym_6643 ((a 1 / a 3) ^ 4) := by
        unfold aux_sym_323; rw [map_mul, map_mul, map_mul, map_pow (S.aux_sym_6643) (a 0 / a 1), hA1, one_pow,
          mul_one]
      have e' : S.aux_sym_6643 (2 * AuxStruct291 D a) * S.aux_sym_6643 (a 1 / a 3) = S.aux_sym_6643 (lam D a) *
          S.aux_sym_6643 (4 * (a 1 / a 3) * lam D a) * S.aux_sym_6643 ((a 1 / a 3) ^ 4) := by
        rw [← map_mul, ← map_mul, ← map_mul]
        exact congrArg S.aux_sym_6643 (by unfold AuxStruct291; ring)
      rw [e, e']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq zero_le) zero_le
    have h : S.aux_sym_6643 (aux_sym_323 D a / 2) * S.aux_sym_6643 2 < X * S.aux_sym_6643 2 := by
      rw [← map_mul, div_mul_cancel₀ _ two_ne_zero, h_step_12481, mul_comm, ← map_mul]
      exact lt_of_le_of_lt aux_sym_7858 (mul_lt_of_lt_one_right
        (zero_lt_iff.2 (hw0 (mul_ne_zero two_ne_zero (fun h => h_step_54353 (by rw [h_step_12481, h, map_zero])))))
        hM1)
    exact (mul_lt_mul_iff_of_pos_right h_step_41701).1 h
  have aux_sym_5764 := eq_of_derivation_lem_568 D a aux_sym_4153 aux_sym_8664
  rw [← hu] at aux_sym_5764
  have hQ : Q D S.δ0 a = AuxStruct291 D a * (b ^ 2 + b) + aux_sym_323 D a / 2 := by rw [hb]; rfl
  rw [map_sub, show aux_sym_1755 D a * AuxStruct291 D a - (algebraMap K F k - algebraMap K F aux_sym_8218) * AuxStruct291 D a +
      algebraMap K F k ^ 2 =
      (AuxStruct291 D a * (b + u) - algebraMap K F k) * (AuxStruct291 D a * (b + u) + algebraMap K F k) +
        2 * algebraMap K F k ^ 2 + AuxStruct291 D a * (AuxStruct291 D a * (b + u) - algebraMap K F k) -
        AuxStruct291 D a * (Q D S.δ0 a - algebraMap K F aux_sym_8218) + AuxStruct291 D a * (aux_sym_323 D a / 2) -
        2 * AuxStruct291 D a * (AuxStruct291 D a * b) * u by rw [aux_sym_5764, hQ]; ring]
  have h_step_26865 : (0 : Γ) < X * X := mul_pos h_step_24650 h_step_24650
  rw [sq X]
  refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h_step_13760 h_step_49706 zero_le h_step_24650
  · rw [map_mul, map_pow, hk, sq]; exact mul_lt_of_lt_one_left h_step_26865 h2
  · rw [map_mul, h_step_30188]; exact mul_lt_mul_of_pos_left h_step_13760 h_step_24650
  · rw [map_mul, h_step_30188]; exact mul_lt_mul_of_pos_left h_step_9736 h_step_24650
  · rw [map_mul, h_step_30188]; exact mul_lt_mul_of_pos_left aux_sym_7163 h_step_24650
  · rw [map_mul, map_mul, map_mul, h_step_30188]
    calc S.aux_sym_6643 2 * X * S.aux_sym_6643 (AuxStruct291 D a * b) * S.aux_sym_6643 u ≤ S.aux_sym_6643 2 * X * X * 1 :=
          mul_le_mul' (mul_le_mul_of_nonneg_left h_step_47151 zero_le) hu1
      _ < X * X := by rw [mul_one, mul_assoc]; exact mul_lt_of_lt_one_left h_step_26865 h2

theorem aux_eq_lem_7461 (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 →
      (x < y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y < aux_sym_9748 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y) (ho : aux_sym_9748 x = aux_sym_9748 y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | h'
    · exact absurd hl (ne_of_lt h')
    · exact absurd ho (ne_of_gt h'.2)
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | h'
    · exact absurd hl.symm (ne_of_lt h')
    · exact absurd ho (ne_of_lt h'.2)

theorem alg_hom_eq_of_derivation_lem_37 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y < aux_sym_9748 x)))
    (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.aux_sym_6643 (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have aux_sym_8036 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  exact aux_eq_lem_7461 hlt ((Valuation.ne_zero_iff _).2 aux_sym_8036) ((Valuation.ne_zero_iff _).2 aux_sym_8036)
    (S.size d _) (by rw [S.const d c, S.aux_sym_4058])

theorem aux_eq_lem_14212 {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le hn))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le hn))

theorem eq_of_valuation_lem_223 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w (x ^ 8 - 1) < 1) :
    w x = 1 := by
  have h1 : w (x ^ 8 - 1) < w 1 := by rwa [Valuation.map_one]
  have h_step_21241 : w (x ^ 8) = 1 := by
    rw [← sub_add_cancel (x ^ 8) 1, Valuation.map_add_eq_of_lt_right _ h1, Valuation.map_one]
  have h_step_46257 : w x ^ 8 = 1 ^ 8 := by rw [one_pow, ← Valuation.map_pow, h_step_21241]
  exact aux_eq_lem_14212 (by norm_num) h_step_46257

theorem eq_of_valuation_lem_230 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hxy : y - x = 2)
    (hp : w x * w y = w 2 ^ 2) : w x = w 2 ∧ w y = w 2 := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_left _ h]
    have h1 : w x * w y < w y * w y := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [hp, hy, ← sq] at h1
    exact lt_irrefl _ h1
  · rw [← h, ← sq] at hp
    have hx := aux_eq_lem_14212 two_ne_zero hp
    exact ⟨hx, h ▸ hx⟩
  · exfalso
    have hx : w x = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_right _ h]
    have h1 : w y * w x < w x * w x := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [mul_comm, hp, hx, ← sq] at h1
    exact lt_irrefl _ h1

theorem eq_of_valuation_lem_172 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    aux_sym_4 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  unfold aux_sym_4
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem lt_of_valuation_derivation_lem_76 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (h_step_2799 : aux_sym_9970 D a) (hem : aux_sym w a < 1) :
    max (w (a 0)) (w (a 1)) < w (a 3) ∧ w (a 2) = w (a 3) ∧ aux_sym_4 w a = w (a 3) := by
  have hnA := eq_of_valuation_lem_172 w a
  have hpos : 0 < aux_sym_4 w a := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (h_step_2799.ne 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm : max (w (a 0)) (w (a 1)) < aux_sym_4 w a := by
    have e : max (w (a 0)) (w (a 1)) = aux_sym w a * aux_sym_4 w a := by
      rw [aux_sym, div_mul_cancel₀ _ hpos.ne']
    rw [e]
    exact mul_lt_of_lt_one_left hpos hem
  have h23 : aux_sym_4 w a = max (w (a 2)) (w (a 3)) := by
    rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [hnA, max_eq_right h]
    · rw [hnA, max_eq_left h] at hm
      exact absurd hm (lt_irrefl _)
  rw [h23] at hm
  have hbe : w (a 2 ^ 8 - a 3 ^ 8) < max (w (a 2)) (w (a 3)) ^ 8 := by
    have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination (-1 : F) * h_step_2799.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_) <;> rw [Valuation.map_pow] <;>
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hm) zero_le (by norm_num)
  rcases lt_trichotomy (w (a 2)) (w (a 3)) with h | h | h
  · exfalso
    have h_step_21241 : w (a 2 ^ 8) < w (a 3 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_step_21241, Valuation.map_pow, max_eq_right h.le] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h, ?_⟩
    · rw [h, max_self] at hm
      exact hm
    · rw [h23, h, max_self]
  · exfalso
    have h_step_21241 : w (a 3 ^ 8) < w (a 2 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_step_21241, Valuation.map_pow, max_eq_left h.le] at hbe
    exact lt_irrefl _ hbe

theorem lt_of_derivation_alg_hom_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (X : Γ) (hX : X ≠ 0) (h_step_21165 : aux_sym_9748 X = 0) (y M : F) (c : K)
    (hc : S.aux_sym_6643 (algebraMap K F c) = X) (hy : S.aux_sym_6643 y = X)
    (hs : ∀ d, S.w d (y * y + y * M + algebraMap K F c ^ 2) < X * X)
    (hp : ∃ d, X < S.w d M) : ∃ d, X < S.w d M ∧ X < S.w d y := by
  obtain ⟨-, hlt, hdir, hres, -⟩ := alg_hom_iff_of_derivation_lem_4 K F D S
  have h_step_54353 : 0 < X := zero_lt_iff.2 hX
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X * X := fun d => by
    rw [Valuation.map_pow, alg_hom_eq_of_derivation_lem_37 S hlt, hc, sq]
  by_contra hno
  push Not at hno
  have hle : ∀ d, S.w d y ≤ X := by
    intro d
    by_cases hpd : X < S.w d M
    · exact hno d hpd
    push Not at hpd
    by_contra hgt
    push Not at hgt
    have h_step_17688 : X * X < S.w d (y * y) := by
      rw [Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right hgt h_step_54353) (mul_lt_mul_of_pos_left hgt (h_step_54353.trans hgt))
    have h_step_9341 : S.w d (y * M) < S.w d (y * y) := by
      rw [Valuation.map_mul, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpd zero_le)
        (mul_lt_mul_of_pos_left hgt (h_step_54353.trans hgt))
    have h1 : S.w d (y * y + y * M) = S.w d (y * y) := Valuation.map_add_eq_of_lt_left _ h_step_9341
    have aux_sym_514 : S.w d (algebraMap K F c ^ 2) < S.w d (y * y + y * M) := by
      rw [hcd, h1]
      exact h_step_17688
    have h2 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * y) := by
      rw [Valuation.map_add_eq_of_lt_left _ aux_sym_514, h1]
    exact absurd (hs d) (not_lt.2 (by rw [h2]; exact h_step_17688.le))
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hy
    exact hX hy.symm
  obtain ⟨k, hk, hyk⟩ := hres y hy0 (fun d => by rw [hy]; exact hle d)
  have h_step_33282 : ∀ d, S.w d y = X := by
    intro d
    have h1 : S.w d (y - algebraMap K F k) < X := (hdir d _ X h_step_21165).1 (by rw [← hy]; exact hyk)
    have h2 : S.w d (algebraMap K F k) = X := by rw [alg_hom_eq_of_derivation_lem_37 S hlt, hk, hy]
    have h3 : S.w d (y - algebraMap K F k) < S.w d (algebraMap K F k) := by
      rw [h2]
      exact h1
    rw [← sub_add_cancel y (algebraMap K F k), Valuation.map_add_eq_of_lt_right _ h3, h2]
  obtain ⟨d, hd⟩ := hp
  have h_step_9341 : X * X < S.w d (y * M) := by
    rw [Valuation.map_mul, h_step_33282 d]
    exact mul_lt_mul_of_pos_left hd h_step_54353
  have h_step_17688 : S.w d (y * y + algebraMap K F c ^ 2) ≤ X * X := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq ?_) (hcd d).le)
    rw [Valuation.map_mul, h_step_33282 d]
  have h_step_25190 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * M) := by
    have e : y * y + y * M + algebraMap K F c ^ 2 = y * M + (y * y + algebraMap K F c ^ 2) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt h_step_17688 h_step_9341)]
  exact absurd (hs d) (not_lt.2 (by rw [h_step_25190]; exact h_step_9341.le))

theorem eq_zero_of_derivation_alg_hom_lem_10 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_step_2799 : aux_sym_9970 D a) (aux_sym_10493 : Flat S a X) (hst : auxDef_11277 S a L) (hem : aux_sym S.aux_sym_6643 a < 1)
    (aux_sym_1930 : ¬ aux_sym_7087 S.aux_sym_6643 a) (hn : aux_sym_7087 (S.w d0) a) (h1 : X = S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 4 * L ^ 2)
    (hc : ∃ c c' : K, S.aux_sym_6643 (algebraMap K F c) = X ∧
      S.aux_sym_6643 (aux_sym_1755 D a * AuxStruct291 D a - algebraMap K F c' * AuxStruct291 D a + algebraMap K F c ^ 2) < X ^ 2) :
    (∃ d, auxDef_6348 S a d ∧ S.w d (aux_sym_1755 D a) = X) ∨
      (∃ d d', d ≠ d' ∧ auxDef_6348 S a d ∧ auxDef_6348 S a d') ∧ ∀ d, aux_sym_9748 (aux_sym_5 (S.w d) a) = 0 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hmul, hlt, hdir, hres, -⟩ := alg_hom_iff_of_derivation_lem_4 K F D S
  obtain ⟨h_step_14542, aux_sym_3145, h_step_53090, h_step_27379, -⟩ := le_of_derivation_lem_64 K F D S a X L d0 h_step_2799 aux_sym_10493 hst hem aux_sym_1930 hn
  have hX : X ≠ 0 := aux_sym_10493.1
  have h_step_21165 : aux_sym_9748 X = 0 := aux_sym_10493.2.1
  have h_step_54353 : 0 < X := zero_lt_iff.2 hX
  have aux_sym_8036 : ∀ i, a i ≠ 0 := h_step_2799.ne
  have aux_sym_4153 : a 1 ≠ 0 := aux_sym_8036 1
  have aux_sym_8664 : a 3 ≠ 0 := aux_sym_8036 3
  have aux_sym_6589 : ∀ (w : Valuation F Γ) (g : F), g ≠ 0 → w g ≠ 0 :=
    fun w g hg => (Valuation.ne_zero_iff w).2 hg
  have hE : a 1 / a 3 ≠ 0 := div_ne_zero aux_sym_4153 aux_sym_8664
  have h_step_39519 : ∀ w : Valuation F Γ, w (a 1 / a 3) ≠ 0 := fun w => aux_sym_6589 w _ hE
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_41701 : S.aux_sym_6643 2 ≠ 0 := aux_sym_6589 _ _ two_ne_zero
  have hcon : ∀ d (c : K), S.w d (algebraMap K F c) = S.aux_sym_6643 (algebraMap K F c) :=
    alg_hom_eq_of_derivation_lem_37 S hlt
  have aux_sym_514 : ∀ d, S.w d 2 = S.aux_sym_6643 2 := fun d => by
    have h := hcon d 2
    rwa [map_ofNat] at h
  have h_step_8279 : ∀ d, S.w d 4 = S.aux_sym_6643 4 := fun d => by
    have h := hcon d 4
    rwa [map_ofNat] at h
  have h4 : S.aux_sym_6643 4 = S.aux_sym_6643 2 ^ 2 := by rw [← Valuation.map_pow]; norm_num
  have h_step_22870 : S.aux_sym_6643 4 < 1 := by rw [h4]; exact pow_lt_one₀ zero_le h2 two_ne_zero
  have h_step_31637 : S.aux_sym_6643 4 ≠ 0 := aux_sym_6589 _ _ (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : F, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : F, G = A ^ 8 - 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : F, P = (A ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : F, Q = (A ^ 4 + 1) / 2 := ⟨_, rfl⟩
  have hbe : aux_sym_246 a = a 1 ^ 8 * G := by
    rw [hG, hA, aux_sym_246]
    field_simp
    try ring
  have hQP : Q = P + 1 := by rw [hQ, hP]; ring
  have hPQ : P * Q = G / 4 := by rw [hP, hQ, hG]; ring
  have aux_sym_5764 : aux_sym_1755 D a = AuxStruct291 D a * (G / 4) := by
    rw [aux_sym_1755, AuxStruct291, hbe]
    field_simp
    try ring
  have h_step_14567 : aux_sym_1755 D a * AuxStruct291 D a = (a 1 / a 3) ^ 8 * G * lam D a ^ 4 := by
    rw [aux_sym_5764, AuxStruct291]; ring
  have h_step_14514 : aux_sym_1755 D a * AuxStruct291 D a = P * AuxStruct291 D a * (Q * AuxStruct291 D a) := by
    rw [aux_sym_5764, ← hPQ]; ring
  have aux_sym_1515 : ∀ w : Valuation F Γ, aux_sym w a < 1 → w (a 0) = w (a 1) →
      aux_sym w a = w (a 1 / a 3) ∧ aux_sym_43 w a = w (a 1 / a 3) ∧
        aux_sym_5 w a = w (a 1 / a 3) ^ 8 * w G ∧ w (a 2) = w (a 3) := by
    intro w hw hw01
    obtain ⟨hm, h23, hnA⟩ := lt_of_valuation_derivation_lem_76 D w a h_step_2799 hw
    refine ⟨?_, ?_, ?_, h23⟩
    · rw [aux_sym, hnA, hw01, max_self, Valuation.map_div]
    · rw [aux_sym_43, hnA, h23, max_self, min_eq_left hm.le, hw01, max_self, Valuation.map_div]
    · rw [aux_sym_5, hnA, hbe, Valuation.map_mul, Valuation.map_pow, Valuation.map_div, div_pow,
        mul_div_right_comm]
  have hw0 := aux_sym_1515 S.aux_sym_6643 hem aux_sym_3145
  have h_step_16991 : aux_sym S.aux_sym_6643 a ≠ 0 := by rw [hw0.1]; exact h_step_39519 _
  have h_step_41509 : S.aux_sym_6643 G = S.aux_sym_6643 4 := by
    have h := h_step_53090
    rw [hw0.2.2.1, hw0.1] at h
    exact mul_left_cancel₀ (pow_ne_zero 8 (h_step_39519 _)) (h.trans (mul_comm _ _))
  have hD := le_of_valuation_derivation_lem_27 K F D S.aux_sym_6643 S.δ0 a h2 h_step_2799 hem h_step_27379 (by
    rw [h_step_53090, h4, sq, mul_assoc]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 (mul_ne_zero h_step_41701 (pow_ne_zero 8 h_step_16991))) h2)
  have h_step_41741 : S.aux_sym_6643 (lam D a) = L := by
    have hs := hst.1
    rw [auxDef_189, hw0.2.1, ← hw0.1, ← hD.2.2.2.1, mul_div_cancel_right₀ _ h_step_16991] at hs
    exact hs
  have h_step_18881 : S.aux_sym_6643 (AuxStruct291 D a) = X := by
    rw [h1, AuxStruct291, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h_step_41741,
      ← hw0.1]
  have h_step_13838 : AuxStruct291 D a ≠ 0 := fun h => hX (by rw [← h_step_18881, h, Valuation.map_zero])
  have h_step_14704 : L ≠ 0 := by
    rintro rfl
    apply hX
    rw [h1]
    simp
  have h_step_12851 : ∀ d, S.w d (a 0) = S.w d (a 1) := by
    intro d
    have aux_sym_4939 : S.aux_sym_6643 G < 1 := by rw [h_step_41509]; exact h_step_22870
    have h_step_43943 : S.w d (A ^ 8 - 1) < 1 := by
      rw [← hG]
      exact (hdir d G 1 (by simpa using S.aux_sym_4058 1)).1 aux_sym_4939
    have aux_sym_1012 := eq_of_valuation_lem_223 (S.w d) A h_step_43943
    rw [hA, Valuation.map_div, div_eq_one_iff_eq (aux_sym_6589 _ _ aux_sym_4153)] at aux_sym_1012
    exact aux_sym_1012
  have h_step_40688 : ∀ d, aux_sym (S.w d) a = S.w d (a 1 / a 3) ∧ aux_sym_43 (S.w d) a = S.w d (a 1 / a 3) ∧
      aux_sym_5 (S.w d) a = S.w d (a 1 / a 3) ^ 8 * S.w d G ∧ S.w d (a 2) = S.w d (a 3) :=
    fun d => aux_sym_1515 (S.w d) (h_step_14542 d).2.1 (h_step_12851 d)
  have h_step_4363 : ∀ d, S.w d (lam D a) = L := by
    intro d
    obtain ⟨κ, hκ⟩ := hst.2.2 aux_sym_3145 hw0.2.2.2
    have h_step_17229 : S.aux_sym_6643 (lam D a) = S.aux_sym_6643 (algebraMap K F κ) := by
      rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ hκ]
    have aux_sym_1538 : S.w d (lam D a - algebraMap K F κ) < S.w d (algebraMap K F κ) := by
      rw [hcon]
      exact (hdir d _ _ (S.aux_sym_4058 _)).1 hκ
    rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ aux_sym_1538,
      hcon, ← h_step_17229, h_step_41741]
  have h_step_37007 : ∀ d, S.w d (AuxStruct291 D a) = S.aux_sym_6643 2 * S.w d (a 1 / a 3) ^ 4 * L ^ 2 := by
    intro d
    rw [AuxStruct291, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, aux_sym_514,
      h_step_4363]
  have h_step_48373 : X = S.aux_sym_6643 2 * S.aux_sym_6643 (a 1 / a 3) ^ 4 * L ^ 2 := by
    rw [← h_step_18881, AuxStruct291, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      h_step_41741]
  have h_step_43532 : ∀ d, X < S.w d (AuxStruct291 D a) → S.aux_sym_6643 (a 1 / a 3) < S.w d (a 1 / a 3) := by
    intro d hd
    by_contra hle
    push Not at hle
    have h' : S.w d (AuxStruct291 D a) ≤ X := by
      rw [h_step_37007, h_step_48373]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ zero_le hle 4) zero_le) zero_le
    exact absurd hd (not_lt.2 h')
  have h_step_26798 : ∀ d, X < S.w d (AuxStruct291 D a) → aux_sym_9748 (aux_sym (S.w d) a) < 0 := by
    intro d hd
    have h := h_step_43532 d hd
    rw [(h_step_40688 d).1]
    rcases (hlt _ _ (h_step_39519 _) (h_step_39519 _)).1 h with h' | h'
    · rw [S.size] at h'
      exact absurd h' (lt_irrefl _)
    · rw [S.aux_sym_4058] at h'
      exact h'.2
  obtain ⟨c, c', h_step_31711, aux_sym_7077⟩ := hc
  obtain ⟨aux_sym_10149, h_step_9951⟩ : ∃ aux_sym_10149 : F, aux_sym_10149 = aux_sym_1755 D a * AuxStruct291 D a - algebraMap K F c' * AuxStruct291 D a +
      algebraMap K F c ^ 2 := ⟨_, rfl⟩
  rw [← h_step_9951] at aux_sym_7077
  have h_step_12712 : aux_sym_9748 (X ^ 2) = 0 := by simp [sq, (hmul X X hX hX).2, h_step_21165]
  have h_step_41877 : ∀ d, S.w d aux_sym_10149 < X ^ 2 := fun d => (hdir d aux_sym_10149 _ h_step_12712).1 aux_sym_7077
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X ^ 2 := fun d => by
    rw [Valuation.map_pow, hcon, h_step_31711]
  have h_step_6707 : S.aux_sym_6643 (algebraMap K F c ^ 2) = X ^ 2 := by rw [Valuation.map_pow, h_step_31711]
  have h_step_33856 : S.aux_sym_6643 (aux_sym_1755 D a * AuxStruct291 D a) = X ^ 2 := by
    rw [aux_sym_5764, Valuation.map_mul, Valuation.map_mul, Valuation.map_div, h_step_41509, div_self h_step_31637,
      mul_one, h_step_18881, sq]
  have h_step_42225 : S.aux_sym_6643 (algebraMap K F c') ≤ X := by
    by_contra hgt
    push Not at hgt
    have e1 : algebraMap K F c' * AuxStruct291 D a = aux_sym_1755 D a * AuxStruct291 D a + algebraMap K F c ^ 2 - aux_sym_10149 := by
      rw [h_step_9951]; ring
    have e2 : X ^ 2 < S.aux_sym_6643 (algebraMap K F c' * AuxStruct291 D a) := by
      rw [Valuation.map_mul, h_step_18881, sq]
      exact mul_lt_mul_of_pos_right hgt h_step_54353
    have aux_sym_7858 : S.aux_sym_6643 (aux_sym_1755 D a * AuxStruct291 D a + algebraMap K F c ^ 2 - aux_sym_10149) ≤ X ^ 2 :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le h_step_33856.le h_step_6707.le)) aux_sym_7077.le)
    rw [e1] at e2
    exact absurd e2 (not_lt.2 aux_sym_7858)
  have h_step_52772 : ∃ d, X < S.w d (AuxStruct291 D a) := by
    by_contra hno
    push Not at hno
    obtain ⟨ℓ, hℓ, h_step_55043⟩ := hres (AuxStruct291 D a) h_step_13838 (fun d => by rw [h_step_18881]; exact hno d)
    rw [h_step_18881] at hℓ h_step_55043
    have h_step_5438 : S.w d0 (a 1 / a 3) ^ 8 * S.w d0 G < S.aux_sym_6643 4 * S.w d0 (a 1 / a 3) ^ 8 := by
      have h := hn
      unfold aux_sym_7087 at h
      rwa [(h_step_40688 d0).2.2.1, (h_step_40688 d0).2.1, h_step_8279] at h
    have h_step_2380 : S.w d0 (G / 4) < 1 := by
      rw [Valuation.map_div, h_step_8279]
      by_contra aux_sym_1561
      push Not at aux_sym_1561
      rw [le_div_iff₀ (zero_lt_iff.2 h_step_31637), one_mul] at aux_sym_1561
      exact absurd h_step_5438 (not_lt.2 ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left aux_sym_1561 zero_le)))
    have h_step_48525 : S.w d0 (aux_sym_1755 D a * AuxStruct291 D a) < X ^ 2 := by
      rw [aux_sym_5764, Valuation.map_mul, Valuation.map_mul, sq]
      calc S.w d0 (AuxStruct291 D a) * S.w d0 (G / 4) * S.w d0 (AuxStruct291 D a)
          ≤ X * S.w d0 (G / 4) * X := mul_le_mul' (mul_le_mul' (hno d0) le_rfl) (hno d0)
        _ < X * 1 * X := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h_step_2380 h_step_54353) h_step_54353
        _ = X * X := by rw [mul_one]
    have hT : S.w d0 (algebraMap K F c' * AuxStruct291 D a - algebraMap K F c ^ 2) < X ^ 2 := by
      have e : algebraMap K F c' * AuxStruct291 D a - algebraMap K F c ^ 2 = aux_sym_1755 D a * AuxStruct291 D a - aux_sym_10149 := by
        rw [h_step_9951]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_step_48525 (h_step_41877 d0))
    have aux_sym_9303 : S.w d0 (algebraMap K F c' * (AuxStruct291 D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, hcon, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_step_42225 zero_le)
        (mul_lt_mul_of_pos_left ((hdir d0 _ X h_step_21165).1 h_step_55043) h_step_54353)
    have hm : S.aux_sym_6643 (algebraMap K F (c' * ℓ - c ^ 2)) < X ^ 2 := by
      rw [← hcon d0]
      have e : algebraMap K F (c' * ℓ - c ^ 2) = (algebraMap K F c' * AuxStruct291 D a -
          algebraMap K F c ^ 2) - algebraMap K F c' * (AuxStruct291 D a - algebraMap K F ℓ) := by
        simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT aux_sym_9303)
    have h_step_6990 : S.aux_sym_6643 (algebraMap K F c' * (AuxStruct291 D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_step_42225 zero_le)
        (mul_lt_mul_of_pos_left h_step_55043 h_step_54353)
    have aux_sym_4296 : S.aux_sym_6643 (aux_sym_1755 D a * AuxStruct291 D a) < X ^ 2 := by
      have e : aux_sym_1755 D a * AuxStruct291 D a = algebraMap K F c' * (AuxStruct291 D a - algebraMap K F ℓ) +
          algebraMap K F (c' * ℓ - c ^ 2) + aux_sym_10149 := by
        rw [h_step_9951]; simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h_step_6990 hm)) aux_sym_7077)
    rw [h_step_33856] at aux_sym_4296
    exact lt_irrefl _ aux_sym_4296
  rcases eq_or_lt_of_le h_step_42225 with hA' | hB'
  · left
    obtain ⟨d, hd⟩ := h_step_52772
    have h_step_49190 : S.w d (algebraMap K F c' * AuxStruct291 D a) = X * S.w d (AuxStruct291 D a) := by
      rw [Valuation.map_mul, hcon, hA']
    have h_step_13577 : S.w d (algebraMap K F c ^ 2) < S.w d (algebraMap K F c' * AuxStruct291 D a) := by
      rw [hcd, h_step_49190, sq]
      exact mul_lt_mul_of_pos_left hd h_step_54353
    have h_step_28252 : S.w d aux_sym_10149 < S.w d (algebraMap K F c' * AuxStruct291 D a - algebraMap K F c ^ 2) := by
      rw [Valuation.map_sub_eq_of_lt_left _ h_step_13577, h_step_49190]
      exact lt_trans (h_step_41877 d) (by rw [sq]; exact mul_lt_mul_of_pos_left hd h_step_54353)
    have h_step_17270 : S.w d (aux_sym_1755 D a * AuxStruct291 D a) = X * S.w d (AuxStruct291 D a) := by
      have e : aux_sym_1755 D a * AuxStruct291 D a = aux_sym_10149 + (algebraMap K F c' * AuxStruct291 D a - algebraMap K F c ^ 2) := by
        rw [h_step_9951]; ring
      rw [e, Valuation.map_add_eq_of_lt_right _ h_step_28252, Valuation.map_sub_eq_of_lt_left _ h_step_13577,
        h_step_49190]
    have h_step_44309 : S.w d (AuxStruct291 D a) ≠ 0 := ne_of_gt (h_step_54353.trans hd)
    have h_step_22227 : S.w d (aux_sym_1755 D a) = X := by
      rw [Valuation.map_mul] at h_step_17270
      exact mul_right_cancel₀ h_step_44309 h_step_17270
    refine ⟨d, ⟨?_, h_step_26798 d hd⟩, h_step_22227⟩
    unfold aux_sym_7087
    rw [(h_step_40688 d).2.2.1, (h_step_40688 d).2.1, h_step_8279]
    have hq : S.w d (G / 4) < 1 := by
      by_contra aux_sym_1561
      push Not at aux_sym_1561
      have h' := le_mul_of_one_le_right (zero_le : (0 : Γ) ≤ S.w d (AuxStruct291 D a)) aux_sym_1561
      rw [← Valuation.map_mul, ← aux_sym_5764, h_step_22227] at h'
      exact absurd hd (not_lt.2 h')
    have h_step_43943 : S.w d G < S.aux_sym_6643 4 := by
      rw [← div_mul_cancel₀ G (show (4 : F) ≠ 0 by norm_num), Valuation.map_mul, h_step_8279]
      exact mul_lt_of_lt_one_left (zero_lt_iff.2 h_step_31637) hq
    rw [mul_comm (S.aux_sym_6643 4)]
    exact mul_lt_mul_of_pos_left h_step_43943 (zero_lt_iff.2 (pow_ne_zero 8 (h_step_39519 _)))
  · right
    have h_step_41736 : ∀ d, S.w d (algebraMap K F c' * AuxStruct291 D a) < X ^ 2 := by
      intro d
      by_cases hc0 : c' = 0
      · rw [hc0, map_zero, zero_mul, Valuation.map_zero]
        exact zero_lt_iff.2 (pow_ne_zero 2 hX)
      have hne' : S.aux_sym_6643 (algebraMap K F c') ≠ 0 := aux_sym_6589 _ _ ((map_ne_zero _).2 hc0)
      have h_step_25535 : S.w d (AuxStruct291 D a) ≠ 0 := aux_sym_6589 _ _ h_step_13838
      have hlg : aux_sym_6360 (S.aux_sym_6643 (algebraMap K F c')) < aux_sym_6360 X := by
        rcases (hlt _ _ hne' hX).1 hB' with h | h
        · exact h
        · rw [S.aux_sym_4058, h_step_21165] at h
          exact absurd h.2 (lt_irrefl _)
      rw [Valuation.map_mul, hcon, sq]
      refine (hlt _ _ (mul_ne_zero hne' h_step_25535) (mul_ne_zero hX hX)).2 (Or.inl ?_)
      rw [(hmul _ _ hne' h_step_25535).1, (hmul _ _ hX hX).1, S.size, h_step_18881]
      linarith
    have hsB : ∀ d, S.w d (aux_sym_1755 D a * AuxStruct291 D a + algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : aux_sym_1755 D a * AuxStruct291 D a + algebraMap K F c ^ 2 = aux_sym_10149 + algebraMap K F c' * AuxStruct291 D a := by
        rw [h_step_9951]; ring
      rw [e, ← sq]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (h_step_41877 d) (h_step_41736 d))
    have h_step_9243 : ∀ d, S.w d (aux_sym_1755 D a * AuxStruct291 D a) = X ^ 2 := by
      intro d
      have hs := hsB d
      rw [← sq] at hs
      rcases lt_trichotomy (S.w d (aux_sym_1755 D a * AuxStruct291 D a)) (X ^ 2) with h | h | h
      · have h' : S.w d (aux_sym_1755 D a * AuxStruct291 D a) < S.w d (algebraMap K F c ^ 2) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_right _ h', hcd] at hs
        exact absurd hs (lt_irrefl _)
      · exact h
      · have h' : S.w d (algebraMap K F c ^ 2) < S.w d (aux_sym_1755 D a * AuxStruct291 D a) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_left _ h'] at hs
        exact absurd (hs.trans h) (lt_irrefl _)
    have h_step_25216 : ∀ d, S.w d ((a 1 / a 3) ^ 8 * G) = S.aux_sym_6643 ((a 1 / a 3) ^ 8 * G) := by
      intro d
      have e1 : S.w d (aux_sym_1755 D a * AuxStruct291 D a) = S.w d ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [h_step_14567, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, h_step_4363]
      have e0 : S.aux_sym_6643 (aux_sym_1755 D a * AuxStruct291 D a) = S.aux_sym_6643 ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [h_step_14567, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, h_step_41741]
      exact mul_right_cancel₀ (pow_ne_zero 4 h_step_14704) (by rw [← e1, ← e0, h_step_9243 d, h_step_33856])
    have h_step_9380 : ∀ d, aux_sym_5 (S.w d) a = S.aux_sym_6643 ((a 1 / a 3) ^ 8 * G) := by
      intro d
      rw [(h_step_40688 d).2.2.1, ← Valuation.map_pow (S.w d), ← Valuation.map_mul (S.w d), h_step_25216]
    have h_step_41331 : ∀ d, X < S.w d (AuxStruct291 D a) → auxDef_6348 S a d := by
      intro d hd
      refine ⟨?_, h_step_26798 d hd⟩
      unfold aux_sym_7087
      rw [h_step_9380, Valuation.map_mul S.aux_sym_6643, Valuation.map_pow S.aux_sym_6643, h_step_41509, (h_step_40688 d).2.1, h_step_8279,
        mul_comm (S.aux_sym_6643 4)]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (h_step_43532 d hd) zero_le (by norm_num))
        (zero_lt_iff.2 h_step_31637)
    have h_step_28650 : S.aux_sym_6643 P = 1 ∧ S.aux_sym_6643 Q = 1 := by
      have hh := eq_of_valuation_lem_230 S.aux_sym_6643 (A ^ 4 - 1) (A ^ 4 + 1) (by ring) (by
        rw [← Valuation.map_mul, ← h4, ← h_step_41509, hG]
        congr 1
        ring)
      refine ⟨?_, ?_⟩
      · rw [hP, Valuation.map_div, hh.1, div_self h_step_41701]
      · rw [hQ, Valuation.map_div, hh.2, div_self h_step_41701]
    have h_step_49800 : ∀ d, S.w d (P * AuxStruct291 D a * (P * AuxStruct291 D a) + P * AuxStruct291 D a * AuxStruct291 D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : P * AuxStruct291 D a * (P * AuxStruct291 D a) + P * AuxStruct291 D a * AuxStruct291 D a + algebraMap K F c ^ 2 =
          aux_sym_1755 D a * AuxStruct291 D a + algebraMap K F c ^ 2 := by
        rw [aux_sym_5764, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    have h_step_49566 : ∀ d, S.w d (Q * AuxStruct291 D a * (Q * AuxStruct291 D a) + Q * AuxStruct291 D a * -AuxStruct291 D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : Q * AuxStruct291 D a * (Q * AuxStruct291 D a) + Q * AuxStruct291 D a * -AuxStruct291 D a + algebraMap K F c ^ 2 =
          aux_sym_1755 D a * AuxStruct291 D a + algebraMap K F c ^ 2 := by
        rw [aux_sym_5764, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    obtain ⟨d1, h_step_53452, h_step_1016⟩ := lt_of_derivation_alg_hom_lem_8 S X hX h_step_21165 (P * AuxStruct291 D a) (AuxStruct291 D a) c h_step_31711
      (by rw [Valuation.map_mul, h_step_28650.1, one_mul, h_step_18881]) h_step_49800 h_step_52772
    obtain ⟨d2, h_step_29927, h_step_31818⟩ := lt_of_derivation_alg_hom_lem_8 S X hX h_step_21165 (Q * AuxStruct291 D a) (-AuxStruct291 D a) c h_step_31711
      (by rw [Valuation.map_mul, h_step_28650.2, one_mul, h_step_18881]) h_step_49566
      (by
        obtain ⟨d, hd⟩ := h_step_52772
        exact ⟨d, by rw [Valuation.map_neg]; exact hd⟩)
    rw [Valuation.map_neg] at h_step_29927
    refine ⟨⟨d1, d2, ?_, h_step_41331 d1 h_step_53452, h_step_41331 d2 h_step_29927⟩, fun d => by rw [h_step_9380]; exact S.aux_sym_4058 _⟩
    intro h
    subst h
    have h' : X * X < S.w d1 (aux_sym_1755 D a * AuxStruct291 D a) := by
      rw [h_step_14514, Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right h_step_1016 h_step_54353)
        (mul_lt_mul_of_pos_left h_step_31818 (h_step_54353.trans h_step_1016))
    rw [h_step_9243 d1, sq] at h'
    exact lt_irrefl _ h'

end aux_sym_8492

theorem aux_lem_18329 : AuxStruct28 auxDef_9579 := by
  intro aux_sym_9300 _ _ K F _ _ _ _ _ D S a z X _ h_step_2799 L d0 aux_sym_10493 hst hem aux_sym_1930 hn
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -⟩ := aux_sym_8492.le_of_derivation_lem_64 K F D S a X L d0 h_step_2799 aux_sym_10493 hst hem aux_sym_1930 hn
  obtain ⟨h2, h_step_7172, h_step_3470, hz2, h_step_46842, -⟩ := hdir d0
  have hR := (aux_sym_9300 K F (S.w d0) (S.δ d0) h2 (S.ap d0)).2
  have hb : aux_sym_2658 D (S.w d0) (S.δ d0) a ≤
      (S.w d0 2 * (aux_sym (S.w d0) a * aux_sym_2 D (S.w d0) a) ^ 2) ^ 2 := by
    by_contra h_step_47722
    have h_step_33569 : finsetDef_69 D (S.w d0) (S.δ d0) a ≤ S.w d0 2 * X := by
      simpa only [auxDef_5415, h_step_47722, ↓reduceIte] using h_step_46842
    obtain ⟨hlt, h_step_7003⟩ := aux_sym_8492.lt_of_valuation_derivation_lem_56 K F D (S.w d0) (S.δ d0) a X h2 h_step_2799 h_step_7172 h_step_3470 hn aux_sym_10493.1
      hz2 h_step_47722 h_step_33569
    exact (ne_of_lt hlt) (aux_sym_8492.eq_of_valuation_derivation_lem_52 K F D (S.w d0) (S.δ d0) a X h2 (S.ap d0) hR h_step_2799 h_step_7172 h_step_3470 hn
      hz2 h_step_47722 h_step_7003)
  have h1 := aux_sym_8492.eq_of_derivation_lem_418 K F D S a X L d0 h_step_2799 aux_sym_10493 hst hem aux_sym_1930 hn hb
  exact ⟨h1, aux_sym_8492.eq_zero_of_derivation_alg_hom_lem_10 K F D S a X L d0 h_step_2799 aux_sym_10493 hst hem aux_sym_1930 hn h1
    (aux_sym_8492.alg_hom_lt_of_derivation_lem_6 K F D S a X L d0 h_step_2799 aux_sym_10493 hst hem aux_sym_1930 hn aux_sym_9300 h1)⟩

end aux_sym_5167.aux_sym_4461
